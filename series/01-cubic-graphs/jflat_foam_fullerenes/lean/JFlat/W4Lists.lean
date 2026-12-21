/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Notebook

/-! Pass from homogeneous states in the ambient module to their
coordinates in the disk lattice. The grading is recovered by projecting
the Gram equations one coefficient at a time. -/
namespace JFlat.Disk
noncomputable section
open Integral Matrix Polynomial Module Submodule

namespace W4Index
variable {t s e : Frame} {z : WResult} {K β : Type} [Field K]
  {H T : Sq (Fin 180)} {D : Tests K β H}

/-- Keep just the monomial of a specified weight. -/
def weightPart (a : ℤ) (p : S) : S :=
  if 0 ≤ a ∧ a % 6 = 0 then C (p.coeff (a / 6).toNat) * X ^ (a / 6).toNat else 0

theorem weight_coeff (a : ℤ) (p : S) (n : ℕ) :
    (weightPart a p).coeff n = if a = 6 * (n : ℤ) then p.coeff n else 0 := by
  unfold weightPart
  split
  · rw [coeff_C_mul_X_pow]
    by_cases eq : a = 6 * (n : ℤ)
    · rw [ite_eq_left eq,show (a / 6).toNat = n by omega,ite_eq_left rfl]
    · rw [ite_eq_right eq,ite_eq_right (by omega)]
  · rw [coeff_zero,ite_eq_right (by omega)]

theorem weight_product {a b : ℤ} {p : S} (hp : Homogeneous p.coeff a) (x : S) (n : ℕ) :
    (p * weightPart b x).coeff n =
      if a + b = 6 * (n : ℤ) then (p*x).coeff n else 0 := by
  rw [coeff_mul,coeff_mul]
  by_cases h : a+b = 6 * (n : ℤ)
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ mem
    have ij : i+j = n := Finset.mem_antidiagonal.mp mem
    by_cases hi : p.coeff i = 0
    · simp [hi]
    have := hp i hi
    rw [weight_coeff,ite_eq_left (by simpa only using (show b = 6 * (j : ℤ) by omega))]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ mem
    have ij : i+j = n := Finset.mem_antidiagonal.mp mem
    by_cases hi : p.coeff i = 0
    · simp [hi]
    have := hp i hi
    rw [weight_coeff,ite_eq_right (by simpa only using (show b ≠ 6 * (j : ℤ) by omega)),mul_zero]

/-- Nonsingularity makes every solution to the homogeneous Gram
equations homogeneous in the original column grading. -/
theorem graded_solution {n : ℕ} {G : Sq (Fin n)} {w : Fin n → ℤ}
    (det : G.det ≠ 0) (gr : ∀ i j, Homogeneous (G i j).coeff (w i + w j))
    (x : Fin n → S) (a : ℤ) (rhs : ∀ i, Homogeneous (G.mulVec x i).coeff (a + w i)) :
    ∀ i, Homogeneous (x i).coeff (a - w i) := by
  let y := fun j => weightPart (a - w j) (x j)
  have eq : y = x := by
    apply mulVec_injective_of_det_ne_zero det
    funext i
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro k
    by_cases hk : a + w i = 6 * (k : ℤ)
    · rw [mulVec,mulVec,dotProduct,dotProduct,finsetSum_coeff,finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro j _
      change (G i j * weightPart (a - w j) (x j)).coeff k = _
      rw [weight_product (gr i j),ite_eq_left (by omega)]
    · have zero : (G.mulVec x i).coeff k = 0 := by
        by_contra nz
        exact hk (rhs i k nz)
      rw [zero,mulVec,dotProduct,finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j _
      change (G i j * weightPart (a - w j) (x j)).coeff k = _
      rw [weight_product (gr i j),ite_eq_right (by omega)]
  intro i k nz
  by_contra bad
  apply nz
  calc
    _ = (weightPart (a - w i) (x i)).coeff k := congrArg (fun v => (v i).coeff k) eq.symm
    _ = 0 := by rw [weight_coeff,ite_eq_right bad]

/-- Each column of T is a sum of ordinary generators of its recorded degree. -/
def Presented (D : Tests K β H) (t : Frame) (T : Sq (Fin 180)) :=
  ∀ i, ∃ l : List β, T.col i = (l.map D.vec).sum ∧ ∀ b ∈ l, D.deg b = degree t 0 i

theorem pair_list {ι : Type} [Fintype ι] {H : Sq ι} {D : Tests K β H}
    {v : ι → S} {a d : ℤ} (g : D.Graded v a)
    (l : List β) (h : ∀ b ∈ l, D.deg b = d) :
    Homogeneous (Integral.pairing H v (l.map D.vec).sum).coeff (a+d) := by
  have add (x y : ι → S) : Integral.pairing H v (x+y) =
      Integral.pairing H v x + Integral.pairing H v y := by
    rw [Integral.pairing,add_dotProduct]
    rfl
  intro k nz
  induction l with
  | nil => simp [Integral.pairing] at nz
  | cons b l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons,List.sum_cons,add,coeff_add] at nz
    by_cases e : (Integral.pairing H v (D.vec b)).coeff k = 0
    · rw [e,zero_add] at nz
      exact ih h.2 nz
    · rw [← h.1]
      exact g b k e

theorem disk_coordinates (h : Data t z) (cert : W4Certificate z)
    (form : rawGram t z = Tᵀ * H * T) (p : Presented D t T)
    (x : Fin 180 → S) (a : ℤ) (g : D.Graded (T.mulVec x) a) : Slice.Piece t a x := by
  have nz : (rawGram t z).det ≠ 0 := by
    rw [(determinants h cert).1]
    exact pow_ne_zero _ X_ne_zero
  apply graded_solution (w := degree t 0) nz (block h.a).1 x a
  intro i
  obtain ⟨l,e,hg⟩ := p i
  rw [form,Matrix.mul_assoc,← mulVec_mulVec,← mulVec_mulVec]
  change Homogeneous (Integral.pairing H (T.mulVec x) (T.col i)).coeff _
  rw [e]
  exact pair_list g l hg

/-- Restrict a list to the chosen 178 columns, in their given order. -/
def shorter (B : Sq (Fin 180)) (f : Fin 178 ↪ Fin 180) : Slice.Smaller :=
  B.submatrix id f

theorem shorter_mul (T Q : Sq (Fin 180)) (f : Fin 178 ↪ Fin 180) :
    shorter (T * Q) f = T * shorter Q f := by
  ext i j : 1
  rfl

set_option maxRecDepth 3500 in
open Slice in
/-- Both lists are supplied in ambient coordinates. The change of
basis, the individual column degrees in M and the dimension of the
smaller degree-one space are conclusions. Only the last implication
uses the smaller kernel rank. -/
theorem compare_lists (trace : wFrames = some (t,s,e)) (result : w4FromRotation = some z)
    (cert : W4Certificate z) (form : rawGram t z = Tᵀ * H * T) (p : Presented D t T)
    (intr : Intrinsic D T) (B : Sq (Fin 180)) (w : Fin 180 → ℤ) (f : Fin 178 ↪ Fin 180)
    (gr : ∀ j, D.Graded (B.col j) (w j)) (skip : ∀ j, w j ≠ -5)
    (big : (Bᵀ * H * B).det = X^2)
    (small : ((shorter B f)ᵀ * H * shorter B f).det = 1)
    (ones : ∃ u : Fin 19 ↪ Fin 178, ∀ i, w (f (u i)) = 1) :
    ∃ Q : Sq (Fin 180), IsUnit Q ∧ B = T * Q ∧ (∀ j, Piece t (w j) (Q.col j)) ∧
      let J := shorter Q f
      finrank F (smallerOne J) = 19 ∧
      Function.Bijective ((LinearMap.ker (gramZero z).mulVecLin).mkQ.comp (J.map atZero).mulVecLin) ∧
      (finrank F ↥(cycles z ⊓ smallerOne J) = 3 →
        KernelComparison (cycles z) (smallerOne J) (rad z) rOne (cols z).col) := by
  obtain ⟨⟨Q,unit,eq⟩,_,_⟩ := intr.unique B (fun i => ⟨w i,skip i,gr i⟩) big
  have h := data trace result
  have pieces (j : Fin 180) : Piece t (w j) (Q.col j) := by
    apply disk_coordinates h cert form p
    rw [← col_mul_eq_mulVec_col,← eq]
    exact gr j
  refine ⟨Q,unit,eq,pieces,?_⟩
  let J := shorter Q f
  have gram : (Jᵀ * rawGram t z * J).det = 1 := by
    have rel : shorter B f = T * J := by rw [eq,shorter_mul]
    rw [rel,transpose_mul] at small
    rw [form]
    simpa only [Matrix.mul_assoc] using small
  have selected : ∃ u : Fin 19 ↪ Fin 178, ∀ i, Piece t 1 (J.col (u i)) := by
    obtain ⟨u,hu⟩ := ones
    exact ⟨u,fun i => by rw [← hu i]; exact pieces (f (u i))⟩
  have ok := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,result] at ok
  simp only [wPass,Bool.and_eq_true] at ok
  have u := specialize_unit _ _ gram
  rw [constant h ok.1.1.1.1.1.1] at u
  obtain ⟨sep,bij⟩ := smaller_quotient _ _ u cert.reducedGram
  have inj : Function.Injective (J.map atZero).mulVec :=
    fun _ _ a => bij.1 (congrArg (LinearMap.ker (gramZero z).mulVecLin).mkQ a)
  exact ⟨smaller_dimension (facts trace result) J inj (faithful_one J sep) selected,
    bij,fun saved => (notebook trace result cert J gram selected saved).2.1⟩

end W4Index

namespace MarkedInput.Theory
open W4Index Spherical.Fixed Spherical.Fixed.Ordinary Family.ClosedLaw
variable {t s e : Frame} {z : WResult}
  {G : Geometry t.input} {T : Testers} {h : Corners t.input} (P : Theory G T h)

set_option maxRecDepth 3500 in
/-- Supply the disk-side premises of the two-list comparison from the
same ordinary marked theory as the lattice classification. -/
theorem disk_lists (trace : wFrames = some (t,s,e)) (result : w4FromRotation = some z) :
    let B := (P.x.law.fromRank (P.x_rank trace)).free (size_eq (w_rows trace).1)
    let M := P.raw (P.x_rank trace) (w_rows trace).1
    W4Certificate z ∧ rawGram t z = Mᵀ * B.H * M ∧
      Presented (B.tests Points.bits) t M ∧ Intrinsic (B.tests Points.bits) M := by
  obtain ⟨q,r,cert⟩ := w4_certificate
  cases Option.some.inj (r.symm.trans result)
  let R := (w_rows trace).1
  let A := P.x.law.fromRank (P.x_rank trace)
  let Z := P.x.law.place R (contains h.x R)
  have d := data trace r
  exact ⟨cert,congruence d.a (Scalar64.roots.direct_w4 trace).1 (by decide) (A.free (size_eq R)) Z,
    fun i => ⟨Z.pieces i,rfl,weights P.x.law A R (contains h.x R) d i⟩,P.intrinsic trace⟩

end MarkedInput.Theory
end
end JFlat.Disk
