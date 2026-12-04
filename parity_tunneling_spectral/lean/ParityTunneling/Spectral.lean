module
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The upper cut bound for the second eigenvalue of the actual normalized
Laplacian, via a two-dimensional trial space in an eigenvector basis. -/

namespace ParityTunneling.Spectral
public section
open Matrix Finset
open scoped InnerProductSpace RealInnerProductSpace Matrix
noncomputable section

private theorem coordinates {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x y : E) :
    (∑ i, b.repr x i * b.repr y i) = ⟪x,y⟫_ℝ := by
  rw [← b.sum_inner_mul_inner x y]
  apply Finset.sum_congr rfl
  intro i _
  rw [b.repr_apply_apply,b.repr_apply_apply,real_inner_comm (b i) x]

private theorem second_on_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hs : T.IsSymmetric)
    {n : Nat} (hn : Module.finrank ℝ E = n) (h2 : 2≤n) (x : E)
    (zero : (hs.eigenvectorBasis hn).repr x ⟨n-1,by omega⟩ = 0) :
    hs.eigenvalues hn ⟨n-2,by omega⟩ * ⟪x,x⟫_ℝ ≤ ⟪x,T x⟫_ℝ := by
  let b := hs.eigenvectorBasis hn
  rw [← coordinates b x x,← coordinates b x (T x),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [show b.repr (T x) i = hs.eigenvalues hn i * b.repr x i from
    hs.eigenvectorBasis_apply_self_apply hn x i]
  by_cases last : i.val=n-1
  · have eq : i = ⟨n-1,by omega⟩ := Fin.ext last
    have z : b.repr x i=0 := eq ▸ zero
    simp [z]
  · have le : i ≤ (⟨n-2,by omega⟩ : Fin n) := by have := i.isLt; change i.val≤n-2; omega
    have h := mul_le_mul_of_nonneg_right (hs.eigenvalues_antitone hn le) (sq_nonneg (b.repr x i))
    nlinarith only [h]

/-- The second *smallest* eigenvalue, indexed with multiplicity in
mathlib's descending eigenvalue list. -/
def secondEigenvalue {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (h : A.IsHermitian)
    (n : 2≤Fintype.card V) := h.eigenvalues₀ ⟨Fintype.card V-2,by omega⟩

private theorem two_trials {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (n : 2≤Fintype.card V)
    (f g : EuclideanSpace ℝ V) (c : ℝ)
    (indep : ∀ a b : ℝ, a • f + b • g = 0 → a = 0 ∧ b = 0)
    (bound : ∀ a b : ℝ, let x := a • f + b • g
      ⟪x,A.toEuclideanLin x⟫_ℝ ≤ c * ⟪x,x⟫_ℝ) :
    secondEigenvalue hA n ≤ c := by
  let T := A.toEuclideanLin
  have symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let basis := symm.eigenvectorBasis finrank_euclideanSpace
  let last : Fin (Fintype.card V) := ⟨Fintype.card V-1,by omega⟩
  let u := basis.repr f last
  let v := basis.repr g last
  have exists_trial : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a*u+b*v=0 := by
    by_cases z : u=0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [z]⟩
    · exact ⟨v,-u,Or.inr (neg_ne_zero.mpr z),by ring⟩
  obtain ⟨a,b,diff,orth⟩ := exists_trial
  let x := a • f + b • g
  have nz : x ≠ 0 := by
    intro e
    exact diff.elim (fun h => h (indep a b e).1) (fun h => h (indep a b e).2)
  have z : basis.repr x last = 0 := by
    simpa [x,u,v] using orth
  have lo := second_on_orthogonal symm finrank_euclideanSpace n x z
  change symm.eigenvalues finrank_euclideanSpace ⟨Fintype.card V-2, by omega⟩ ≤ c
  exact le_of_mul_le_mul_right (lo.trans (bound a b)) (real_inner_self_pos.mpr nz)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def rootDegree (i : V) := Real.sqrt (G.degree i : ℝ)
private def invRoot : Matrix V V ℝ := Matrix.diagonal (fun i => (rootDegree G i)⁻¹)

def normalizedLaplacian : Matrix V V ℝ := invRoot G * G.lapMatrix ℝ * invRoot G

theorem normalizedHermitian : (normalizedLaplacian G).IsHermitian := by
  have d : (invRoot G).IsHermitian := Matrix.isHermitian_diagonal _
  have l := (G.posSemidef_lapMatrix ℝ).1
  simpa only [normalizedLaplacian,d.eq] using (Matrix.isHermitian_conjTranspose_mul_mul (invRoot G) l)

def gap (n : 2≤Fintype.card V) := secondEigenvalue (normalizedHermitian G) n

theorem gap_nonneg (n : 2≤Fintype.card V) : 0 ≤ gap G n := by
  have d : (invRoot G).IsHermitian := Matrix.isHermitian_diagonal _
  have ps : (normalizedLaplacian G).PosSemidef := by
    simpa only [normalizedLaplacian,d.eq] using (G.posSemidef_lapMatrix ℝ).conjTranspose_mul_mul_same (invRoot G)
  let i : Fin (Fintype.card V) := ⟨Fintype.card V-2,by omega⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  change 0 ≤ ps.1.eigenvalues₀ i
  simpa only [Matrix.IsHermitian.eigenvalues,show (Fintype.equivOfCardEq (Fintype.card_fin _))=e from rfl,
    Equiv.symm_apply_apply] using ps.eigenvalues_nonneg (e i)

theorem normalized_eq_one_sub (positive : ∀ i, 0<G.degree i) :
    normalizedLaplacian G = 1 -
      Matrix.diagonal (fun i : V => (Real.sqrt (G.degree i : ℝ))⁻¹) * G.adjMatrix ℝ *
        Matrix.diagonal (fun i : V => (Real.sqrt (G.degree i : ℝ))⁻¹) := by
  unfold normalizedLaplacian SimpleGraph.lapMatrix
  rw [Matrix.mul_sub,Matrix.sub_mul]
  congr 1
  unfold invRoot SimpleGraph.degMatrix
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext i
  have h : 0 < (G.degree i : ℝ) := by exact_mod_cast positive i
  have hs := Real.sq_sqrt h.le
  have nz := (Real.sqrt_pos.mpr h).ne'
  change (Real.sqrt (G.degree i : ℝ))⁻¹ * (G.degree i : ℝ) * (Real.sqrt (G.degree i : ℝ))⁻¹ = 1
  field_simp
  nlinarith

def volume (s : V → Bool) : ℝ := ∑ i, if s i then (G.degree i : ℝ) else 0

/-- Half the number of oriented adjacencies crossing the cut. -/
def boundary (s : V → Bool) : ℝ :=
  (∑ i : V, ∑ j : V, if G.Adj i j ∧ s i ≠ s j then (1:ℝ) else 0)/2

def conductance (s : V → Bool) : ℝ :=
  boundary G s / min (volume G s) (volume G (fun i => !(s i)))

theorem conductance_le_of_volumes (s : V → Bool) {m d c : ℝ} (hm : 0<m) (hd : 0<d)
    (hc : 0≤c) (cross : boundary G s ≤ c*m)
    (left : d*m ≤ volume G s) (right : d*m ≤ volume G (fun i => !(s i))) :
    conductance G s ≤ c/d := by
  have both := le_min left right
  apply (div_le_div_iff₀ ((mul_pos hd hm).trans_le both) hd).mpr
  nlinarith only [mul_le_mul_of_nonneg_right cross hd.le,mul_le_mul_of_nonneg_left both hc]

@[expose] def volumeNat (s : V → Bool) : Nat := ∑ i, if s i then G.degree i else 0
@[expose] def crossingArcs (s : V → Bool) : Nat :=
  ∑ i : V, ∑ j : V, if G.Adj i j ∧ s i ≠ s j then 1 else 0

omit [DecidableEq V] in
theorem volume_eq_nat (s : V → Bool) : volume G s = (volumeNat G s : ℝ) := by
  simp only [volume,volumeNat,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]

omit [DecidableEq V] in
theorem twice_boundary (s : V → Bool) : 2*boundary G s = (crossingArcs G s : ℝ) := by
  simp only [boundary,crossingArcs,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  ring

private def indicator (s : V → Bool) (a b : ℝ) (i : V) := if s i then a else b
private def trial (s : V → Bool) (a b : ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun i => rootDegree G i * indicator s a b i)

omit [DecidableEq V] in
private theorem trial_sum (s : V → Bool) (a b : ℝ) :
    a • trial G s 1 0 + b • trial G s 0 1 = trial G s a b := by
  ext i
  change a * (_ * _) + b * (_ * _) = _ * _
  cases h : s i <;> simp [indicator,h] <;> ring

omit [DecidableEq V] in
private theorem mass_trial (s : V → Bool) (a b : ℝ) :
    ⟪trial G s a b,trial G s a b⟫_ℝ =
      volume G s*a^2 + volume G (fun i => !(s i))*b^2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [volume,Finset.sum_mul,← Finset.sum_add_distrib,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  have sq : (rootDegree G i)^2=(G.degree i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  change (rootDegree G i * indicator s a b i) * (rootDegree G i * indicator s a b i) = _
  unfold indicator
  by_cases h : s i = true
  · simp [h]
    nlinarith only [congrArg (· * a^2) sq]
  · have hf : s i = false := Bool.eq_false_iff.mpr h
    simp [hf]
    nlinarith only [congrArg (· * b^2) sq]

private theorem energy_trial (s : V → Bool) (a b : ℝ) :
    ⟪trial G s a b,(normalizedLaplacian G).toEuclideanLin (trial G s a b)⟫_ℝ =
      boundary G s * (a-b)^2 := by
  let f := fun i => if G.degree i=0 then 0 else indicator s a b i
  let x : V → ℝ := fun i => rootDegree G i*indicator s a b i
  have nz (i) (h : G.degree i≠0) : rootDegree G i ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).ne'
  have dx : invRoot G *ᵥ x = f := by
    ext i
    by_cases h : G.degree i=0
    · simp [invRoot,Matrix.mulVec_diagonal,x,f,rootDegree,h]
    · simp [invRoot,Matrix.mulVec_diagonal,x,f,h,nz i h]
  have xd : x ᵥ* invRoot G = f := by
    ext i
    by_cases h : G.degree i=0
    · simp [invRoot,Matrix.vecMul_diagonal,x,f,rootDegree,h]
    · simp [invRoot,Matrix.vecMul_diagonal,x,f,mul_comm,h,nz i h]
  change ((normalizedLaplacian G *ᵥ x) ⬝ᵥ x) = _
  rw [dotProduct_comm,normalizedLaplacian,← Matrix.mulVec_mulVec,dx,
    ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,xd]
  rw [← Matrix.toLinearMap₂'_apply']
  rw [G.lapMatrix_toLinearMap₂' ℝ f,boundary]
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : G.Adj i j
  · rcases Bool.eq_false_or_eq_true (s i) with u|u <;> rcases Bool.eq_false_or_eq_true (s j) with v|v <;>
      simp [f,indicator,u,v,e,e.degree_pos_left.ne',e.degree_pos_right.ne'] <;> ring
  · simp [e]

/-- Upper half of Cheeger's inequality for any exhibited cut with both
volumes positive, for the unweighted simple-neighbor walk. -/
theorem gap_le_cut_volumes (n : 2≤Fintype.card V) (s : V → Bool)
    (ha : 0<volume G s) (hb : 0<volume G (fun i => !(s i))) :
    gap G n ≤ 2*boundary G s / min (volume G s) (volume G (fun i => !(s i))) := by
  let A := volume G s
  let B := volume G (fun i => !(s i))
  let C := boundary G s
  have hC : 0≤C := by dsimp [C,boundary]; positivity
  have hm : 0<min A B := lt_min ha hb
  apply two_trials (normalizedHermitian G) n (trial G s 1 0) (trial G s 0 1)
  · intro a b z
    rw [trial_sum] at z
    have en := mass_trial G s a b
    rw [z,inner_zero_left] at en
    constructor
    · by_contra k
      nlinarith only [en,mul_pos ha (sq_pos_of_ne_zero k),mul_nonneg hb.le (sq_nonneg b)]
    · by_contra k
      nlinarith only [en,mul_pos hb (sq_pos_of_ne_zero k),mul_nonneg ha.le (sq_nonneg a)]
  · intro a b
    dsimp only
    rw [trial_sum,energy_trial G,mass_trial]
    change C * (a-b)^2 ≤ (2*C/min A B) * (A*a^2+B*b^2)
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    have hs : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a+b)]
    have left := mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg a)
    have right := mul_le_mul_of_nonneg_right (min_le_right A B) (sq_nonneg b)
    have hv : min A B*(a^2+b^2) ≤ A*a^2+B*b^2 := by nlinarith only [left,right]
    nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hC hm.le),
      mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num : (0:ℝ)≤2) hC)]

theorem gap_le_cut (n : 2≤Fintype.card V) (_positive : ∀ i, 0<G.degree i) (s : V → Bool)
    (ha : 0<volume G s) (hb : 0<volume G (fun i => !(s i))) :
    gap G n ≤ 2*boundary G s / min (volume G s) (volume G (fun i => !(s i))) :=
  gap_le_cut_volumes G n s ha hb

/-- Integer cut certificate for the unweighted normalized Laplacian. -/
theorem gap_le_count (n : 2≤Fintype.card V) (positive : ∀ i, 0<G.degree i)
    (s : V → Bool) (a b c : Nat) (left : volumeNat G s=a)
    (right : volumeNat G (fun i => !(s i))=b) (cross : crossingArcs G s=c)
    (ha : 0<a) (hb : 0<b) : gap G n ≤ (c:ℝ)/min (a:ℝ) (b:ℝ) := by
  have l := (volume_eq_nat G s).trans (congrArg Nat.cast left)
  have r := (volume_eq_nat G (fun i => !(s i))).trans (congrArg Nat.cast right)
  have h := gap_le_cut G n positive s (l ▸ Nat.cast_pos.mpr ha) (r ▸ Nat.cast_pos.mpr hb)
  rwa [twice_boundary,cross,l,r] at h

/-- A cut with at most four crossing neighbors per state and average
degree at least d on both sides gives the factor eight of Theorem 4.4. -/
theorem gap_le_of_volumes (n : 2≤Fintype.card V)
    (s : V → Bool) (m d : ℝ) (hm : 0<m) (hd : 0<d)
    (cross : boundary G s ≤ 4*m)
    (left : d*m ≤ volume G s) (right : d*m ≤ volume G (fun i => !(s i))) :
    gap G n ≤ 8/d := by
  have hv := le_min left right
  have hpos := mul_pos hd hm
  refine (gap_le_cut_volumes G n s (hpos.trans_le left) (hpos.trans_le right)).trans ?_
  apply (div_le_div_iff₀ (hpos.trans_le hv) hd).mpr
  nlinarith only [mul_le_mul_of_nonneg_right cross hd.le,hv]

theorem gap_le_of_cut_estimates (n : 2≤Fintype.card V) (_positive : ∀ i, 0<G.degree i)
    (s : V → Bool) (m d : ℝ) (hm : 0<m) (hd : 0<d)
    (cross : boundary G s ≤ 4*m)
    (left : d*m ≤ volume G s) (right : d*m ≤ volume G (fun i => !(s i))) :
    gap G n ≤ 8/d := gap_le_of_volumes G n s m d hm hd cross left right

theorem six_block_rate (k : Nat) (hk : 8≤k) :
    (8:ℝ)/((1636/2251)*(((k-1)/6 : Nat):ℝ)) ≤ (96/(1636/2251))/(k:ℝ) := by
  have b : 0 < (k-1)/6 := by omega
  have h : k ≤ 12*((k-1)/6) := by omega
  have hr : (k:ℝ) ≤ 12*(((k-1)/6 : Nat):ℝ) := by exact_mod_cast h
  have hk' : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hb' : 0<(((k-1)/6 : Nat):ℝ) := by exact_mod_cast b
  apply (div_le_div_iff₀ (by positivity) hk').mpr
  linarith

end
end
end ParityTunneling.Spectral
