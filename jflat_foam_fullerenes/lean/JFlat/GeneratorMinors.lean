/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FreeBoundary
import JFlat.PointLaw

/-! Any minor on homogeneous generators is zero or a single power of
E. Its rank bound follows from the color sum of the closed foam at
E = 1, allowing arbitrarily many extensions of each boundary color. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw
noncomputable section
open Matrix Polynomial Integral
variable {k n : ℕ}

def exponent (u v : Fin k → ℤ) := ((∑ i, u i) + (∑ i, v i)).toNat / 6

theorem minor_formula (A : Sq (Fin k)) (u v : Fin k → ℤ)
    (graded : ∀ i j, Homogeneous (A i j).coeff (u i + v j)) :
    A.det = Polynomial.C (A.map (evalRingHom (1 : F))).det * X ^ exponent u v := by
  have prod (σ : Equiv.Perm (Fin k)) :
      (∏ i, A (σ i) i) =
        Polynomial.C (∏ i, (A.map (evalRingHom (1 : F))) (σ i) i) * X ^ exponent u v := by
    by_cases nz : ∀ i, A (σ i) i ≠ 0
    · choose p hp eq using fun i => GradedDet.entry (graded (σ i) i) (nz i)
      have weight : (∑ i, (u (σ i) + v i)) = ∑ i, 6 * (p i : ℤ) :=
        Finset.sum_congr rfl fun i _ => hp i
      rw [Finset.sum_add_distrib,Equiv.sum_comp σ u,← Finset.mul_sum,← Nat.cast_sum] at weight
      have count : ∑ i, p i = exponent u v := by unfold exponent; omega
      calc
        _ = ∏ i, (Polynomial.C ((A (σ i) i).eval 1) * X ^ p i) :=
          Finset.prod_congr rfl fun i _ => eq i
        _ = _ := by
          rw [Finset.prod_mul_distrib,← map_prod,Finset.prod_pow_eq_pow_sum,count]
          rfl
    · obtain ⟨i,zero⟩ := not_forall.mp nz
      have hi := not_not.mp zero
      have hj : (A.map (evalRingHom (1 : F))) (σ i) i = 0 := by
        rw [Matrix.map_apply,hi,map_zero]
      have ha : (∏ j, A (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      have hb : (∏ j, (A.map (evalRingHom (1 : F))) (σ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hj
      rw [ha,hb,map_zero,zero_mul]
  rw [Matrix.det_apply',Matrix.det_apply',map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [prod σ,map_mul,map_intCast,mul_assoc]

variable {w : Web} {D : View w} {C : Family D} {K : Type} [Field K] {r : Roots K}
  (L : C.ClosedLaw r) (xs ys : Fin k → C.Generator)

def block : Sq (Fin k) := Matrix.of fun i j => L.function (ys j) (xs i)

theorem minor (nz : (L.block xs ys).det ≠ 0) :
    (L.block xs ys).det = X ^ exponent (fun i => (xs i).val.degree) (fun i => (ys i).val.degree) ∧
    ((L.block xs ys).map (evalRingHom (1 : F))).det = 1 := by
  have e := minor_formula (L.block xs ys) (fun i => (xs i).val.degree)
    (fun i => (ys i).val.degree) (fun i j => by rw [add_comm]; exact L.homogeneous _ _)
  have u : ((L.block xs ys).map (evalRingHom (1 : F))).det = 1 := by
    rcases Integral.binary ((L.block xs ys).map (evalRingHom (1 : F))).det with h|h
    · rw [h,map_zero,zero_mul] at e
      contradiction
    exact h
  rw [u,map_one,one_mul] at e
  exact ⟨e,u⟩

variable {L} (P : Points.Expansion C)

def colorVector (n : ℕ) (a : C.Generator) (i : Fin n) := Points.y.total (a.val.entries i.val)

open Points in
theorem unit_dot (dim : n = (enumerate w).size) (a b : C.Generator) :
    bits ((P.law.function a b).eval 1) = dotProduct (colorVector n a) (colorVector n b) := by
  change bits ((GradedDet.polynomial (project (P.monomials a b))).eval 1) = _
  rw [GradedDet.eval_one,at_unit,← P.value a b y (.inr rfl)]
  have replace := List.map_congr_left (l:=C.observed a b)
    fun u hu => Points.read parameters.2.2.2 u (P.even a b u hu)
  rw [replace,Family.observed,Stack.observed_eq _ _ _ _ _ C.double,← dim]
  let l := a.val.entries
  let m := b.val.entries
  have cut (is : List ℕ) : y.total (is.flatMap fun i => (l i).flatMap fun u =>
      (m i).map u.attach) = (is.map fun i => y.total (l i) * y.total (m i)).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      have add (s t : List Roots.Term) : y.total (s ++ t) = y.total s + y.total t := by simp [Point.total]
      rw [List.flatMap_cons,add,rectangle parameters.2.2.2,ih,List.map_cons,List.sum_cons]
  change y.total (Roots.cut n l m) = ∑ i : Fin n, y.total (l i.val) * y.total (m i.val)
  rw [Roots.cut,cut,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range]

open Points in
theorem bound_minor (dim : n = (enumerate w).size) (nz : (P.law.block xs ys).det ≠ 0) :
    k ≤ n := by
  let U : Matrix (Fin k) (Fin n) Points.K := Matrix.of fun i => colorVector n (xs i)
  let V : Matrix (Fin n) (Fin k) Points.K := Matrix.of fun i j => colorVector n (ys j) i
  have eq : ((P.law.block xs ys).map (evalRingHom (1 : F))).map bits = U * V := by
    ext i j
    exact (unit_dot P dim (ys j) (xs i)).trans (dotProduct_comm _ _)
  have det : (U * V).det = 1 := by
    rw [← eq]
    refine (bits.map_det _).symm.trans ?_
    rw [(P.law.minor xs ys nz).2,map_one]
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (det.symm ▸ isUnit_one : IsUnit (U * V).det)
  have full : (U * V).rank = k := (Matrix.rank_unit unit.unit).trans (Fintype.card_fin _)
  rw [← full]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height V)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw
