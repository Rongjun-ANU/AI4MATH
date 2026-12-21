/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Linear
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Proposition 5.4. Work in coordinates of the free ordinary lattice.
T has the sampled generators as columns. The integral Gram matrix is
Tᵀ H T. Factoring columns directly avoids choosing Smith bases. -/
namespace JFlat.Integral
noncomputable section
open Polynomial Matrix
abbrev S := Polynomial F
abbrev atZero : S →+* F := evalRingHom 0

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Sq (ι : Type) := Matrix ι ι S

theorem binary (x : F) : x = 0 ∨ x = 1 := by revert x; decide

theorem split (p : S) : ∃ q : S, p = X * q + C (atZero p) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0,by simp [atZero]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,?_⟩
    rw [map_add,map_add,mul_add,add_add_add_comm,← ha,← hb]
  | monomial k a _ =>
    refine ⟨C a * X^k,?_⟩
    have z : atZero (C a * X ^ (k + 1)) = 0 := by simp [atZero]
    rw [z,map_zero,add_zero,pow_succ]
    ac_rfl

theorem divides {p : S} (h : atZero p = 0) : ∃ q : S, p = X * q := by
  obtain ⟨q,e⟩ := split p
  exact ⟨q,by simpa [h] using e⟩

theorem constant_one {p : S} (ne : p ≠ 0) (d : p.natDegree = 0) : p = 1 := by
  rw [eq_C_of_natDegree_eq_zero d] at ne ⊢
  rcases binary (p.coeff 0) with h|h
  · exact False.elim (ne (by simp [h]))
  · simp [h]

/-- Over the binary polynomial ring there are no nontrivial scalar units. -/
theorem square_index {p q : S} (h : p^2 * q = X^2) :
    p = 1 ∨ (p = X ∧ q = 1) := by
  have ne : p^2 * q ≠ 0 := by rw [h]; exact pow_ne_zero _ X_ne_zero
  have pn : p ≠ 0 := fun e => ne (by simp [e])
  have qn := right_ne_zero_of_mul ne
  have d := congrArg natDegree h
  rw [natDegree_mul (pow_ne_zero _ pn) qn,natDegree_pow,natDegree_pow,natDegree_X] at d
  by_cases p0 : p.natDegree = 0
  · exact .inl (constant_one pn p0)
  have one : q = 1 := constant_one qn (by omega)
  have z := congrArg atZero h
  rw [one,map_mul,map_pow,map_one,mul_one,map_pow] at z
  have hz : atZero p = 0 := by
    by_contra u
    exact pow_ne_zero 2 u (by simpa [atZero] using z)
  have e := eq_X_add_C_of_degree_le_one (p:=p)
    (by simpa using degree_le_of_natDegree_le (show p.natDegree ≤ 1 by omega))
  rw [← show atZero p = p.coeff 0 from (coeff_zero_eq_eval_zero p).symm,hz,map_zero,add_zero] at e
  rcases binary (p.coeff 1) with k|k
  · exact False.elim (pn (by simpa [k] using e))
  · exact .inr ⟨by simpa [k] using e,one⟩

theorem index {G H T : Sq ι} (form : G = Tᵀ * H * T) (disc : G.det = X^2) :
    T.det = 1 ∨ (T.det = X ∧ H.det = 1) := by
  apply square_index
  rw [form,det_mul,det_mul,det_transpose] at disc
  rw [sq,mul_assoc,mul_comm T.det H.det,← mul_assoc]
  exact disc

theorem onto {T : Sq ι} (h : T.det = 1) : Function.Surjective T.mulVec :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (T.isUnit_iff_isUnit_det.mpr (h.symm ▸ isUnit_one))

theorem faithful {T : Sq ι} (h : T.det = 1) : Function.Injective T.mulVec :=
  mulVec_injective_of_det_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (by rw [h]; exact one_ne_zero))

theorem faithful_zero {T : Sq ι} (h : T.det = 1) :
    Function.Injective (T.map atZero).mulVec := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  have e : (T.map atZero).det = atZero T.det := (atZero.map_det T).symm
  rw [isUnit_iff_isUnit_det,e,h,map_one]
  exact isUnit_one

/-- A zero column after reduction is precisely a divisible integral
column. Replacing it by its quotient divides the determinant by X. -/
theorem factor {T : Sq ι} {p : ι} (z : ∀ i, atZero (T i p) = 0) :
    ∃ U : Sq ι, T.det = X * U.det ∧ T.col p = (X : S) • U.col p ∧
      ∀ j, j ≠ p → T.col j = U.col j := by
  choose v hv using fun i => divides (z i)
  have eq : T.col p = (X : S) • v := funext hv
  refine ⟨T.updateCol p v,?_,?_,?_⟩
  · have t := det_updateCol_smul T p (X : S) v
    rw [← eq,show T.updateCol p (T.col p) = T from updateCol_eq_self T p] at t
    exact t
  · rw [eq]
    congr 1
    funext i
    exact (updateCol_self ..).symm
  · intro j hj
    funext i
    exact (updateCol_ne hj).symm

theorem factors {G : Sq ι} {p q : ι} (different : p ≠ q)
    (disc : G.det = X^2) (fp : ∀ i, atZero (G i p) = 0)
    (fq : ∀ i, atZero (G i q) = 0) :
    ∃ U : Sq ι, U.det = 1 ∧ G = U * diagonal (fun i => if i = p ∨ i = q then X else 1) := by
  obtain ⟨V,dv,cp,left⟩ := factor fp
  have h : ∀ i, atZero (V i q) = 0 := by
    intro i
    change atZero (V.col q i) = 0
    rw [← left _ different.symm]
    exact fq i
  obtain ⟨U,du,cq,right⟩ := factor h
  refine ⟨U,?_,?_⟩
  · rw [dv,du,sq] at disc
    apply mul_left_cancel₀ (X_ne_zero (R:=F))
    apply mul_left_cancel₀ (X_ne_zero (R:=F))
    rwa [mul_one]
  · ext i j : 1
    rw [mul_diagonal]
    change G.col j i = U.col j i * _
    by_cases a : j = p
    · subst j
      rw [cp,right p different,Pi.smul_apply,smul_eq_mul,ite_eq_left (.inl rfl),mul_comm]
    · rw [left j a]
      by_cases b : j = q
      · subst j
        rw [cq,Pi.smul_apply,smul_eq_mul,ite_eq_left (.inr rfl),mul_comm]
      · rw [right j b,ite_eq_right (not_or.mpr ⟨a,b⟩),mul_one]

/-- With dual coordinates given by pairing against the sampled basis,
every element of the dual becomes a sample after multiplication by E. -/
theorem dual_killed {G : Sq ι} {p q : ι} (different : p ≠ q)
    (disc : G.det = X^2) (fp : ∀ i, atZero (G i p) = 0)
    (fq : ∀ i, atZero (G i q) = 0) (v : ι → S) :
    ∃ w, G.mulVec w = (X : S) • v := by
  obtain ⟨U,d,rfl⟩ := factors different disc fp fq
  obtain ⟨a,rfl⟩ := onto d v
  refine ⟨fun i => if i = p ∨ i = q then a i else X * a i,?_⟩
  rw [← mulVec_mulVec,← mulVec_smul]
  congr 1
  funext i
  rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
  split <;> simp

/-- The radical at zero is exactly the two indicated coordinate lines. -/
theorem radical {G : Sq ι} {p q : ι} (different : p ≠ q)
    (disc : G.det = X^2) (fp : ∀ i, atZero (G i p) = 0)
    (fq : ∀ i, atZero (G i q) = 0) (v : ι → F) :
    (G.map atZero).mulVec v = 0 ↔ ∀ i, i ≠ p → i ≠ q → v i = 0 := by
  obtain ⟨U,d,rfl⟩ := factors different disc fp fq
  let s := fun i => if i = p ∨ i = q then (X : S) else 1
  have map : (diagonal s).map atZero = diagonal (atZero ∘ s) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [Matrix.map_mul,map,← mulVec_mulVec,(faithful_zero d).eq_iff' (mulVec_zero _)]
  constructor
  · intro h i a b
    have e := congrFun h i
    simpa [mulVec_diagonal,s,a,b] using e
  · intro h
    funext i
    by_cases e : i = p ∨ i = q
    · simp [mulVec_diagonal,s,e,atZero]
    · simp [mulVec_diagonal,s,e,h i (not_or.mp e).1 (not_or.mp e).2]

end
end JFlat.Integral
