/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Specialize
import JFlat.Results
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Proposition 5.4. A nonzero term in the determinant has degree
twice the sum of the generator degrees. The coefficient is the determinant
at E = 1. Here the indeterminate X represents E. -/
namespace JFlat.GradedDet
noncomputable section
open Polynomial

theorem entry {p : F[X]} {d : ℤ} (h : Disk.Homogeneous p.coeff d) (nz : p ≠ 0) :
    ∃ k : ℕ, d = 6 * (k : ℤ) ∧ p = C (p.eval 1) * X ^ k := by
  have some_coeff : ∃ k, p.coeff k ≠ 0 := by
    by_contra! zero
    apply nz
    apply AddMonoidAlgebra.ext
    exact Finsupp.ext fun j => by rw [zero,coeff_zero]
  obtain ⟨k,hk⟩ := some_coeff
  have deg := h k hk
  have eq : p = C (p.coeff k) * X ^ k := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [coeff_C_mul_X_pow]
    split
    · next same => rw [same]
    · by_contra hj
      have := h j hj
      omega
  refine ⟨k,deg,?_⟩
  rw [eq]
  simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (A : Matrix ι ι F[X]) (d : ι → ℤ) (n : ℕ)
  (graded : ∀ i j k, (A i j).coeff k ≠ 0 → d i + d j = 6 * (k : ℤ))
  (total : ∑ i, d i = 3 * (n : ℤ))

omit [DecidableEq ι] in
include graded total in
theorem permutation_product (σ : Equiv.Perm ι) :
    (∏ i, A (σ i) i) =
      C (∏ i, (A.map (evalRingHom (1 : F))) (σ i) i) * X ^ n := by
  by_cases nz : ∀ i, A (σ i) i ≠ 0
  · choose k hk eq using fun i => entry (graded (σ i) i) (nz i)
    have weight : (∑ i, (d (σ i) + d i)) = ∑ i, 6 * (k i : ℤ) :=
      Finset.sum_congr rfl fun i _ => hk i
    rw [Finset.sum_add_distrib,Equiv.sum_comp σ d,total,← Finset.mul_sum,
      ← Nat.cast_sum] at weight
    have count : ∑ i, k i = n := by omega
    calc
      _ = ∏ i, (C ((A (σ i) i).eval 1) * X ^ k i) :=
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

include graded total in
theorem det_formula :
    A.det = C ((A.map (evalRingHom (1 : F))).det) * X ^ n := by
  rw [Matrix.det_apply',Matrix.det_apply',map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [permutation_product A d n graded total σ,map_mul,map_intCast,mul_assoc]

include graded total in
theorem det_eq_X_pow_of_isUnit (unit : IsUnit (A.map (evalRingHom (1 : F)))) :
    A.det = X ^ n := by
  have nz := ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  have one : ∀ a : F, a ≠ 0 → a = 1 := by decide
  rw [det_formula A d n graded total,one _ nz,map_one,one_mul]

include graded total in
theorem det_eq_X_pow (full : (A.map (evalRingHom (1 : F))).rank = Fintype.card ι) :
    A.det = X ^ n :=
  det_eq_X_pow_of_isUnit A d n graded total
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr full))

/-- Read the actual finitely supported coefficient vector of a closed pairing. -/
def polynomial (q : ℕ →₀ F) : F[X] := ⟨q⟩

theorem eval_one (q : ℕ →₀ F) : (polynomial q).eval 1 = Disk.unitValue q := by
  rw [eval_eq_sum,Disk.unitValue,Finsupp.linearCombination_apply]
  change q.sum (fun e a => a * (1 : F) ^ e) = q.sum (fun _ a => a • (1 : F))
  simp only [one_pow,smul_eq_mul]

include total in
theorem det_pairing (q : Matrix ι ι (ℕ →₀ F))
    (weight : ∀ i j, Disk.Homogeneous (q i j) (d i + d j))
    (full : (q.map Disk.unitValue).rank = Fintype.card ι) :
    (q.map polynomial).det = X ^ n := by
  apply det_eq_X_pow (q.map polynomial) d n (fun i j => weight i j) total
  have eq : (q.map polynomial).map (evalRingHom (1 : F)) = q.map Disk.unitValue := by
    ext i j
    exact eval_one _
  rw [eq,full]

/-- Match a polynomial Gram block to its binary value at E = 1. -/
def Block {m : ℕ} (G : Matrix (Fin m) (Fin m) F[X]) (deg : Fin m → ℤ)
    (s : ℤ) (g : Bits) : Prop :=
  (∀ i j k, (G i j).coeff k ≠ 0 → deg i + deg j = 6 * (k : ℤ)) ∧
  (∑ i, deg i) = s ∧ G.map (evalRingHom (1 : F)) = decode m m g

/-- Recover an integral matrix from the pairing law on representatives.
Rows index tests and columns index sources. The constant coefficient
recovers the actual pairing in the ordinary quotient. -/
theorem character_block {m : ℕ} {B : Boundary} (χ : Disk.Character B)
    {w : Fin m → B.Free} {c : Fin m → Disk.Column} {s : ℤ} {g : Bits}
    (rep : ∀ i, χ.represents (w i) (c i)) (sum : ∑ i, (c i).degree = s)
    (unit : ∀ i j, digit (Disk.pairing (c j) (c i)) 0 = decode m m g i j) :
    ∃ G : Matrix (Fin m) (Fin m) F[X], Block G (fun i => (c i).degree) s g ∧
      ∀ i j, (G i j).coeff 0 = B.testing (w i) (B.classOf (w j)) := by
  choose q deg value test using fun i j => χ.polynomial (rep j) (rep i)
  refine ⟨Matrix.of fun i j => polynomial (q i j),⟨?_,sum,?_⟩,fun i j => (test i j).symm⟩
  · intro i j k nz
    exact (add_comm _ _).trans (deg i j k nz)
  · ext i j
    exact (eval_one (q i j)).trans ((value i j).trans (unit i j))

theorem Block.det {m : ℕ} {G : Matrix (Fin m) (Fin m) F[X]}
    {deg : Fin m → ℤ} {g : Bits} {s : ℤ} (h : Block G deg s g)
    (full : (decode m m g).rank = m) (r : ℕ) (sum : s = 3 * (r : ℤ)) :
    G.det = X ^ r := by
  apply det_eq_X_pow G deg r h.1 (h.2.1.trans sum)
  rw [h.2.2,full,Fintype.card_fin]

/-- Proposition 5.4(1). The ranks come from the unit blocks of the
W4 certificate. This implication uses no additional finite computation. -/
theorem w4 {z : WResult} (cert : W4Certificate z)
    {A₀ : Matrix (Fin 180) (Fin 180) F[X]} {d₀ : Fin 180 → ℤ}
    {A₁ : Matrix (Fin 168) (Fin 168) F[X]} {d₁ : Fin 168 → ℤ}
    {A₂ : Matrix (Fin 72) (Fin 72) F[X]} {d₂ : Fin 72 → ℤ}
    {A₃ : Matrix (Fin 84) (Fin 84) F[X]} {d₃ : Fin 84 → ℤ}
    (g₀ : Block A₀ d₀ 6 z.unit.g[0]!) (g₁ : Block A₁ d₁ 0 z.unit.g[1]!)
    (g₂ : Block A₂ d₂ 0 z.unit.g[2]!) (g₃ : Block A₃ d₃ 0 z.unit.g[3]!) :
    A₀.det = X ^ 2 ∧ A₁.det = 1 ∧ A₂.det = 1 ∧ A₃.det = 1 :=
  ⟨g₀.det cert.unitForm.2.2.2.1 2 (by decide),
    (g₁.det cert.unitForm.1.1 0 (by decide)).trans (pow_zero _),
    (g₂.det cert.unitForm.2.1.1 0 (by decide)).trans (pow_zero _),
    (g₃.det cert.unitForm.2.2.1.1 0 (by decide)).trans (pow_zero _)⟩

end
end JFlat.GradedDet
