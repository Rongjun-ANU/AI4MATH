import SATG.Defs
import Mathlib.Analysis.CStarAlgebra.Matrix

open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.L2Operator
open Complex

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000

/-- The Frobenius-majorant form of the row-sum bound: a matrix with unit
 diagonal and off-diagonal entries at most `δ` has operator norm at most
 `1 + card ι * δ`.  This formulation also covers the empty index type. -/
lemma l2_opNorm_le_one_add_card_mul_of_unit_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hdiag : ∀ i, G i i = 1)
    (hoff : ∀ i j, i ≠ j → ‖G i j‖ ≤ δ) :
    ‖G‖ ≤ 1 + (Fintype.card ι : ℝ) * δ := by
  let H : Matrix ι ι ℂ := G - 1
  have hHdiag (i : ι) : H i i = 0 := by simp [H, hdiag]
  have hHoff (i j : ι) (hij : i ≠ j) : ‖H i j‖ ≤ δ := by
    simpa [H, Matrix.one_apply, hij] using hoff i j hij
  have hH : @norm (Matrix ι ι ℂ) Matrix.normedAddCommGroup.toNorm H ≤ δ := by
    apply (@Matrix.norm_le_iff ι ι ℂ _ _ _ δ hδ H).2
    intro i j
    by_cases hij : i = j
    · subst j
      simp [hHdiag, hδ]
    · exact hHoff i j hij
  have hOne : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [show (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ => 1) by
      ext i j
      by_cases h : i = j
      · subst j; simp
      · simp [h], Matrix.l2_opNorm_diagonal]
    exact pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun i => by simp
  have hcard : Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)) =
      (Fintype.card ι : ℝ) := by
    rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]
  have hOp : ‖H‖ ≤ Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)) *
      (@norm (Matrix ι ι ℂ) Matrix.normedAddCommGroup.toNorm H) :=
    Matrix.l2_opNorm_le_sqrt_card_mul_norm H
  have hprod : Real.sqrt ((Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)) *
      (@norm (Matrix ι ι ℂ) Matrix.normedAddCommGroup.toNorm H) ≤
      (Fintype.card ι : ℝ) * δ := by
    rw [hcard]
    exact mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
  have hHL2 : ‖H‖ ≤ (Fintype.card ι : ℝ) * δ := hOp.trans hprod
  have hGH : (1 : Matrix ι ι ℂ) + H = G := by
    dsimp [H]
    abel
  have hn := norm_add_le (1 : Matrix ι ι ℂ) H
  have h1 : ‖G‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖H‖ := by
    simpa only [hGH] using hn
  have h2 : ‖(1 : Matrix ι ι ℂ)‖ + ‖H‖ ≤ 1 + ‖H‖ := by
    linarith [hOne]
  have h3 : 1 + ‖H‖ ≤ 1 + (Fintype.card ι : ℝ) * δ := by
    linarith [hHL2]
  exact h1.trans (h2.trans h3)

/-- Squared Euclidean norm bound for a matrix acting on a vector. -/
lemma sum_norm_mulVec_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (a : κ → ℂ) :
    (∑ i, ‖A.mulVec a i‖ ^ 2) ≤ ‖A‖ ^ 2 * ∑ j, ‖a j‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg (WithLp.toLp 2 (A.mulVec a)))
    (A.l2_opNorm_mulVec a) 2
  simpa only [mul_pow, EuclideanSpace.norm_sq_eq] using h

/-- Coefficient-space duality, expressed through the adjoint Gram matrix. -/
lemma sum_norm_mulVec_sq_le_of_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (G : Matrix ι ι ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hgram : A * Aᴴ = (c : ℂ) • G) (a : κ → ℂ) :
    (∑ i, ‖A.mulVec a i‖ ^ 2) ≤ c * ‖G‖ * ∑ j, ‖a j‖ ^ 2 := by
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hs
  have hnorm : ‖A‖ ^ 2 = c * ‖G‖ := by
    rw [pow_two ‖A‖, ← hs, hgram, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hc]
  rw [← hnorm]
  exact sum_norm_mulVec_sq_le A a

/-- The precise Pólya–Vinogradov interval estimate used below.  This is a
 proposition, not an axiom: every downstream theorem takes a proof explicitly. -/
def PolyaVinogradovIntervalBound : Prop :=
  ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
    ∀ M N : ℤ, ‖∑ n ∈ Finset.Icc M N, χ (n : ZMod q)‖ ≤
      2 * Real.sqrt q * Real.log q

/-- The simultaneous large set, as an arbitrary finite set of characters. -/
abbrev LargeSet (d : Data) := Finset (DirichletCharacter ℂ d.p)

/-- The transform matrix whose rows are indexed by a finite character set. -/
def transformMatrix (d : Data) (F : LargeSet d) :
    Matrix {χ // χ ∈ F} (Fin d.L) ℂ :=
  fun χ i => χ.1 (d.intervalResidue i)

/-- The Hermitian Gram matrix from manuscript §3.2. -/
def gram (d : Data) (F : LargeSet d) : Matrix {χ // χ ∈ F} {χ // χ ∈ F} ℂ :=
  fun χ ψ => (d.L : ℂ)⁻¹ * ∑ i,
    χ.1 (d.intervalResidue i) * (starRingEnd ℂ) (ψ.1 (d.intervalResidue i))

lemma gram_intervalResidue_ne_zero (d : Data) (i : Fin d.L) : d.intervalResidue i ≠ 0 := by
  rw [Data.intervalResidue, Ne, ZMod.natCast_eq_zero_iff]
  have hb := intervalIndex_bounds d i
  have h2L := d.h2L
  have hL := d.hL
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

lemma gram_intervalResidue_isUnit (d : Data) (i : Fin d.L) : IsUnit (d.intervalResidue i) :=
  isUnit_iff_ne_zero.mpr (gram_intervalResidue_ne_zero d i)

lemma gram_norm_character_intervalResidue (d : Data) (χ : DirichletCharacter ℂ d.p)
    (i : Fin d.L) : ‖χ (d.intervalResidue i)‖ = 1 := by
  let u := (gram_intervalResidue_isUnit d i).unit
  have hu : (u : ZMod d.p) = d.intervalResidue i := u.isUnit.unit_spec
  rw [← hu]
  exact χ.unit_norm_eq_one u

lemma transformMatrix_mulVec (d : Data) (F : LargeSet d) (a : Weight d.L)
    (χ : {χ // χ ∈ F}) :
    (transformMatrix d F).mulVec (fun i => (a i : ℂ)) χ = D d a χ.1 := by
  simp only [transformMatrix, Matrix.mulVec, dotProduct, D]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma transformMatrix_mul_conjTranspose (d : Data) (F : LargeSet d) :
    transformMatrix d F * (transformMatrix d F)ᴴ = (d.L : ℂ) • gram d F := by
  ext χ ψ
  simp [transformMatrix, gram, Matrix.mul_apply, d.hL.ne']

lemma gram_diagonal (d : Data) (F : LargeSet d) (χ : {χ // χ ∈ F}) :
    gram d F χ χ = 1 := by
  have hL : (d.L : ℂ) ≠ 0 := by exact_mod_cast d.hL.ne'
  rw [gram]
  have hterm : ∀ i : Fin d.L,
      χ.1 (d.intervalResidue i) * (starRingEnd ℂ) (χ.1 (d.intervalResidue i)) = 1 := by
    intro i
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
      gram_norm_character_intervalResidue]
    norm_num
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp [hL]

lemma gram_off_diagonal_eq_quotient (d : Data) (F : LargeSet d)
    (χ ψ : {χ // χ ∈ F}) :
    gram d F χ ψ = (d.L : ℂ)⁻¹ *
      ∑ i, (χ.1 * ψ.1⁻¹) (d.intervalResidue i) := by
  rw [gram]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [MulChar.mul_apply, ← MulChar.star_apply']
  rfl

lemma gram_quotient_ne_one {p : ℕ} {χ ψ : DirichletCharacter ℂ p} (h : χ ≠ ψ) :
    χ * ψ⁻¹ ≠ 1 := by
  simpa only [ne_eq, mul_inv_eq_one] using h

lemma gram_sum_interval_eq_Icc (d : Data) (θ : DirichletCharacter ℂ d.p) :
    (∑ i : Fin d.L, θ (d.intervalResidue i)) =
      ∑ n ∈ Finset.Icc ((d.L : ℤ) + 1) (2 * (d.L : ℤ)),
        θ (n : ZMod d.p) := by
  change (∑ i : Fin d.L, θ ((d.L + i.val + 1 : ℕ) : ZMod d.p)) = _
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, addLeftEmbedding_apply,
    Nat.castEmbedding_apply]
  have heq : 2 * (d.L : ℤ) + 1 - ((d.L : ℤ) + 1) = (d.L : ℤ) := by ring
  have hlen : (2 * (d.L : ℤ) + 1 - ((d.L : ℤ) + 1)).toNat = d.L := by
    rw [heq]
    simp
  rw [hlen, Fin.sum_univ_eq_sum_range
    (fun n : ℕ => θ ((d.L + n + 1 : ℕ) : ZMod d.p)) d.L]
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  push_cast
  ring

lemma gram_norm_sum_interval_le (d : Data) (hpv : PolyaVinogradovIntervalBound)
    (θ : DirichletCharacter ℂ d.p) (hθ : θ ≠ 1) :
    ‖∑ i : Fin d.L, θ (d.intervalResidue i)‖ ≤
      2 * Real.sqrt d.p * Real.log d.p := by
  rw [gram_sum_interval_eq_Icc d θ]
  exact hpv hθ ((d.L : ℤ) + 1) (2 * (d.L : ℤ))

lemma norm_gram_off_diagonal_le (d : Data) (hpv : PolyaVinogradovIntervalBound)
    (F : LargeSet d) (χ ψ : {χ // χ ∈ F}) (hχψ : χ ≠ ψ) :
    ‖gram d F χ ψ‖ ≤ 2 * Real.sqrt d.p * Real.log d.p / d.L := by
  rw [gram_off_diagonal_eq_quotient]
  have hne : χ.1 ≠ ψ.1 := fun h => hχψ (Subtype.ext h)
  have hb := gram_norm_sum_interval_le d hpv (χ.1 * ψ.1⁻¹) (gram_quotient_ne_one hne)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    (d.L : ℝ)⁻¹ * ‖∑ i, (χ.1 * ψ.1⁻¹) (d.intervalResidue i)‖ ≤
        (d.L : ℝ)⁻¹ * (2 * Real.sqrt d.p * Real.log d.p) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hL.le)
    _ = 2 * Real.sqrt d.p * Real.log d.p / d.L := by ring

/-- Manuscript (3.6), with the explicit Pólya–Vinogradov premise. -/
lemma gram_operator_norm_le (d : Data) (hpv : PolyaVinogradovIntervalBound)
    (F : LargeSet d) :
    ‖gram d F‖ ≤ 1 + (F.card : ℝ) *
      (2 * Real.sqrt d.p * Real.log d.p / d.L) := by
  have h := l2_opNorm_le_one_add_card_mul_of_unit_diagonal (gram d F)
    (2 * Real.sqrt d.p * Real.log d.p / d.L) (by positivity)
    (gram_diagonal d F) (fun χ ψ hχψ => norm_gram_off_diagonal_le d hpv F χ ψ hχψ)
  simpa using h

/-- Manuscript (3.7) in unnormalised transform coordinates. -/
lemma largeSet_transform_energy_le (d : Data) (hpv : PolyaVinogradovIntervalBound)
    (F : LargeSet d) (a : Weight d.L) :
    (∑ χ : {χ // χ ∈ F}, ‖D d a χ.1‖ ^ 2) ≤
      d.L * (1 + (F.card : ℝ) * (2 * Real.sqrt d.p * Real.log d.p / d.L)) *
        ∑ i, ‖(a i : ℂ)‖ ^ 2 := by
  have h := sum_norm_mulVec_sq_le_of_gram
    (transformMatrix d F) (gram d F) (d.L : ℝ) (by positivity)
    (transformMatrix_mul_conjTranspose d F) (fun i => (a i : ℂ))
  simp only [transformMatrix_mulVec] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gram_operator_norm_le d hpv F) (by positivity))
    (by positivity))

lemma gram_weight_norm_le_one (d : Data) (a : Weight d.L) (i : Fin d.L) : ‖(a i : ℂ)‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using (a i).property

lemma gram_weight_sum_norm_sq_le (d : Data) (a : Weight d.L) : ∑ i, ‖(a i : ℂ)‖ ^ 2 ≤ d.L := by
  calc
    (∑ i, ‖(a i : ℂ)‖ ^ 2) ≤ ∑ _i : Fin d.L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := pow_le_pow_left₀ (norm_nonneg (a i : ℂ)) (gram_weight_norm_le_one d a i) 2
      simpa using h
    _ = d.L := by simp

lemma D_eq_L_mul_x (d : Data) (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) :
    D d a χ = (d.L : ℂ) * x d a χ := by
  rw [x]
  have hL : (d.L : ℂ) ≠ 0 := by exact_mod_cast d.hL.ne'
  field_simp

/-- Normalised second moment on an arbitrary finite character set, given only
 a bound for its Gram operator norm. -/
lemma largeSet_energy_le_of_gram_bound (d : Data) (F : LargeSet d) (a : Weight d.L)
    (C : ℝ) (hC : 0 ≤ C) (hG : ‖gram d F‖ ≤ C) :
    (∑ χ : {χ // χ ∈ F}, ‖x d a χ.1‖ ^ 2) ≤ C := by
  have h := sum_norm_mulVec_sq_le_of_gram
    (transformMatrix d F) (gram d F) (d.L : ℝ) (by positivity)
    (transformMatrix_mul_conjTranspose d F) (fun i => (a i : ℂ))
  simp only [transformMatrix_mulVec] at h
  have hle : (d.L : ℝ) * ‖gram d F‖ * (∑ i, ‖(a i : ℂ)‖ ^ 2) ≤
      (d.L : ℝ) * C * d.L := by
    have h1 : (d.L : ℝ) * ‖gram d F‖ ≤ (d.L : ℝ) * C :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : (d.L : ℝ) * ‖gram d F‖ * (∑ i, ‖(a i : ℂ)‖ ^ 2) ≤
        (d.L : ℝ) * C * (∑ i, ‖(a i : ℂ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_left (gram_weight_sum_norm_sq_le d a) (by positivity))
  have hsum : (∑ χ : {χ // χ ∈ F}, ‖D d a χ.1‖ ^ 2) =
      (d.L : ℝ) ^ 2 * ∑ χ : {χ // χ ∈ F}, ‖x d a χ.1‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [D_eq_L_mul_x, norm_mul, Complex.norm_natCast, mul_pow]
  rw [hsum] at h
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  have hL2 : (0 : ℝ) < (d.L : ℝ) ^ 2 := sq_pos_of_pos hL
  refine le_of_mul_le_mul_left ?_ hL2
  calc
    (d.L : ℝ) ^ 2 * (∑ χ : {χ // χ ∈ F}, ‖x d a χ.1‖ ^ 2) ≤
        (d.L : ℝ) * ‖gram d F‖ * (∑ i, ‖(a i : ℂ)‖ ^ 2) := h
    _ ≤ (d.L : ℝ) * C * d.L := hle
    _ = (d.L : ℝ) ^ 2 * C := by ring

/-- Manuscript (3.7), including the empty large set. -/
lemma largeSet_energy_le (d : Data) (hpv : PolyaVinogradovIntervalBound)
    (F : LargeSet d) (a : Weight d.L) :
    (∑ χ : {χ // χ ∈ F}, ‖x d a χ.1‖ ^ 2) ≤
      1 + (F.card : ℝ) * (2 * Real.sqrt d.p * Real.log d.p / d.L) :=
  largeSet_energy_le_of_gram_bound d F a _ (by positivity) (gram_operator_norm_le d hpv F)

/-- Small finite sets need no Pólya–Vinogradov input. -/
lemma gram_operator_norm_le_one_of_card_le_one (d : Data) (F : LargeSet d)
    (hF : F.card ≤ 1) : ‖gram d F‖ ≤ 1 := by
  have h := l2_opNorm_le_one_add_card_mul_of_unit_diagonal (gram d F) 0 le_rfl
    (gram_diagonal d F) (by
      intro χ ψ hχψ
      exfalso
      apply hχψ
      apply Subtype.ext
      exact Finset.card_le_one.mp hF χ.1 χ.2 ψ.1 ψ.2)
  simpa using h

lemma largeSet_energy_le_one_of_card_le_one (d : Data) (F : LargeSet d)
    (hF : F.card ≤ 1) (a : Weight d.L) :
    (∑ χ : {χ // χ ∈ F}, ‖x d a χ.1‖ ^ 2) ≤ 1 :=
  largeSet_energy_le_of_gram_bound d F a 1 zero_le_one
    (gram_operator_norm_le_one_of_card_le_one d F hF)

lemma largeSet_energy_empty (d : Data) (a : Weight d.L) :
    (∑ χ : {χ // χ ∈ (∅ : LargeSet d)}, ‖x d a χ.1‖ ^ 2) = 0 := by
  simp

lemma largeSet_energy_singleton (d : Data) (θ : DirichletCharacter ℂ d.p)
    (a : Weight d.L) :
    (∑ χ : {χ // χ ∈ ({θ} : LargeSet d)}, ‖x d a χ.1‖ ^ 2) ≤ 1 := by
  apply largeSet_energy_le_one_of_card_le_one
  simp

end
end Data
end SATG
