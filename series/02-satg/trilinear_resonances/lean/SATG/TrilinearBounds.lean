import SATG.L1Character
import SATG.Normalisation
import SATG.L3Stability

open scoped BigOperators ComplexConjugate
open Complex

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

variable (d : Data)

/-- Absolute nonprincipal triple product in unnormalised transforms. -/
def spectralTripleSumD (u v w : Weight d.L) : ℝ :=
  ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
    ‖d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖

/-- Absolute nonprincipal triple product in normalised transforms. -/
def spectralTripleSum (u v w : Weight d.L) : ℝ :=
  ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
    ‖d.x u χ.1 * d.x v χ.1 * d.x w χ.1‖

/-- The nonprincipal characters as a finite large-set container. -/
abbrev nonprincipalLargeSet : LargeSet d :=
  Finset.univ.filter fun χ : DirichletCharacter ℂ d.p => χ ≠ 1

/-- The two independently defined nonprincipal sums are literally equal. -/
lemma spectralTripleSum_eq_tripleProductSum (u v w : Weight d.L) :
    d.spectralTripleSum u v w = d.tripleProductSum u v w d.nonprincipalLargeSet := by
  rw [spectralTripleSum, tripleProductSum, nonprincipalLargeSet]
  rw [← Finset.sum_subtype (Finset.univ.filter fun χ : DirichletCharacter ℂ d.p => χ ≠ 1)
    (by intro χ; simp) (fun χ => ‖d.x u χ * d.x v χ * d.x w χ‖)]

/-- The discarded characters relative to a retained set `F`. -/
abbrev discardedLargeSet (F : LargeSet d) : LargeSet d := d.nonprincipalLargeSet \ F

lemma discardedLargeSet_nonprincipal (F : LargeSet d)
    (χ : DirichletCharacter ℂ d.p) (hχ : χ ∈ d.discardedLargeSet F) : χ ≠ 1 := by
  exact (Finset.mem_filter.1 (Finset.sdiff_subset hχ)).2

lemma tripleProductSum_nonprincipal_split (u v w : Weight d.L)
    (F : LargeSet d) (hF : F ⊆ d.nonprincipalLargeSet) :
    d.tripleProductSum u v w (d.discardedLargeSet F) +
        d.tripleProductSum u v w F =
      d.tripleProductSum u v w d.nonprincipalLargeSet := by
  exact Finset.sum_sdiff hF

/-- Exact separation of the principal character in Lemma 2.2's expansion. -/
lemma trilinear_eq_principal_add_nonprincipal (u v w : Weight d.L) :
    d.trilinearSum u v w =
      -(d.D u 1 * d.D v 1 * d.D w 1) / (d.N : ℂ) +
        ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
          d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1 := by
  rw [Character.trilinear_character_expansion, Fintype.sum_eq_add_sum_subtype_ne _ 1,
    Character.charCoefficient_principal]
  ring

lemma norm_principal_le (u v w : Weight d.L) :
    ‖-(d.D u 1 * d.D v 1 * d.D w 1) / (d.N : ℂ)‖ ≤
      (d.L : ℝ) ^ 3 / d.N := by
  have hN : 0 < (d.N : ℝ) := d.N_real_pos_norm
  have hprod : ‖d.D u 1 * d.D v 1 * d.D w 1‖ ≤ (d.L : ℝ) ^ 3 := by
    calc
      ‖d.D u 1 * d.D v 1 * d.D w 1‖ = ‖d.D u 1‖ * ‖d.D v 1‖ * ‖d.D w 1‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ (d.L : ℝ) * d.L * d.L := by
        exact mul_le_mul
          (mul_le_mul (Character.D_norm_le d u 1) (Character.D_norm_le d v 1)
            (norm_nonneg _) (by positivity))
          (Character.D_norm_le d w 1) (norm_nonneg _) (by positivity)
      _ = (d.L : ℝ) ^ 3 := by ring
  rw [norm_div, norm_neg, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hprod hN.le

lemma norm_nonprincipal_le (u v w : Weight d.L) :
    ‖∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
        d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖ ≤
      (Real.sqrt d.p / d.N) * d.spectralTripleSumD u v w := by
  rw [spectralTripleSumD, Finset.mul_sum]
  calc
    _ ≤ ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
        ‖d.charCoefficient χ.1 * d.D u χ.1 * d.D v χ.1 * d.D w χ.1‖ :=
      norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      simp only [norm_mul, Character.norm_charCoefficient_of_ne_one d χ.1 χ.2]
      ring

/-- The elementary bound after separating the principal character. -/
theorem norm_trilinear_le_principal_add_nonprincipal (u v w : Weight d.L) :
    ‖d.trilinearSum u v w‖ ≤ (d.L : ℝ) ^ 3 / d.N +
      (Real.sqrt d.p / d.N) * d.spectralTripleSumD u v w := by
  rw [d.trilinear_eq_principal_add_nonprincipal u v w]
  exact (norm_add_le _ _).trans
    (add_le_add (d.norm_principal_le u v w) (d.norm_nonprincipal_le u v w))

lemma spectralTripleSumD_eq (u v w : Weight d.L) :
    d.spectralTripleSumD u v w = (d.L : ℝ) ^ 3 * d.spectralTripleSum u v w := by
  rw [spectralTripleSumD, spectralTripleSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  simp only [x, norm_div, norm_mul, Complex.norm_natCast]
  have hL : (d.L : ℝ) ≠ 0 := d.L_real_pos_norm.ne'
  field_simp

/-- The same bound using only the normalised absolute triple product. -/
theorem norm_trilinear_le_principal_add_spectral (u v w : Weight d.L) :
    ‖d.trilinearSum u v w‖ ≤ (d.L : ℝ) ^ 3 / d.N +
      (Real.sqrt d.p / d.N) * ((d.L : ℝ) ^ 3 * d.spectralTripleSum u v w) := by
  rw [← d.spectralTripleSumD_eq u v w]
  exact d.norm_trilinear_le_principal_add_nonprincipal u v w

lemma principal_div_Q0 : ((d.L : ℝ) ^ 3 / d.N) / d.Q0 = 1 / Real.sqrt d.N := by
  have hN := d.N_real_pos_norm
  have hsN := Real.sqrt_pos.2 hN
  have hL : (d.L : ℝ) ^ 3 ≠ 0 := (pow_pos d.L_real_pos_norm 3).ne'
  rw [Q0]
  field_simp [hN.ne', hsN.ne', hL, d.L_real_pos_norm.ne']
  rw [Real.sq_sqrt hN.le]

lemma nonprincipal_div_Q0 (u v w : Weight d.L) :
    ((Real.sqrt d.p / d.N) * ((d.L : ℝ) ^ 3 * d.spectralTripleSum u v w)) / d.Q0 =
      Real.sqrt ((d.p : ℝ) / d.N) * d.spectralTripleSum u v w := by
  have hN := d.N_real_pos_norm
  have hsN := Real.sqrt_pos.2 hN
  have hL : (d.L : ℝ) ^ 3 ≠ 0 := (pow_pos d.L_real_pos_norm 3).ne'
  rw [Q0, Real.sqrt_div (Nat.cast_nonneg _) (d.N : ℝ)]
  field_simp [hN.ne', hsN.ne', hL, d.L_real_pos_norm.ne']
  rw [Real.sq_sqrt hN.le]
  ring

/-- Manuscript (3.9) before splitting the small and simultaneously large sets. -/
theorem norm_trilinear_div_Q0_le (u v w : Weight d.L) :
    ‖d.trilinearSum u v w‖ / d.Q0 ≤ 1 / Real.sqrt d.N +
      Real.sqrt ((d.p : ℝ) / d.N) * d.spectralTripleSum u v w := by
  have h := d.norm_trilinear_le_principal_add_spectral u v w
  have hdiv := div_le_div_of_nonneg_right h d.Q0_pos_norm.le
  rw [add_div, d.principal_div_Q0, d.nonprincipal_div_Q0] at hdiv
  exact hdiv

/-- The retained-plus-discarded form of the exact expansion estimate. -/
theorem norm_trilinear_div_Q0_le_retained (u v w : Weight d.L)
    (F : LargeSet d) (hF : F ⊆ d.nonprincipalLargeSet) :
    ‖d.trilinearSum u v w‖ / d.Q0 ≤ 1 / Real.sqrt d.N +
      Real.sqrt ((d.p : ℝ) / d.N) *
        (d.tripleProductSum u v w (d.discardedLargeSet F) +
          d.tripleProductSum u v w F) := by
  have h := d.norm_trilinear_div_Q0_le u v w
  rw [d.spectralTripleSum_eq_tripleProductSum u v w] at h
  rw [← d.tripleProductSum_nonprincipal_split u v w F hF] at h
  exact h

end
end Data
end SATG
