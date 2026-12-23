import SATG.SmallSetLimits

open scoped BigOperators
open Filter Topology

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

/-- Subcritical range implies the frozen range required by CGL. -/
lemma frozenRange_of_subcritical_margin (d : Data) {ε : ℝ} (hε : 0 < ε)
    (hd : (d.p : ℝ) ≤ (d.L : ℝ) ^ (9 / 7 - ε)) : FrozenRange d := by
  have hL : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  apply hd.trans
  apply Real.rpow_le_rpow_of_exponent_le hL
  linarith

lemma error_first_subcritical (d : Data) {ε : ℝ}
    (hd : (d.p : ℝ) ≤ (d.L : ℝ) ^ (9 / 7 - ε)) :
    (d.p : ℝ) ^ (3 / 4 : ℝ) / d.L ≤ (d.L : ℝ) ^ (-(1 / 28 + 3 * ε / 4)) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    _ ≤ ((d.L : ℝ) ^ (9 / 7 - ε)) ^ (3 / 4 : ℝ) / (d.L : ℝ) ^ (1 : ℝ) := by
      simpa only [Real.rpow_one] using
        div_le_div_of_nonneg_right (Real.rpow_le_rpow hp.le hd (by norm_num)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul hL.le, ← Real.rpow_sub hL]
      congr 1
      ring

lemma error_second_subcritical (d : Data) {ε : ℝ}
    (hd : (d.p : ℝ) ≤ (d.L : ℝ) ^ (9 / 7 - ε)) :
    (d.p : ℝ) ^ (7 / 6 : ℝ) / (d.L : ℝ) ^ (3 / 2 : ℝ) ≤
      (d.L : ℝ) ^ (-(7 * ε / 6)) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    _ ≤ ((d.L : ℝ) ^ (9 / 7 - ε)) ^ (7 / 6 : ℝ) / (d.L : ℝ) ^ (3 / 2 : ℝ) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow hp.le hd (by norm_num)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul hL.le, ← Real.rpow_sub hL]
      congr 1
      ring

lemma error_third_subcritical (d : Data) {ε : ℝ}
    (hd : (d.p : ℝ) ≤ (d.L : ℝ) ^ (9 / 7 - ε)) :
    (d.p : ℝ) / (d.L : ℝ) ^ (13 / 10 : ℝ) ≤
      (d.L : ℝ) ^ (-(1 / 70 + ε)) := by
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.hp.pos
  have hL : (0 : ℝ) < d.L := by exact_mod_cast d.hL
  calc
    _ ≤ ((d.L : ℝ) ^ (9 / 7 - ε)) / (d.L : ℝ) ^ (13 / 10 : ℝ) :=
      div_le_div_of_nonneg_right hd (by positivity)
    _ = _ := by
      rw [← Real.rpow_sub hL]
      congr 1
      ring

/-- The exact displayed subcritical error bound in (3.1). -/
theorem errorTerms_le_subcritical (d : Data) {ε : ℝ}
    (hd : (d.p : ℝ) ≤ (d.L : ℝ) ^ (9 / 7 - ε)) :
    d.errorTerms ≤ (d.L : ℝ) ^ (-(1 / 28 + 3 * ε / 4)) +
      (d.L : ℝ) ^ (-(7 * ε / 6)) + (d.L : ℝ) ^ (-(1 / 70 + ε)) := by
  exact add_le_add (add_le_add (error_first_subcritical d hd)
    (error_second_subcritical d hd)) (error_third_subcritical d hd)

/-- The minimum of the three fixed positive subcritical margins. -/
def subcriticalMargin (ε : ℝ) : ℝ :=
  min (min (1 / 28 + 3 * ε / 4) (7 * ε / 6)) (1 / 70 + ε)

lemma subcriticalMargin_pos {ε : ℝ} (hε : 0 < ε) : 0 < subcriticalMargin ε := by
  dsimp [subcriticalMargin]
  positivity

/-- A single explicit negative-power bound, convenient for later limits. -/
theorem E_le_three_margin (d : Data) {ε : ℝ} (hε : 0 < ε)
    (hd : (d.p : ℝ) ≤ (d.L : ℝ) ^ (9 / 7 - ε)) :
    d.E ≤ 3 * (d.L : ℝ) ^ (-subcriticalMargin ε) := by
  have hL : (1 : ℝ) ≤ d.L := by exact_mod_cast d.hL
  have h := (E_le_errorTerms d).trans (errorTerms_le_subcritical d hd)
  have h₁ := error_first_subcritical d hd
  have h₂ := error_second_subcritical d hd
  have h₃ := error_third_subcritical d hd
  have hm₁ : (d.L : ℝ) ^ (-(1 / 28 + 3 * ε / 4)) ≤
      (d.L : ℝ) ^ (-subcriticalMargin ε) := by
    apply Real.rpow_le_rpow_of_exponent_le hL
    exact neg_le_neg (min_le_left _ _ |>.trans (min_le_left _ _))
  have hm₂ : (d.L : ℝ) ^ (-(7 * ε / 6)) ≤
      (d.L : ℝ) ^ (-subcriticalMargin ε) := by
    apply Real.rpow_le_rpow_of_exponent_le hL
    exact neg_le_neg (min_le_left _ _ |>.trans (min_le_right _ _))
  have hm₃ : (d.L : ℝ) ^ (-(1 / 70 + ε)) ≤
      (d.L : ℝ) ^ (-subcriticalMargin ε) := by
    apply Real.rpow_le_rpow_of_exponent_le hL
    exact neg_le_neg (min_le_right _ _)
  calc
    d.E ≤ _ := h
    _ ≤ _ := by linarith

/-- Discarded products vanish in the full subcritical range. -/
theorem tendsto_discarded_subcritical (H : UniformTruncatedThirdMomentStatement)
    (d : ℕ → Data) {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ j, (d j).p ≤ ((d j).L : ℝ) ^ (9 / 7 - ε))
    (u v w : ∀ j, Weight (d j).L)
    (hL : Tendsto (fun j => (d j).L) atTop atTop) :
    Tendsto (fun j => tripleProductSum (d j) (u j) (v j) (w j)
      (discardedCharacters (d j) (simultaneousLarge (d j) (u j) (v j) (w j))))
      atTop (nhds 0) := by
  apply tendsto_discarded_of_error_bound H d (fun j => frozenRange_of_subcritical_margin (d j) hε (hd j))
    u v w (subcriticalMargin_pos hε) (by norm_num : (0 : ℝ) ≤ 3)
    (fun j => E_le_three_margin (d j) hε (hd j)) hL

end
end Data
end SATG
