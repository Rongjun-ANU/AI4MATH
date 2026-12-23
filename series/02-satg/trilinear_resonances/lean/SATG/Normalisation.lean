import SATG.Statements

open scoped BigOperators
open Filter Topology

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

variable (d : Data)

lemma N_pos_norm : 0 < d.N := by
  have hp := d.two_lt_p
  dsimp [N]
  omega

lemma N_real_pos_norm : 0 < (d.N : ℝ) := by exact_mod_cast d.N_pos_norm
lemma L_real_pos_norm : 0 < (d.L : ℝ) := by exact_mod_cast d.hL
lemma p_real_pos_norm : 0 < (d.p : ℝ) := by exact_mod_cast d.hp.pos

lemma Q0_pos_norm : 0 < d.Q0 := by
  dsimp [Q0]
  exact div_pos (pow_pos d.L_real_pos_norm 3) (Real.sqrt_pos.2 d.N_real_pos_norm)

lemma L_rpow_three_halves_pos : 0 < (d.L : ℝ) ^ (3 / 2 : ℝ) :=
  Real.rpow_pos_of_pos d.L_real_pos_norm _

lemma L_rpow_three_halves_sq :
    ((d.L : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (d.L : ℝ) ^ 3 := by
  calc
    ((d.L : ℝ) ^ (3 / 2 : ℝ)) ^ 2 =
        (d.L : ℝ) ^ ((3 / 2 : ℝ) * (2 : ℕ)) :=
      (Real.rpow_mul_natCast (Nat.cast_nonneg _) _ 2).symm
    _ = (d.L : ℝ) ^ (3 : ℝ) := by norm_num
    _ = (d.L : ℝ) ^ 3 := Real.rpow_natCast _ _

/-- Exact comparison between the two normalisations in Theorem 1.1. -/
lemma M_ratio_identity :
    d.M / ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p) =
      (d.Q / d.Q0) * (Real.sqrt d.p / Real.sqrt d.N) := by
  have hLr := d.L_rpow_three_halves_pos.ne'
  have hsp := (Real.sqrt_pos.2 d.p_real_pos_norm).ne'
  have hsN := (Real.sqrt_pos.2 d.N_real_pos_norm).ne'
  have hL3 : (d.L : ℝ) ^ 3 ≠ 0 := (pow_pos d.L_real_pos_norm 3).ne'
  rw [M, Q0]
  field_simp [hLr, hsp, hsN, hL3]
  rw [d.L_rpow_three_halves_sq]
  field_simp [hL3, d.L_real_pos_norm.ne']

lemma p_div_N_eq : (d.p : ℝ) / d.N = 1 + 1 / d.N := by
  have hN := d.N_real_pos_norm.ne'
  have hpN : (d.p : ℝ) = d.N + 1 := by
    dsimp [N]
    have hp : 1 ≤ d.p := d.hp.pos
    push_cast [Nat.cast_sub hp]
    ring
  rw [hpN]
  field_simp

lemma sqrt_ratio_eq :
    Real.sqrt d.p / Real.sqrt d.N = Real.sqrt (1 + 1 / (d.N : ℝ)) := by
  rw [← Real.sqrt_div (Nat.cast_nonneg _) (d.N : ℝ), d.p_div_N_eq]

lemma sqrt_ratio_bounds :
    1 ≤ Real.sqrt d.p / Real.sqrt d.N ∧
      Real.sqrt d.p / Real.sqrt d.N ≤ 1 + 1 / (d.N : ℝ) := by
  rw [d.sqrt_ratio_eq]
  have ht : 0 ≤ 1 / (d.N : ℝ) := by positivity
  constructor
  · exact Real.one_le_sqrt.mpr (by linarith)
  · apply (Real.sqrt_le_left (by linarith : (0 : ℝ) ≤ 1 + 1 / d.N)).mpr
    nlinarith [sq_nonneg (1 / (d.N : ℝ))]

/-- The product error estimate used to replace `√(p-1)` by `√p`. -/
lemma mul_sub_one_abs_le {q s : ℝ} (hs : 1 ≤ s) :
    |q * s - 1| ≤ |q - 1| * (1 + |s - 1|) + |s - 1| := by
  have hdecomp : q * s - 1 = (q - 1) * s + (s - 1) := by ring
  rw [hdecomp]
  calc
    |(q - 1) * s + (s - 1)| ≤ |(q - 1) * s| + |s - 1| := abs_add_le _ _
    _ = |q - 1| * s + |s - 1| := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s)]
    _ ≤ |q - 1| * (1 + |s - 1|) + |s - 1| := by
      have hsabs : s = 1 + |s - 1| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ s - 1)]
        ring
      rw [← hsabs]

lemma L_le_N : d.L ≤ d.N := by
  have h2L := d.h2L
  dsimp [N]
  omega

lemma sqrt_ratio_error_le_one_div_L :
    Real.sqrt d.p / Real.sqrt d.N - 1 ≤ 1 / (d.L : ℝ) := by
  have hN := d.sqrt_ratio_bounds.2
  have hLN : (d.L : ℝ) ≤ d.N := by exact_mod_cast d.L_le_N
  have hdiv : 1 / (d.N : ℝ) ≤ 1 / (d.L : ℝ) :=
    one_div_le_one_div_of_le d.L_real_pos_norm hLN
  linarith

lemma div_sub_one_abs_le {r s : ℝ} (hs : 1 ≤ s) :
    |r / s - 1| ≤ |r - 1| + |s - 1| := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hid : r / s - 1 = (r - s) / s := by field_simp [hs0.ne']
  rw [hid, abs_div, abs_of_nonneg hs0.le]
  have hdiv : |r - s| / s ≤ |r - s| := by
    apply (div_le_iff₀ hs0).2
    have hmul := mul_le_mul_of_nonneg_left hs (abs_nonneg (r - s))
    nlinarith
  have habs : |r - s| ≤ |r - 1| + |s - 1| := by
    calc
      |r - s| = |(r - 1) + (1 - s)| := by congr 1; ring
      _ ≤ |r - 1| + |1 - s| := abs_add_le _ _
      _ = |r - 1| + |s - 1| := by rw [abs_sub_comm 1 s]
  exact hdiv.trans habs

/-- Sharp `Q/Q₀` asymptotics imply the manuscript's equivalent `M`
statement, uniformly over the same admissible data. -/
theorem uniformMagnitude_implies_uniformM {β : ℝ}
    (H : UniformMagnitudeStatement β) : UniformMStatement β := by
  intro ε hε
  obtain ⟨Lq, Hq⟩ := H (ε / 4) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (4 / ε))
  refine ⟨max Lq n, ?_⟩
  intro d hd hL
  have hLq : Lq ≤ d.L := (le_max_left _ _).trans hL
  have hnL : n ≤ d.L := (le_max_right _ _).trans hL
  have hq := Hq d hd hLq
  have hs := d.sqrt_ratio_bounds
  have hserror := d.sqrt_ratio_error_le_one_div_L
  have hnLr : (n : ℝ) ≤ d.L := by exact_mod_cast hnL
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hnε : 4 / ε < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hL1 : (1 : ℝ) < d.L := hn1.trans_le hnLr
  have hLε : 4 / ε < (d.L : ℝ) := hnε.trans_le hnLr
  have hdiv1 : 1 / (d.L : ℝ) < 1 := by
    simpa using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hL1
  have hone : (1 : ℝ) = (4 / ε) * (ε / 4) := by
    field_simp [ne_of_gt hε]
  have hprod : 1 < (d.L : ℝ) * (ε / 4) := by
    rw [hone]
    exact mul_lt_mul_of_pos_right hLε (by positivity)
  have hdivε : 1 / (d.L : ℝ) < ε / 4 := by
    apply (div_lt_iff₀ d.L_real_pos_norm).2
    nlinarith
  have hsabs : |Real.sqrt d.p / Real.sqrt d.N - 1| =
      Real.sqrt d.p / Real.sqrt d.N - 1 :=
    abs_of_nonneg (by linarith [hs.1])
  have hsε : |Real.sqrt d.p / Real.sqrt d.N - 1| < ε / 4 := by
    rw [hsabs]
    exact hserror.trans_lt hdivε
  have hs1 : |Real.sqrt d.p / Real.sqrt d.N - 1| ≤ 1 := by
    rw [hsabs]
    exact (hserror.trans_lt hdiv1).le
  rw [d.M_ratio_identity]
  apply (mul_sub_one_abs_le hs.1).trans
  have hmulq := mul_le_mul_of_nonneg_right hq
    (show 0 ≤ 1 + |Real.sqrt d.p / Real.sqrt d.N - 1| by positivity)
  have hmuls := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ ε / 4 by positivity)
  linarith

/-- The reverse normalisation implication, with the same uniform quantifiers. -/
theorem uniformM_implies_uniformMagnitude {β : ℝ}
    (H : UniformMStatement β) : UniformMagnitudeStatement β := by
  intro ε hε
  obtain ⟨Lr, Hr⟩ := H (ε / 4) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / ε : ℝ)
  refine ⟨max Lr n, ?_⟩
  intro d hd hL
  have hLr : Lr ≤ d.L := (le_max_left _ _).trans hL
  have hnL : n ≤ d.L := (le_max_right _ _).trans hL
  have hr := Hr d hd hLr
  have hnLr : (n : ℝ) ≤ d.L := by exact_mod_cast hnL
  have hLε : 4 / ε < (d.L : ℝ) := hn.trans_le hnLr
  have hone : (1 : ℝ) = (4 / ε) * (ε / 4) := by
    field_simp [ne_of_gt hε]
  have hprod : 1 < (d.L : ℝ) * (ε / 4) := by
    rw [hone]
    exact mul_lt_mul_of_pos_right hLε (by positivity)
  have hdivε : 1 / (d.L : ℝ) < ε / 4 := by
    apply (div_lt_iff₀ d.L_real_pos_norm).2
    nlinarith
  have hs := d.sqrt_ratio_bounds
  have hserror := d.sqrt_ratio_error_le_one_div_L
  have hsε : |Real.sqrt d.p / Real.sqrt d.N - 1| < ε / 4 := by
    rw [abs_of_nonneg (by linarith [hs.1])]
    exact hserror.trans_lt hdivε
  have hs0 : 0 < Real.sqrt d.p / Real.sqrt d.N := zero_lt_one.trans_le hs.1
  have hq : d.Q / d.Q0 =
      (d.M / ((d.L : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt d.p)) /
        (Real.sqrt d.p / Real.sqrt d.N) := by
    rw [d.M_ratio_identity]
    field_simp [hs0.ne', d.Q0_pos_norm.ne',
      (Real.sqrt_pos.2 d.p_real_pos_norm).ne', (Real.sqrt_pos.2 d.N_real_pos_norm).ne']
  rw [hq]
  exact (div_sub_one_abs_le hs.1).trans (by linarith)

/-- The two displayed magnitude formulations are genuinely equivalent. -/
theorem uniformMagnitude_iff_uniformM {β : ℝ} :
    UniformMagnitudeStatement β ↔ UniformMStatement β :=
  ⟨uniformMagnitude_implies_uniformM, uniformM_implies_uniformMagnitude⟩

end
end Data
end SATG
