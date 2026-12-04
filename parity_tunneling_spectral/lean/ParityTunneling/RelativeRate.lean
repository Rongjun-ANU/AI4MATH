import ParityTunneling.Equipartition
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The exact manuscript Big-O rate, with real exponent k/2, for the
relative difference of the quotient sector cardinalities. -/
namespace ParityTunneling.FiveFoldQuotient
open Asymptotics Filter

noncomputable def relativeDifference (k : Nat) : ℝ := if hk : 2≤k then
  |(Nat.card (SectorAt k hk (lowResidue k)) : ℝ) - Nat.card (SectorAt k hk (highResidue k))| /
    (sectorTotal k hk : ℝ) else 0

theorem equipartition_bigO : relativeDifference =O[atTop]
    (fun k : Nat => (differenceRate/unsignedRate)^((k:ℝ)/2)) := by
  let q := differenceRate/unsignedRate
  have pos : 0<q := div_pos rate_separation.1 (rate_separation.1.trans rate_separation.2)
  have small : q≤1 := (div_le_one (rate_separation.1.trans rate_separation.2)).mpr rate_separation.2.le
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨20/q^2,Filter.eventually_atTop.mpr ⟨5,fun k hk => ?_⟩⟩
  have hk' : 2≤k := by omega
  have counts := congrArg (Int.cast (R:=ℝ)) (component_size_difference k hk')
  push_cast at counts
  change (FiveFold.closedDifference k : ℝ) =
    (Nat.card (SectorAt k hk' (lowResidue k)) : ℝ) - Nat.card (SectorAt k hk' (highResidue k)) at counts
  have prior := relative_equipartition k hk
  have rel : 0≤relativeDifference k := by
    rw [relativeDifference,dif_pos hk']; positivity
  have expected : 0≤q^((k:ℝ)/2) := (Real.rpow_pos_of_pos pos _).le
  change ‖relativeDifference k‖ ≤ (20/q^2)*‖q^((k:ℝ)/2)‖
  rw [Real.norm_of_nonneg rel,Real.norm_of_nonneg expected,relativeDifference,dif_pos hk',← counts]
  let t := (k-2)/2
  have count : k≤2*(t+2) := by dsimp [t]; omega
  have exp : (k:ℝ)/2-2 ≤ (t:ℝ) := by
    have h : (k:ℝ) ≤ 2*((t:ℝ)+2) := by exact_mod_cast count
    linarith
  refine prior.trans ?_
  change 20*q^t ≤ 20/q^2*q^((k:ℝ)/2)
  rw [← Real.rpow_natCast]
  have h := Real.rpow_le_rpow_of_exponent_ge pos small exp
  rw [Real.rpow_sub pos,Real.rpow_two] at h
  calc
    20*q^(t:ℝ) ≤ 20*(q^((k:ℝ)/2)/q^2) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring
end ParityTunneling.FiveFoldQuotient
