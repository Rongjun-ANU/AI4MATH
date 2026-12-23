import SATG.L2Gram
import SATG.PolyaVinogradov

open scoped BigOperators Matrix.Norms.L2Operator

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

/-- The general PV interface used by the Gram module is discharged by the
vendored, kernel-checked CSLib Frontier proof. -/
theorem polyaVinogradovIntervalBound_checked : PolyaVinogradovIntervalBound :=
  fun hχ M N => Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le hχ M N

/-- Manuscript (3.6), with no external PV hypothesis. -/
theorem gram_operator_norm_le_checked (d : Data) (F : LargeSet d) :
    ‖gram d F‖ ≤ 1 + (F.card : ℝ) *
      (2 * Real.sqrt d.p * Real.log d.p / d.L) :=
  gram_operator_norm_le d polyaVinogradovIntervalBound_checked F

/-- Unnormalised transform-energy bound, with no external PV hypothesis. -/
theorem largeSet_transform_energy_le_checked (d : Data) (F : LargeSet d) (a : Weight d.L) :
    (∑ χ : {χ // χ ∈ F}, ‖D d a χ.1‖ ^ 2) ≤
      d.L * (1 + (F.card : ℝ) * (2 * Real.sqrt d.p * Real.log d.p / d.L)) *
        ∑ i, ‖(a i : ℂ)‖ ^ 2 :=
  largeSet_transform_energy_le d polyaVinogradovIntervalBound_checked F a

/-- Manuscript (3.7), including empty and singleton sets, with no external PV hypothesis. -/
theorem largeSet_energy_le_checked (d : Data) (F : LargeSet d) (a : Weight d.L) :
    (∑ χ : {χ // χ ∈ F}, ‖x d a χ.1‖ ^ 2) ≤
      1 + (F.card : ℝ) * (2 * Real.sqrt d.p * Real.log d.p / d.L) :=
  largeSet_energy_le d polyaVinogradovIntervalBound_checked F a

end
end Data
end SATG
