import SATG.Defs
import CslibFrontier.Foundations.NumberTheory.PolyaVinogradov

open scoped BigOperators ComplexConjugate
open Complex

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

variable (d : Data)

/-- Reindex the integer interval `L+1, …, 2L` as the shared `Fin L` family. -/
lemma sum_Icc_eq_sum_intervalResidue (θ : DirichletCharacter ℂ d.p) :
    (∑ n ∈ Finset.Icc (d.L + 1 : ℤ) (2 * d.L : ℤ), θ (n : ZMod d.p)) =
      ∑ i : Fin d.L, θ (d.intervalResidue i) := by
  classical
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  have hlen : ((2 * d.L : ℤ) + 1 - (d.L + 1 : ℤ)).toNat = d.L := by
    push_cast
    omega
  rw [hlen, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  simp [Function.Embedding.trans_apply, intervalResidue, intervalIndex]
  ring

/-- The quotient character occurring in an off-diagonal Gram entry. -/
def ratioCharacter (χ ψ : DirichletCharacter ℂ d.p) : DirichletCharacter ℂ d.p := χ * ψ⁻¹

lemma ratioCharacter_ne_one {χ ψ : DirichletCharacter ℂ d.p} (h : χ ≠ ψ) :
    ratioCharacter d χ ψ ≠ 1 := by
  unfold ratioCharacter
  exact mul_inv_eq_one.not.mpr h

lemma ratioCharacter_apply (χ ψ : DirichletCharacter ℂ d.p) (i : Fin d.L) :
    ratioCharacter d χ ψ (d.intervalResidue i) =
      χ (d.intervalResidue i) * (starRingEnd ℂ) (ψ (d.intervalResidue i)) := by
  rw [ratioCharacter, MulChar.mul_apply, ← MulChar.star_apply']
  rfl

/-- Checked Pólya–Vinogradov bound for the exact Gram off-diagonal numerator.
No external estimate remains in this declaration. -/
theorem norm_sum_ratioCharacter_le {χ ψ : DirichletCharacter ℂ d.p} (h : χ ≠ ψ) :
    ‖∑ i : Fin d.L, χ (d.intervalResidue i) * (starRingEnd ℂ) (ψ (d.intervalResidue i))‖ ≤
      2 * Real.sqrt d.p * Real.log d.p := by
  calc
    ‖∑ i : Fin d.L, χ (d.intervalResidue i) *
        (starRingEnd ℂ) (ψ (d.intervalResidue i))‖ =
        ‖∑ i : Fin d.L, ratioCharacter d χ ψ (d.intervalResidue i)‖ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [ratioCharacter_apply]
    _ = ‖∑ n ∈ Finset.Icc (d.L + 1 : ℤ) (2 * d.L : ℤ),
        ratioCharacter d χ ψ (n : ZMod d.p)‖ := by
      rw [d.sum_Icc_eq_sum_intervalResidue (ratioCharacter d χ ψ)]
    _ ≤ 2 * Real.sqrt d.p * Real.log d.p :=
      Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le
        (ratioCharacter_ne_one d h) (d.L + 1 : ℤ) (2 * d.L : ℤ)

end
end Data
end SATG
