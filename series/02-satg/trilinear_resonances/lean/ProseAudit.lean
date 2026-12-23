import SATG.Main

/-!
KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026

Additional checks on the imported manuscript definitions.
They are consequences of the formal development and cannot supply its hypotheses.
-/
open scoped Matrix Matrix.Norms.L2Operator
namespace SATG
namespace Data
namespace ProseAudit

noncomputable section
set_option autoImplicit false
variable (d : Data)

/-- D06. Remove the single principal character. -/
theorem count_nonprincipal :
    Fintype.card {χ : DirichletCharacter ℂ d.p // χ ≠ 1} = d.p - 2 ∧ 1 ≤ d.p - 2 := by
  have hp := d.two_lt_p
  constructor
  · change Fintype.card {χ : DirichletCharacter ℂ d.p // ¬ χ = 1} = d.p - 2
    rw [Fintype.card_subtype_compl (fun χ : DirichletCharacter ℂ d.p => χ = 1),
      Fintype.card_subtype_eq, d.card_dirichletCharacters]
    unfold N
    omega
  · omega

/-- C04. The reverse implication stated alongside the time-zero application. -/
theorem length_iff :
    d.FrozenRange ↔ (d.p : ℝ) ^ (2/3 : ℝ) ≤ (d.L : ℝ) := by
  refine ⟨d.cgl_length_condition, fun h => ?_⟩
  have hp : (0 : ℝ) ≤ d.p := Nat.cast_nonneg _
  unfold FrozenRange
  calc
    (d.p : ℝ) = (d.p : ℝ) ^ ((2/3 : ℝ) * (3/2 : ℝ)) := by norm_num
    _ = ((d.p : ℝ) ^ (2/3 : ℝ)) ^ (3/2 : ℝ) := Real.rpow_mul hp _ _
    _ ≤ (d.L : ℝ) ^ (3/2 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)

/-- G04. Specialise the operator-norm identity to the actual transform. -/
theorem matrix_norm (F : d.LargeSet) :
    ‖d.transformMatrix F‖ ^ 2 = (d.L : ℝ) * ‖d.gram F‖ := by
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self (d.transformMatrix F)ᴴ
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hs
  rw [pow_two, ← hs, d.transformMatrix_mul_conjTranspose, norm_smul, Complex.norm_natCast]

/-- S06. If the coefficient vanishes every phase minimises the distance. -/
theorem all_phases_at_zero (a : Weight d.L) (χ : DirichletCharacter ℂ d.p)
    (h : d.x a χ = 0) (ζ : Circle) : d.phaseDistance a χ ζ = d.phaseMin a χ := by
  rw [Character.phaseDistance_eq, Character.phaseMin_eq, h, mul_zero, norm_zero]
  simp

end
end ProseAudit
end Data
end SATG

set_option pp.fullNames true
set_option pp.universes true
#print axioms SATG.Data.ProseAudit.count_nonprincipal
#check @SATG.Data.ProseAudit.count_nonprincipal
#print axioms SATG.Data.ProseAudit.length_iff
#check @SATG.Data.ProseAudit.length_iff
#print axioms SATG.Data.ProseAudit.matrix_norm
#check @SATG.Data.ProseAudit.matrix_norm
#print axioms SATG.Data.ProseAudit.all_phases_at_zero
#check @SATG.Data.ProseAudit.all_phases_at_zero
