import SATG.StabilityAssembly

open Filter Topology

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

/-- Theorem 1.1's sharp magnitude in `Q/Q₀` form. -/
theorem sharp_magnitude_of_cgl {β : ℝ} (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement) : UniformMagnitudeStatement β :=
  uniformMagnitude_of_cgl hβ1 hβ H

/-- Theorem 1.1's equivalent magnitude in `M` form. -/
theorem sharp_magnitude_M_of_cgl {β : ℝ} (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement) : UniformMStatement β :=
  uniformMagnitude_iff_uniformM.mp (sharp_magnitude_of_cgl hβ1 hβ H)

/-- Theorem 1.1's common-character stability for arbitrary admissible sequences. -/
theorem common_character_stability_of_cgl {β : ℝ} (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement) : SequenceStabilityStatement β :=
  sequenceStability_of_cgl_and_uniformMagnitude hβ1 hβ H
    (sharp_magnitude_of_cgl hβ1 hβ H)

/-- The equivalent uniform epsilon–deficit stability statement. -/
theorem common_character_stability_uniform_of_cgl {β : ℝ} (hβ1 : 1 < β)
    (hβ : β < 9 / 7) (H : CGLAllCasesStatement) : UniformStabilityStatement β :=
  uniformStability_of_sequenceStability (common_character_stability_of_cgl hβ1 hβ H)

/-- Separate magnitude and stability declarations share exactly one CGL input. -/
theorem main_magnitude_and_stability_of_cgl {β : ℝ} (hβ1 : 1 < β) (hβ : β < 9 / 7)
    (H : CGLAllCasesStatement) :
    UniformMagnitudeStatement β ∧ UniformMStatement β ∧ SequenceStabilityStatement β :=
  ⟨sharp_magnitude_of_cgl hβ1 hβ H, sharp_magnitude_M_of_cgl hβ1 hβ H,
    common_character_stability_of_cgl hβ1 hβ H⟩

/-- The same combined theorem using the uniform stability formulation. -/
theorem main_magnitude_and_uniform_stability_of_cgl {β : ℝ} (hβ1 : 1 < β)
    (hβ : β < 9 / 7) (H : CGLAllCasesStatement) :
    UniformMagnitudeStatement β ∧ UniformMStatement β ∧ UniformStabilityStatement β :=
  ⟨sharp_magnitude_of_cgl hβ1 hβ H, sharp_magnitude_M_of_cgl hβ1 hβ H,
    common_character_stability_uniform_of_cgl hβ1 hβ H⟩

/- `uniformStability_iff_sequenceStability` is provided by `SATG.L3Stability`. -/

end
end Data
end SATG
