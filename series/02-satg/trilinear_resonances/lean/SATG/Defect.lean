import SATG.Statements

open scoped BigOperators

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false

variable (d : Data)

lemma phaseMin_le_phaseDistance (a : Weight d.L) (χ : DirichletCharacter ℂ d.p)
    (ζ : Circle) : d.phaseMin a χ ≤ d.phaseDistance a χ ζ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨ζ, rfl⟩
    exact d.phaseDistance_nonneg a χ ζ
  · exact ⟨ζ, rfl⟩

lemma defect_le_phaseMax (u v w : Weight d.L) {χ : DirichletCharacter ℂ d.p}
    (hχ : χ ≠ 1) : d.defect u v w ≤
      max (d.phaseMin u χ) (max (d.phaseMin v χ) (d.phaseMin w χ)) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact (d.phaseMin_nonneg u ψ.1).trans (le_max_left _ _)
  · exact ⟨⟨χ, hχ⟩, rfl⟩

lemma defect_le_distanceMax (u v w : Weight d.L) {χ : DirichletCharacter ℂ d.p}
    (hχ : χ ≠ 1) (ζu ζv ζw : Circle) : d.defect u v w ≤
      max (d.phaseDistance u χ ζu)
        (max (d.phaseDistance v χ ζv) (d.phaseDistance w χ ζw)) := by
  calc
    d.defect u v w ≤ max (d.phaseMin u χ) (max (d.phaseMin v χ) (d.phaseMin w χ)) :=
      d.defect_le_phaseMax u v w hχ
    _ ≤ _ := max_le_max (d.phaseMin_le_phaseDistance u χ ζu)
      (max_le_max (d.phaseMin_le_phaseDistance v χ ζv)
        (d.phaseMin_le_phaseDistance w χ ζw))

/-- The finite common nonprincipal-character minimum is attained. -/
theorem defect_attained (u v w : Weight d.L) :
    ∃ χ : DirichletCharacter ℂ d.p, χ ≠ 1 ∧ d.defect u v w =
      max (d.phaseMin u χ) (max (d.phaseMin v χ) (d.phaseMin w χ)) := by
  obtain ⟨χ, hχ⟩ := d.exists_nonprincipal_character
  letI : Nonempty {χ : DirichletCharacter ℂ d.p // χ ≠ 1} := ⟨⟨χ, hχ⟩⟩
  let f : {χ : DirichletCharacter ℂ d.p // χ ≠ 1} → ℝ := fun χ =>
    max (d.phaseMin u χ.1) (max (d.phaseMin v χ.1) (d.phaseMin w χ.1))
  obtain ⟨χ₀, hmin⟩ := Finite.exists_min f
  refine ⟨χ₀.1, χ₀.2, ?_⟩
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨ψ, rfl⟩
      exact (d.phaseMin_nonneg u ψ.1).trans (le_max_left _ _)
    · exact ⟨χ₀, rfl⟩
  · apply le_csInf
    · exact Set.range_nonempty f
    · rintro _ ⟨ψ, rfl⟩
      exact hmin ψ

end
end Data
end SATG
