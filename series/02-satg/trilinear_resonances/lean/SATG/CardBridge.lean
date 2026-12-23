import SATG.SmallSets

open scoped BigOperators
open Filter Topology Asymptotics

namespace SATG
namespace Data

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

/-- The plain-character simultaneous large set is C's subtype set mapped by
 the coercion. -/
lemma simultaneousLarge_eq_map_simultaneousLargeSet (d : Data) (u v w : Weight d.L) :
    simultaneousLarge d u v w =
      (simultaneousLargeSet d u v w).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  classical
  ext χ
  simp [simultaneousLarge, simultaneousLargeSet, nonprincipalCharacters]
  tauto

lemma simultaneousLarge_card_eq (d : Data) (u v w : Weight d.L) :
    (simultaneousLarge d u v w).card = (simultaneousLargeSet d u v w).card := by
  rw [simultaneousLarge_eq_map_simultaneousLargeSet, Finset.card_map]

/-- C's simplified subcritical cardinality bound in the plain-character
 coordinates used by the Gram module. -/
theorem simultaneousLarge_card_subcritical_of_largeValues
    (H : UniformLargeValuesStatement) {β : ℝ} (hβ : β < 9 / 7) :
    ∃ K α : ℝ, 0 ≤ K ∧ α = 1 / 10 + 1 / 100 ∧
      ∀ d : Data, InRange d β → ∀ u v w : Weight d.L,
        ((simultaneousLarge d u v w).card : ℝ) ≤ K * (d.L : ℝ) ^ α := by
  obtain ⟨C, hC, HC⟩ := H (1 / 100 : ℝ) (by norm_num)
  refine ⟨4 * C, 1 / 10 + 1 / 100, by positivity, rfl, ?_⟩
  intro d hd u v w
  rw [simultaneousLarge_card_eq]
  apply simultaneousLargeSet_card_subcritical d u v w
    (ε := 1 / 100) (δ := 9 / 7 - β) (by norm_num)
    (by positivity) (by exact_mod_cast d.hL) hC
  · dsimp [SubcriticalRange]
    rw [show 9 / 7 - (9 / 7 - β) = β by ring]
    exact hd
  · intro V hV
    exact HC d (frozenRange_of_inRange_of_beta_le d hd (by linarith)) u V hV

end
end Data
end SATG
