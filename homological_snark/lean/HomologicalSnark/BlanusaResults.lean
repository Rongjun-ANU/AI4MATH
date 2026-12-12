import HomologicalSnark.BlanusaCensus
import HomologicalSnark.EdgeSubspaces

/-! Theorem 5.1(a) on subspaces of the labelled graph edge sets.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BlanusaCensus
open BinarySubspaces CensusCheck

theorem first_edge_subspaces (S : BitVec 27 → Prop) (d : Nat) (hd : d < 7) :
    EdgeAdmissible blanusaOne d S ↔ ∃ s ∈ codes CensusData.first d, ∀ z, S z ↔ carrier first s z := by
  simp only [edge_subspace_iff first_coordinates,first_subspaces d hd]

theorem second_edge_subspaces (S : BitVec 27 → Prop) (d : Nat) (hd : d < 7) :
    EdgeAdmissible blanusaTwo d S ↔ ∃ s ∈ codes CensusData.second d, ∀ z, S z ↔ carrier second s z := by
  simp only [edge_subspace_iff second_coordinates,second_subspaces d hd]

end HomologicalSnark.BlanusaCensus
