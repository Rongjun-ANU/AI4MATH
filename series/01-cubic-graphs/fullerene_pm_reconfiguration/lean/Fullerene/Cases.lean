-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Critical
import Fullerene.SignedTrees
namespace Fullerene.Sign
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem case52 : Case 5 2 3 14 := by
  refine ⟨by decide,by decide,by decide,by decide,barrier52,?_,?_,small52_3_0,?_⟩
  · decide +kernel
  · intro t a b
    have opts : t = 1 ∨ t = 2 := by omega
    rcases opts with rfl|rfl
    · exact small52_1
    · exact small52_2
  · intro t a s
    apply long (r := ⟨17,1⟩) (by decide) barrier52 (by decide) _ _ ready52 seed52 (by omega)
    · apply split_of; decide +kernel
    · apply dock_of; decide +kernel

theorem case62 : Case 6 2 4 18 := by
  refine ⟨by decide,by decide,by decide,by decide,barrier62,?_,?_,small62_4_0,?_⟩
  · decide +kernel
  · intro t a b
    have opts : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases opts with rfl|rfl|rfl
    · exact small62_1
    · exact small62_2
    · exact small62_3
  · intro t a s
    apply long (r := ⟨33,1⟩) (by decide) barrier62 (by decide) _ _ ready62 seed62 (by omega)
    · apply split_of; decide +kernel
    · apply dock_of; decide +kernel

theorem case64 : Case 6 4 1 12 := by
  refine ⟨by decide,by decide,by decide,by decide,barrier64,?_,?_,small64_1_0,?_⟩
  · decide +kernel
  · intro t a b
    omega
  · intro t a s
    by_cases h : t = 2
    · subst t
      cases s
      · exact small64_2_0
      · exact small64_2_1
    apply long (r := ⟨39,5⟩) (by decide) barrier64 (by decide) _ _ ready64 seed64 (by omega)
    · apply split_of; decide +kernel
    · apply dock_of; decide +kernel

theorem refined_tables :
    [(byBit 5 2 3 true).length,(byBit 6 2 4 true).length,(byBit 6 4 1 true).length] =
      [5,6,3] ∧
    [(prefixes 5 2 4).length,(prefixes 6 2 5).length,(prefixes 6 4 3).length] =
      [625,2766,3105] ∧
    [(byBit 5 2 3 false).length,(byBit 6 2 4 false).length,(byBit 6 4 1 false).length,
      (byBit 6 4 2 false).length,(byBit 6 4 2 true).length] = [70,252,30,153,72] := by
  decide +kernel

end Fullerene.Sign
