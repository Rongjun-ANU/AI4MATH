import HomologicalSnark.FlowerTransfer
import HomologicalSnark.FlowerGraph

/-! The forbidden edge sets in every odd Flower graph with at least five petals.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerCells

/-- Theorem 4.1(a), the equality of the forbidden set and the nonzero even cycles. -/
theorem flower_saturation (ss : List Cell) (large : 5 ≤ ss.length) (odd : ss.length % 2 = 1) :
    Forbidden ss ↔ Cycle ss ∧ Nonzero ss ∧ totalParity ss = false := by
  rw [forbidden_iff_path ss odd]
  constructor
  · rintro ⟨w,rfl,path⟩
    rw [length_fromWord] at large odd
    exact ⟨(fromWord_cycle_even w).1,(word_nonzero_iff w).mpr
      ((FlowerTransfer.odd_twisted_trace w large odd).mp path),(fromWord_cycle_even w).2⟩
  · rintro ⟨hc,nz,even⟩
    have eq := even_coordinates hc odd even
    have len : (linkWord ss).length = ss.length := List.length_map _
    refine ⟨linkWord ss,eq,(FlowerTransfer.odd_twisted_trace _ (by omega) (by omega)).mpr ?_⟩
    apply (word_nonzero_iff _).mp
    rwa [eq]

end HomologicalSnark.FlowerCells
