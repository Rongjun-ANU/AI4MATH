import SnarkRank.Original
import SnarkRank.CheckB15
import SnarkRank.FirstRank
/-! Table 1. Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Census
open HomologicalSnark Presentation Search
set_option synthInstance.maxSize 512
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem scanB15 : factorsOK B15 ∧ simpleGirth B15 5 ∧
    Packed.first B15 frameB15 21 = (21,576,840991,5,64,[(9,64)]) :=
  ⟨factorsOKB15,girthB15,Packed.firstCorrect receiptB15 (by decide)⟩

theorem rowB15 : factorsOK B15 ∧ simpleGirth B15 5 ∧
    census B15 = (21,576,840991,5,64,[(9,64)]) :=
  ⟨factorsOKB15,girthB15,Legacy.originalCensus Legacy.encB15 factorsOKB15
    (Packed.certified _ _ _ _ _ _ _ _ receiptB15) (by decide)⟩

end SnarkRank.Census
