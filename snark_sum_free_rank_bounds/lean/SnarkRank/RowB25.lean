import SnarkRank.Original
import SnarkRank.CheckB25
import SnarkRank.FirstRank
/-! Table 1. Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Census
open HomologicalSnark Presentation Search
set_option synthInstance.maxSize 512
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem scanB25 : factorsOK B25 ∧ simpleGirth B25 5 ∧
    Packed.first B25 frameB25 21 = (21,581,897120,6,24,[(17,24)]) :=
  ⟨factorsOKB25,girthB25,Packed.firstCorrect receiptB25 (by decide)⟩

theorem rowB25 : factorsOK B25 ∧ simpleGirth B25 5 ∧
    census B25 = (21,581,897120,6,24,[(17,24)]) :=
  ⟨factorsOKB25,girthB25,Legacy.originalCensus Legacy.encB25 factorsOKB25
    (Packed.certified _ _ _ _ _ _ _ _ receiptB25) (by decide)⟩

end SnarkRank.Census
