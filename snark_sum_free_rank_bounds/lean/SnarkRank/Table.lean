import SnarkRank.Original
import SnarkRank.CheckRows
import SnarkRank.CheckFour
import SnarkRank.CheckG3
import SnarkRank.CheckTG3
/-! Table 1. Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Census
open HomologicalSnark Presentation Search
set_option synthInstance.maxSize 512
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem scanP10 : factorsOK P10 ∧ simpleGirth P10 5 ∧
    Packed.first P10 frameP10 5 = (5,6,15,1,1,[(1,1)]) :=
  ⟨factorsOKP10,girthP10,Packed.firstCorrect receiptP10 (by decide)⟩

theorem rowP10 : factorsOK P10 ∧ simpleGirth P10 5 ∧
    census P10 = (5,6,15,1,1,[(1,1)]) :=
  ⟨factorsOKP10,girthP10,Legacy.originalCensus Legacy.encP10 factorsOKP10
    (Packed.certified _ _ _ _ _ _ _ _ receiptP10) (by decide)⟩

theorem scanJ3 : factorsOK J3 ∧ simpleGirth J3 3 ∧
    Packed.first J3 frameJ3 6 = (6,8,9,4,6,[(5,6)]) :=
  ⟨factorsOKJ3,girthJ3,Packed.firstCorrect receiptJ3 (by decide)⟩

theorem rowJ3 : factorsOK J3 ∧ simpleGirth J3 3 ∧
    census J3 = (6,8,9,4,6,[(5,6)]) :=
  ⟨factorsOKJ3,girthJ3,Legacy.originalCensus Legacy.encJ3 factorsOKJ3
    (Packed.certified _ _ _ _ _ _ _ _ receiptJ3) (by decide)⟩

theorem scanJ5 : factorsOK J5 ∧ simpleGirth J5 5 ∧
    Packed.first J5 frameJ5 10 = (10,32,0,10,1,[(32,1)]) :=
  ⟨factorsOKJ5,girthJ5,Packed.firstCorrect receiptJ5 (by decide)⟩

theorem rowJ5 : factorsOK J5 ∧ simpleGirth J5 5 ∧
    census J5 = (10,32,0,10,1,[(32,1)]) :=
  ⟨factorsOKJ5,girthJ5,Legacy.originalCensus Legacy.encJ5 factorsOKJ5
    (Packed.certified _ _ _ _ _ _ _ _ receiptJ5) (by decide)⟩

theorem scanB12 : factorsOK B12 ∧ simpleGirth B12 5 ∧
    Packed.first B12 frameB12 9 = (9,20,59,4,2,[(5,2)]) :=
  ⟨factorsOKB12,girthB12,Packed.firstCorrect receiptB12 (by decide)⟩

theorem rowB12 : factorsOK B12 ∧ simpleGirth B12 5 ∧
    census B12 = (9,20,59,4,2,[(5,2)]) :=
  ⟨factorsOKB12,girthB12,Legacy.originalCensus Legacy.encB12 factorsOKB12
    (Packed.certified _ _ _ _ _ _ _ _ receiptB12) (by decide)⟩

theorem scanB13 : factorsOK B13 ∧ simpleGirth B13 5 ∧
    Packed.first B13 frameB13 13 = (13,56,1671,5,8,[(9,8)]) :=
  ⟨factorsOKB13,girthB13,Packed.firstCorrect receiptB13 (by decide)⟩

theorem rowB13 : factorsOK B13 ∧ simpleGirth B13 5 ∧
    census B13 = (13,56,1671,5,8,[(9,8)]) :=
  ⟨factorsOKB13,girthB13,Legacy.originalCensus Legacy.encB13 factorsOKB13
    (Packed.certified _ _ _ _ _ _ _ _ receiptB13) (by decide)⟩

theorem scanB14 : factorsOK B14 ∧ simpleGirth B14 5 ∧
    Packed.first B14 frameB14 17 = (17,176,43279,5,24,[(9,24)]) :=
  ⟨factorsOKB14,girthB14,Packed.firstCorrect receiptB14 (by decide)⟩

theorem rowB14 : factorsOK B14 ∧ simpleGirth B14 5 ∧
    census B14 = (17,176,43279,5,24,[(9,24)]) :=
  ⟨factorsOKB14,girthB14,Legacy.originalCensus Legacy.encB14 factorsOKB14
    (Packed.certified _ _ _ _ _ _ _ _ receiptB14) (by decide)⟩

theorem scanB22 : factorsOK B22 ∧ simpleGirth B22 5 ∧
    Packed.first B22 frameB22 9 = (9,19,68,5,4,[(9,4)]) :=
  ⟨factorsOKB22,girthB22,Packed.firstCorrect receiptB22 (by decide)⟩

theorem rowB22 : factorsOK B22 ∧ simpleGirth B22 5 ∧
    census B22 = (9,19,68,5,4,[(9,4)]) :=
  ⟨factorsOKB22,girthB22,Legacy.originalCensus Legacy.encB22 factorsOKB22
    (Packed.certified _ _ _ _ _ _ _ _ receiptB22) (by decide)⟩

theorem scanB23 : factorsOK B23 ∧ simpleGirth B23 5 ∧
    Packed.first B23 frameB23 13 = (13,57,1952,6,16,[(17,16)]) :=
  ⟨factorsOKB23,girthB23,Packed.firstCorrect receiptB23 (by decide)⟩

theorem rowB23 : factorsOK B23 ∧ simpleGirth B23 5 ∧
    census B23 = (13,57,1952,6,16,[(17,16)]) :=
  ⟨factorsOKB23,girthB23,Legacy.originalCensus Legacy.encB23 factorsOKB23
    (Packed.certified _ _ _ _ _ _ _ _ receiptB23) (by decide)⟩

theorem scanB24 : factorsOK B24 ∧ simpleGirth B24 5 ∧
    Packed.first B24 frameB24 17 = (17,177,45120,6,18,[(17,18)]) :=
  ⟨factorsOKB24,girthB24,Packed.firstCorrect receiptB24 (by decide)⟩

theorem rowB24 : factorsOK B24 ∧ simpleGirth B24 5 ∧
    census B24 = (17,177,45120,6,18,[(17,18)]) :=
  ⟨factorsOKB24,girthB24,Legacy.originalCensus Legacy.encB24 factorsOKB24
    (Packed.certified _ _ _ _ _ _ _ _ receiptB24) (by decide)⟩

theorem scanLou1 : factorsOK Lou1 ∧ simpleGirth Lou1 5 ∧
    Packed.first Lou1 frameLou1 11 = (11,36,112,9,188,[(32,12),(33,45),(34,60),(35,39),(36,32)]) :=
  ⟨factorsOKLou1,girthLou1,Packed.firstCorrect receiptLou1 (by decide)⟩

theorem rowLou1 : factorsOK Lou1 ∧ simpleGirth Lou1 5 ∧
    census Lou1 = (11,36,112,9,188,[(32,12),(33,45),(34,60),(35,39),(36,32)]) :=
  ⟨factorsOKLou1,girthLou1,Legacy.originalCensus Legacy.encLou1 factorsOKLou1
    (Packed.certified _ _ _ _ _ _ _ _ receiptLou1) (by decide)⟩

theorem scanLou2 : factorsOK Lou2 ∧ simpleGirth Lou2 5 ∧
    Packed.first Lou2 frameLou2 11 = (11,36,70,9,24,[(33,4),(35,12),(36,8)]) :=
  ⟨factorsOKLou2,girthLou2,Packed.firstCorrect receiptLou2 (by decide)⟩

theorem rowLou2 : factorsOK Lou2 ∧ simpleGirth Lou2 5 ∧
    census Lou2 = (11,36,70,9,24,[(33,4),(35,12),(36,8)]) :=
  ⟨factorsOKLou2,girthLou2,Legacy.originalCensus Legacy.encLou2 factorsOKLou2
    (Packed.certified _ _ _ _ _ _ _ _ receiptLou2) (by decide)⟩

theorem scanG3 : factorsOK G3 ∧ simpleGirth G3 3 ∧
    Packed.first G3 frameG3 12 = (12,52,148,10,166,[(46,3),(49,21),(50,24),(51,30),(52,88)]) :=
  ⟨factorsOKG3,girthG3,Packed.firstCorrect receiptG3 (by decide)⟩

theorem rowG3 : factorsOK G3 ∧ simpleGirth G3 3 ∧
    census G3 = (12,52,148,10,166,[(46,3),(49,21),(50,24),(51,30),(52,88)]) :=
  ⟨factorsOKG3,girthG3,Legacy.originalCensus Legacy.encG3 factorsOKG3
    (Packed.certified _ _ _ _ _ _ _ _ receiptG3) (by decide)⟩

theorem scanTG3 : factorsOK TG3 ∧ simpleGirth TG3 3 ∧
    Packed.first TG3 frameTG3 12 = (12,50,242,10,398,[(44,3),(47,4),(48,57),(49,18),(50,316)]) :=
  ⟨factorsOKTG3,girthTG3,Packed.firstCorrect receiptTG3 (by decide)⟩

theorem rowTG3 : factorsOK TG3 ∧ simpleGirth TG3 3 ∧
    census TG3 = (12,50,242,10,398,[(44,3),(47,4),(48,57),(49,18),(50,316)]) :=
  ⟨factorsOKTG3,girthTG3,Legacy.originalCensus Legacy.encTG3 factorsOKTG3
    (Packed.certified _ _ _ _ _ _ _ _ receiptTG3) (by decide)⟩

theorem scanF1 : factorsOK F1 ∧
    Packed.first F1 frameF1 11 = (11,38,221,5,4,[(9,4)]) :=
  ⟨factorsOKF1,Packed.firstCorrect receiptF1 (by decide)⟩

theorem rowF1 : factorsOK F1 ∧
    census F1 = (11,38,221,5,4,[(9,4)]) :=
  ⟨factorsOKF1,Legacy.originalCensus Legacy.encF1 factorsOKF1
    (Packed.certified _ _ _ _ _ _ _ _ receiptF1) (by decide)⟩

theorem scanF2 : factorsOK F2 ∧
    Packed.first F2 frameF2 11 = (11,38,205,6,6,[(17,6)]) :=
  ⟨factorsOKF2,Packed.firstCorrect receiptF2 (by decide)⟩

theorem rowF2 : factorsOK F2 ∧
    census F2 = (11,38,205,6,6,[(17,6)]) :=
  ⟨factorsOKF2,Legacy.originalCensus Legacy.encF2 factorsOKF2
    (Packed.certified _ _ _ _ _ _ _ _ receiptF2) (by decide)⟩

end SnarkRank.Census
