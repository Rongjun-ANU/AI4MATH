import SnarkRank.Correctness
import SnarkRank.Girth
import SnarkRank.CheckRows
import SnarkRank.CheckB15
import SnarkRank.CheckB25
import SnarkRank.CheckG3
import SnarkRank.CheckTG3
import SnarkRank.Table
import SnarkRank.RowB15
import SnarkRank.RowB25
/-! The mathematical contents of Table 1 and agreement with both
rank-by-rank executables on every instance.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search
open HomologicalSnark Census
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem exactP10 : ExactRow P10 5 6 15 1 1 [(1,1)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptP10

theorem exactJ3 : ExactRow J3 6 8 9 4 6 [(5,6)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptJ3

theorem exactJ5 : ExactRow J5 10 32 0 10 1 [(32,1)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptJ5

theorem exactB12 : ExactRow B12 9 20 59 4 2 [(5,2)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptB12

theorem exactB13 : ExactRow B13 13 56 1671 5 8 [(9,8)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptB13

theorem exactB14 : ExactRow B14 17 176 43279 5 24 [(9,24)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptB14

theorem exactB15 : ExactRow B15 21 576 840991 5 64 [(9,64)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptB15

theorem exactB22 : ExactRow B22 9 19 68 5 4 [(9,4)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptB22

theorem exactB23 : ExactRow B23 13 57 1952 6 16 [(17,16)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptB23

theorem exactB24 : ExactRow B24 17 177 45120 6 18 [(17,18)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptB24

theorem exactB25 : ExactRow B25 21 581 897120 6 24 [(17,24)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptB25

theorem exactLou1 : ExactRow Lou1 11 36 112 9 188 [(32,12),(33,45),(34,60),(35,39),(36,32)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptLou1

theorem exactLou2 : ExactRow Lou2 11 36 70 9 24 [(33,4),(35,12),(36,8)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptLou2

theorem exactG3 : ExactRow G3 12 52 148 10 166 [(46,3),(49,21),(50,24),(51,30),(52,88)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptG3

theorem exactTG3 : ExactRow TG3 12 50 242 10 398 [(44,3),(47,4),(48,57),(49,18),(50,316)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptTG3

theorem exactF1 : ExactRow F1 11 38 221 5 4 [(9,4)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptF1

theorem exactF2 : ExactRow F2 11 38 205 6 6 [(17,6)] :=
  Packed.certified _ _ _ _ _ _ _ _ receiptF2

def Correct (G : Presentation m) (row : Row) :=
  ExactRow G row.1 row.2.1 row.2.2.1 row.2.2.2.1 row.2.2.2.2.1 row.2.2.2.2.2

theorem allScans :
    Correct P10 (Packed.first P10 frameP10 5) ∧
    Correct J3 (Packed.first J3 frameJ3 6) ∧
    Correct J5 (Packed.first J5 frameJ5 10) ∧
    Correct B12 (Packed.first B12 frameB12 9) ∧
    Correct B13 (Packed.first B13 frameB13 13) ∧
    Correct B14 (Packed.first B14 frameB14 17) ∧
    Correct B15 (Packed.first B15 frameB15 21) ∧
    Correct B22 (Packed.first B22 frameB22 9) ∧
    Correct B23 (Packed.first B23 frameB23 13) ∧
    Correct B24 (Packed.first B24 frameB24 17) ∧
    Correct B25 (Packed.first B25 frameB25 21) ∧
    Correct Lou1 (Packed.first Lou1 frameLou1 11) ∧
    Correct Lou2 (Packed.first Lou2 frameLou2 11) ∧
    Correct G3 (Packed.first G3 frameG3 12) ∧
    Correct TG3 (Packed.first TG3 frameTG3 12) ∧
    Correct F1 (Packed.first F1 frameF1 11) ∧
    Correct F2 (Packed.first F2 frameF2 11) := by
  exact ⟨by rw [scanP10.2.2]; exact exactP10,
    by rw [scanJ3.2.2]; exact exactJ3,
    by rw [scanJ5.2.2]; exact exactJ5,
    by rw [scanB12.2.2]; exact exactB12,
    by rw [scanB13.2.2]; exact exactB13,
    by rw [scanB14.2.2]; exact exactB14,
    by rw [scanB15.2.2]; exact exactB15,
    by rw [scanB22.2.2]; exact exactB22,
    by rw [scanB23.2.2]; exact exactB23,
    by rw [scanB24.2.2]; exact exactB24,
    by rw [scanB25.2.2]; exact exactB25,
    by rw [scanLou1.2.2]; exact exactLou1,
    by rw [scanLou2.2.2]; exact exactLou2,
    by rw [scanG3.2.2]; exact exactG3,
    by rw [scanTG3.2.2]; exact exactTG3,
    by rw [scanF1.2]; exact exactF1,
    by rw [scanF2.2]; exact exactF2⟩

theorem allOutputs :
    Correct P10 (census P10) ∧
    Correct J3 (census J3) ∧
    Correct J5 (census J5) ∧
    Correct B12 (census B12) ∧
    Correct B13 (census B13) ∧
    Correct B14 (census B14) ∧
    Correct B15 (census B15) ∧
    Correct B22 (census B22) ∧
    Correct B23 (census B23) ∧
    Correct B24 (census B24) ∧
    Correct B25 (census B25) ∧
    Correct Lou1 (census Lou1) ∧
    Correct Lou2 (census Lou2) ∧
    Correct G3 (census G3) ∧
    Correct TG3 (census TG3) ∧
    Correct F1 (census F1) ∧
    Correct F2 (census F2) := by
  exact ⟨by rw [rowP10.2.2]; exact exactP10,
    by rw [rowJ3.2.2]; exact exactJ3,
    by rw [rowJ5.2.2]; exact exactJ5,
    by rw [rowB12.2.2]; exact exactB12,
    by rw [rowB13.2.2]; exact exactB13,
    by rw [rowB14.2.2]; exact exactB14,
    by rw [rowB15.2.2]; exact exactB15,
    by rw [rowB22.2.2]; exact exactB22,
    by rw [rowB23.2.2]; exact exactB23,
    by rw [rowB24.2.2]; exact exactB24,
    by rw [rowB25.2.2]; exact exactB25,
    by rw [rowLou1.2.2]; exact exactLou1,
    by rw [rowLou2.2.2]; exact exactLou2,
    by rw [rowG3.2.2]; exact exactG3,
    by rw [rowTG3.2.2]; exact exactTG3,
    by rw [rowF1.2]; exact exactF1,
    by rw [rowF2.2]; exact exactF2⟩

theorem allOrders :
    P10.stars.length = 10 ∧
    J3.stars.length = 12 ∧
    J5.stars.length = 20 ∧
    B12.stars.length = 18 ∧
    B13.stars.length = 26 ∧
    B14.stars.length = 34 ∧
    B15.stars.length = 42 ∧
    B22.stars.length = 18 ∧
    B23.stars.length = 26 ∧
    B24.stars.length = 34 ∧
    B25.stars.length = 42 ∧
    Lou1.stars.length = 22 ∧
    Lou2.stars.length = 22 ∧
    G3.stars.length = 24 ∧
    TG3.stars.length = 24 ∧
    F1.stars.length = 18 ∧
    F2.stars.length = 18 := by decide

theorem allGirths :
    HasGirth P10 5 ∧
    HasGirth J3 3 ∧
    HasGirth J5 5 ∧
    HasGirth B12 5 ∧
    HasGirth B13 5 ∧
    HasGirth B14 5 ∧
    HasGirth B15 5 ∧
    HasGirth B22 5 ∧
    HasGirth B23 5 ∧
    HasGirth B24 5 ∧
    HasGirth B25 5 ∧
    HasGirth Lou1 5 ∧
    HasGirth Lou2 5 ∧
    HasGirth G3 3 ∧
    HasGirth TG3 3 :=
  ⟨girthCorrect _ _ rowP10.2.1,
   girthCorrect _ _ rowJ3.2.1,
   girthCorrect _ _ rowJ5.2.1,
   girthCorrect _ _ rowB12.2.1,
   girthCorrect _ _ rowB13.2.1,
   girthCorrect _ _ rowB14.2.1,
   girthCorrect _ _ rowB15.2.1,
   girthCorrect _ _ rowB22.2.1,
   girthCorrect _ _ rowB23.2.1,
   girthCorrect _ _ rowB24.2.1,
   girthCorrect _ _ rowB25.2.1,
   girthCorrect _ _ rowLou1.2.1,
   girthCorrect _ _ rowLou2.2.1,
   girthCorrect _ _ rowG3.2.1,
   girthCorrect _ _ rowTG3.2.1⟩

end SnarkRank.Search
