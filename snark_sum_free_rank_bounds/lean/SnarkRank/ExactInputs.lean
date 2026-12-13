import SnarkRank.Complete
import SnarkRank.InputFrames
/-! The original 17 Search.check propositions with the submitted frames.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Legacy
open Census
theorem receiptP10 : check P10 frameP10 5 6 15 1 1 [(1,1)] = true :=
  originalCheck exactP10 factorsOKP10 inputP10

theorem receiptJ3 : check J3 frameJ3 6 8 9 4 6 [(5,6)] = true :=
  originalCheck exactJ3 factorsOKJ3 inputJ3

theorem receiptJ5 : check J5 frameJ5 10 32 0 10 1 [(32,1)] = true :=
  originalCheck exactJ5 factorsOKJ5 inputJ5

theorem receiptB12 : check B12 frameB12 9 20 59 4 2 [(5,2)] = true :=
  originalCheck exactB12 factorsOKB12 inputB12

theorem receiptB13 : check B13 frameB13 13 56 1671 5 8 [(9,8)] = true :=
  originalCheck exactB13 factorsOKB13 inputB13

theorem receiptB14 : check B14 frameB14 17 176 43279 5 24 [(9,24)] = true :=
  originalCheck exactB14 factorsOKB14 inputB14

theorem receiptB22 : check B22 frameB22 9 19 68 5 4 [(9,4)] = true :=
  originalCheck exactB22 factorsOKB22 inputB22

theorem receiptB23 : check B23 frameB23 13 57 1952 6 16 [(17,16)] = true :=
  originalCheck exactB23 factorsOKB23 inputB23

theorem receiptB24 : check B24 frameB24 17 177 45120 6 18 [(17,18)] = true :=
  originalCheck exactB24 factorsOKB24 inputB24

theorem receiptLou1 : check Lou1 frameLou1 11 36 112 9 188 [(32,12),(33,45),(34,60),(35,39),(36,32)] = true :=
  originalCheck exactLou1 factorsOKLou1 inputLou1

theorem receiptLou2 : check Lou2 frameLou2 11 36 70 9 24 [(33,4),(35,12),(36,8)] = true :=
  originalCheck exactLou2 factorsOKLou2 inputLou2

theorem receiptF1 : check F1 frameF1 11 38 221 5 4 [(9,4)] = true :=
  originalCheck exactF1 factorsOKF1 inputF1

theorem receiptF2 : check F2 frameF2 11 38 205 6 6 [(17,6)] = true :=
  originalCheck exactF2 factorsOKF2 inputF2

theorem receiptB15 : check B15 frameB15 21 576 840991 5 64 [(9,64)] = true :=
  originalCheck exactB15 factorsOKB15 inputB15

theorem receiptB25 : check B25 frameB25 21 581 897120 6 24 [(17,24)] = true :=
  originalCheck exactB25 factorsOKB25 inputB25

theorem receiptG3 : check G3 frameG3 12 52 148 10 166 [(46,3),(49,21),(50,24),(51,30),(52,88)] = true :=
  originalCheck exactG3 factorsOKG3 inputG3

theorem receiptTG3 : check TG3 frameTG3 12 50 242 10 398 [(44,3),(47,4),(48,57),(49,18),(50,316)] = true :=
  originalCheck exactTG3 factorsOKTG3 inputTG3

end SnarkRank.Search.Legacy
