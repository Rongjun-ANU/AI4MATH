-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Local

namespace FiveCDC.Census
-- Transcribed component lists in Table 1 order. These are data, not premises
-- of any graph theorem. Check the arithmetic separately from enumeration.
def data : List (List ℕ) :=
  [[2,2,2,1,1],
   [5,4,3,2,1,1,1],
   [8,8,8,1,1,1,1,1,1,1,1],
   [35,1,0,35],
   [50,2,0,25,25],
   [150,4,0,50,50,25,25],
   [450,8,0,100,100,50,50,50,50,25,25],
   [9476,6,0,4688,4688,25,25,25,25],
   [9314,4,0,5346,3964,2,2],
   [44184,6,4,22090,22090,1,1,1,1],
   [35478,10,0,17651,17625,34,29,29,29,29,25,25,2],
   [36308,10,0,18004,18004,50,50,50,50,25,25,25,25],
   [33432,52,0,15950,15950,50,50,50,50,50,50,50,50,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,25,25,25,25,25,25,25,25,2,2],
   [35500,4,0,19657,15839,2,2],
   [36778,3,0,20300,16476,2]]
def auditRow : List ℕ → Bool
  | n::k::f::sizes => sizes.sum == n && sizes.length == k && sizes.count 1 == f &&
      sizes.all (· > 0)
  | _ => false
theorem totals : data.length = 15 ∧ data.all auditRow = true := by decide +kernel
theorem order_twenty :
    ((data.drop 9).map (fun l => (l.drop 3).length)) = [6,10,10,52,4,3] :=
  by decide +kernel
end FiveCDC.Census
