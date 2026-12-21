/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Facets

namespace JFlat.Disk.Spherical.Fixed

def twiceAt (w : Web) :=
  (w.flatMap labels).mergeSort (· ≤ ·) == (edges w ++ edges w).mergeSort (· ≤ ·)

def doubleCheck := marked.all fun z => twiceAt z.1

theorem double_checked : doubleCheck = true := by native_decide

theorem edge_twice {w : Web} {b : Bool} (hw : (w,b) ∈ marked) :
    (w.flatMap labels).Perm (edges w ++ edges w) := by
  have e : twiceAt w = true := List.all_eq_true.mp double_checked _ hw
  have r := eq_of_beq e
  exact ((List.mergeSort_perm _ (· ≤ ·)).symm.trans (List.Perm.of_eq r)).trans
    (List.mergeSort_perm _ (· ≤ ·))

end JFlat.Disk.Spherical.Fixed
