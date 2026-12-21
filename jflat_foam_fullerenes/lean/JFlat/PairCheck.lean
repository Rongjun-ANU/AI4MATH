/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Parity
import JFlat.CellRecords

/-! Compare each half with one parity vector per boundary coloring.
This covers all pairs of paths without a quadratic scan of the paths. -/
namespace JFlat.Disk.Spherical

def fitsBoundary (c : Paint) (b : Parity.Tag) (p : Path) :=
  match sewn p c with
  | none => true
  | some (d,_) => Parity.aligns (Parity.faces d) b

def testPair (z : Web × Bool) :=
  let ps := paths z.1 z.2
  (enumerate z.1).toList.all fun c => ps.all (fitsBoundary c (Parity.boundary z.1 c))

def allPairs := marked.all testPair

theorem pairs_replay : allPairs = true := by native_decide

end JFlat.Disk.Spherical
