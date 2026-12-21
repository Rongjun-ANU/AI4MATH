import Tait.FiniteCoverage

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Exact edge counts on the small six-fold tubes. Adjacency identifies duplicate
single switches after global colour normalization. -/

namespace ParityTunneling.SixFold
open Tait Tait.Finite

structure CutData where
  leftSize : Nat
  rightSize : Nat
  leftVolume : Nat
  rightVolume : Nat
  crossing : Nat
  maxCrossDegree : Nat
  closedDomain : Bool
  deriving DecidableEq, Repr

private def spokes (x : Coloring) := (List.range 6).map fun i => (colors x[i]!).a
def balanced (x : Coloring) := ports.all fun c => (spokes x).count c == 2
def monochrome (x : Coloring) := ports.any fun c => (spokes x).count c == 6
def polar (x : Coloring) := (colors x[0]!).a == (colors x[3]!).a

/-- At both finite lengths the enumeration contains each normalized
proper colouring exactly once. -/
theorem base_coverage {k : Nat} (hk : k = 3 ∨ k = 4) :
    (colorings (tube 6 k)).toList.Nodup ∧ ∀ c,
      c ∈ (colorings (tube 6 k)).toList ↔ Coverage.valid (tube 6 k) c = true := by
  rcases hk with rfl|rfl
  all_goals
    constructor
    · native_decide
    · exact Coverage.sound_and_complete _ (by native_decide)

def measure (k : Nat) (domain left : Coloring → Bool) : CutData := Id.run do
  let g := tube 6 k
  let cs := colorings g
  let adj := kempeAdj g cs
  let mut a := 0
  let mut b := 0
  let mut va := 0
  let mut vb := 0
  let mut cross := 0
  let mut high := 0
  let mut closed := true
  for i in [:cs.size] do
    let c := cs[i]!
    if domain c then
      let row := adj[i]!
      closed := closed && row.all (fun j => domain cs[j]!)
      let exits := (row.filter fun j => domain cs[j]! && left cs[j]! != left c).length
      high := max high exits
      if left c then
        a := a+1
        va := va+row.length
        cross := cross+exits
      else
        b := b+1
        vb := vb+row.length
  return ⟨a,b,va,vb,cross,high,closed⟩

/-- Theorem 4.3 at k=3. The smaller volumes are 56 and 152 and both
boundaries contain 24 edges, giving 3/7 and 3/19. -/
theorem odd_base :
    let a := measure 3 (fun _ => true) monochrome
    let b := measure 3 (fun _ => true) (fun x => !balanced x)
    (a.leftSize,a.rightSize,a.leftVolume,a.rightVolume,a.crossing) = (8,144,56,720,24) ∧
    (b.leftSize,b.rightSize,b.leftVolume,b.rightVolume,b.crossing) = (32,120,152,624,24) :=
  by native_decide

/-- Remark 4.5. This is the complete balanced component at k=4. The
closed-domain check verifies that every neighbour is again balanced. -/
theorem even_polar_cut : measure 4 balanced polar = ⟨736,256,6184,1808,464,4,true⟩ := by
  native_decide

end ParityTunneling.SixFold
