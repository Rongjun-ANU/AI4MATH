import HomologicalSnark.Blanusa
import HomologicalSnark.BinarySubspaces

/-! Explicit orientable rotation witnesses for Theorem 5.1(c).
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Rotations
open BinarySubspaces

/-- Darts 2e and 2e+1 point away from the first and second endpoint of e, respectively.
The order is the edge-list order used by the two labelled presentations. -/
def atVertex (edges : List (Nat × Nat)) (v : Nat) : List Nat :=
  (List.range edges.length).flatMap fun e =>
    let ends := edges[e]!
    (if ends.1 = v then [2*e] else []) ++ (if ends.2 = v then [2*e+1] else [])

def nextDart (edges : List (Nat × Nat)) (bits : BitVec 17) (d : Nat) : Option Nat := do
  let ends ← edges[d/2]?
  let v := if d%2 = 0 then ends.2 else ends.1
  let rev := if v = 0 then false else bits.getLsbD (v-1)
  let [a,b,c] := atVertex edges v | none
  let t := d ^^^ 1
  if t = a then return if rev then c else b
  if t = b then return if rev then a else c
  if t = c then return if rev then b else a
  none

def closedFace (edges : List (Nat × Nat)) (bits : BitVec 17) : List Nat → Bool
  | [] => false
  | d :: ds => ((d :: ds).zip (ds ++ [d])).all fun (a,b) => nextDart edges bits a == some b

structure Rotation where
  bits : BitVec 17
  faces : List (List Nat)

def Rotation.boundaries (w : Rotation) : List (BitVec 27) :=
  w.faces.map (fun f => f.foldl (fun mask d => mask ^^^ BitVec.twoPow 27 (d/2)) 0)

/-- The closed dart cycles partition precisely the 54 darts. This checks their completeness
and their successors, including the return from each final dart to its first. -/
def Rotation.Traces (w : Rotation) (edges : List (Nat × Nat)) : Prop :=
  w.faces.flatten.Nodup ∧ (∀ d ∈ w.faces.flatten, d < 2*edges.length) ∧
    (∀ d ∈ List.range (2*edges.length), d ∈ w.faces.flatten) ∧
    ∀ f ∈ w.faces, closedFace edges w.bits f = true

/-- No graph-forbidden vector lies in the full mod-two span of the face boundaries. -/
def Rotation.Avoids (w : Rotation) (G : Presentation 27) : Prop :=
  ∀ z ∈ sums w.boundaries, ¬ G.Forbidden z

def first : Rotation := ⟨38741,[
  [0,2,22,13,19],[1,48,39,37,53,25,5,3,20,9,17,46,29,27,51,21],[4,6,16,15,23],
  [7,24,10,12,14,8,50,40,31,49,18,11,52,35,45,47],[26,42,38,30,32,34,36,43,28,44,33,41]]⟩

def second : Rotation := ⟨16,[
  [0,20,7,17,46,29,42,37,53,2,4,16,15,23,52,35,45,47,5,24,9,21,50,26,28,44,33,41,51,1,18,
    11,25,3,22,13,19,48,30,32,34,36,38,49],[6,8,10,12,14],[27,40,31,39,43]]⟩

private def checkAvoids (w : Rotation) (factors : List (BitVec 27)) :=
  let span := sums w.boundaries
  factors.all fun a => factors.all fun b => factors.all fun c => !span.contains (a ^^^ b ^^^ c)

private theorem avoids {w : Rotation} {G : Presentation 27} {fs : List (BitVec 27)}
    (ok : checkAvoids w fs = true) (exactFs : ∀ z, z ∈ fs ↔ G.Factor z) : w.Avoids G := by
  simp only [checkAvoids,List.all_eq_true,Bool.not_eq_true'] at ok
  rintro _ hz ⟨a,b,c,ha,hb,hc,rfl⟩
  have no := ok a ((exactFs _).mpr ha) b ((exactFs _).mpr hb) c ((exactFs _).mpr hc)
  have yes := List.contains_iff_mem.mpr hz
  exact Bool.noConfusion (no.symm.trans yes)

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem first_rotation : first.Traces (blanusaEdges 7 9) ∧ first.faces.length = 5 ∧ first.Avoids blanusaOne := by
  refine ⟨?_,rfl,avoids (fs := certificateOne.factors) ?_ blanusaOne_factors⟩
  · unfold Rotation.Traces; decide +kernel
  · decide +kernel

theorem second_rotation : second.Traces (blanusaEdges 2 3) ∧ second.faces.length = 3 ∧ second.Avoids blanusaTwo := by
  refine ⟨?_,rfl,avoids (fs := certificateTwo.factors) ?_ blanusaTwo_factors⟩
  · unfold Rotation.Traces; decide +kernel
  · decide +kernel

end HomologicalSnark.Rotations
