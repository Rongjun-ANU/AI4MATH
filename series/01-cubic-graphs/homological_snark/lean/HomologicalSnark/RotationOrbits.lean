import HomologicalSnark.Automorphisms
import HomologicalSnark.Rotations

/-! Transport of normalized cubic rotations by the eight automorphisms of Blanusa 1.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.RotationOrbits
open Automorphisms
abbrev Bits := BitVec 17

def classes : List (List Bits) := [
  [38741,92181,92256,92574], [44177,44260,44314,86993], [44373,86549,86624,86942],
  [86536,86540,86664,86668], [44049,44132,44181,44256,44318,44442,86865,86997]]

private def neighbours (v : Vertex) := (blanusaEdges 7 9).filterMap fun (a,b) =>
  if a = v.val then some (Fin.ofNat 18 b) else if b = v.val then some (Fin.ofNat 18 a) else none

private def sameOrder (original image : List Vertex) := match original with
  | [a,b,c] => image == [a,b,c] || image == [b,c,a] || image == [c,a,b]
  | _ => false

private def transportData (f : Vertex → Vertex) := (List.finRange 18).map fun v =>
  (v,f v,!sameOrder (neighbours (f v)) ((neighbours v).map f))

/-- Compare the transported cyclic order at f(v) against its edge-list order.
Normalize by reversing all local orders exactly when vertex zero is reversed. -/
def transport (f : Vertex → Vertex) (bits : Bits) : Bits :=
  let raw := (transportData f).foldl (init := (0 : BitVec 18)) fun mask (v,target,flip) =>
    let old := if v.val = 0 then false else bits.getLsbD (v.val-1)
    if old ^^ flip then mask ||| BitVec.twoPow 18 target.val else mask
  ((if raw.getLsbD 0 then ~~~raw else raw) >>> 1).setWidth 17

private def rowMap (row : List Vertex) (v : Vertex) := row[first.order.idxOf v]?.getD 0

private theorem row_recovers (f : Vertex → Vertex) : rowMap (first.order.map f) = f := by
  funext v
  have decode : ∀ i : Vertex, first.order[first.order.idxOf i]? = some i := by decide
  simp [rowMap,List.getElem?_map,decode]

private def images (b : Bits) := first.rows.map (fun row => transport (rowMap row) b)

private theorem images_exact (b t : Bits) :
    t ∈ images b ↔ ∃ f, Aut (blanusaEdges 7 9) f ∧ transport f b = t := by
  constructor
  · intro h
    obtain ⟨row,mem,val⟩ := List.mem_map.mp h
    obtain ⟨f,hf,rfl⟩ := (first_automorphisms.2.2.2.1 row).mp mem
    exact ⟨f,hf,by simpa only [row_recovers] using val⟩
  · rintro ⟨f,hf,rfl⟩
    exact List.mem_map.mpr ⟨first.order.map f,(first_automorphisms.2.2.2.1 _).mpr ⟨f,hf,rfl⟩,
      by rw [row_recovers]⟩

private def checkClasses := classes.all fun orbit => orbit.all fun b =>
  let ys := images b
  ys.all orbit.contains && orbit.all ys.contains

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem first_rotation_orbits :
    classes.flatten.Nodup ∧ classes.map List.length = [4,4,4,4,8] ∧
    ∀ orbit ∈ classes, ∀ b ∈ orbit, ∀ t, t ∈ orbit ↔
      ∃ f, Aut (blanusaEdges 7 9) f ∧ transport f b = t := by
  have checked : checkClasses = true := by decide +kernel
  refine ⟨by decide,by decide,?_⟩
  simp only [checkClasses,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem] at checked
  intro orbit ho b hb t
  rw [← images_exact]
  exact ⟨(checked orbit ho b hb).2 t,(checked orbit ho b hb).1 t⟩

end HomologicalSnark.RotationOrbits
