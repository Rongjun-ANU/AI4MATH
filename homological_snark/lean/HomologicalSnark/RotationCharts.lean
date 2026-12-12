import HomologicalSnark.RotationEmbedding
import HomologicalSnark.VertexCharts
import HomologicalSnark.TraceGenus

/-! Three outgoing darts in cyclic order at every vertex of the rotation witnesses.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

noncomputable section
namespace HomologicalSnark
open Singular Singular.OrientedPolygons Singular.OrientedPolygons.Fan

namespace FlowerRotation
open FlowerSingular Port

private def block (p : Port) := (atVertex ((0 : Petal 0),p)).2

private def ports (b : Option (Fin 3)) : Fin 3 → Port :=
  if b = none then ![aB,aC,aD] else
  if b = some 0 then ![sD,iD,oD] else
  if b = some 1 then ![sC,oC,iC] else ![sB,iB,oB]

private theorem port_facts : ∀ b,
    (∀ i, block (ports b i) = b) ∧
    (∀ i j, ports b i = ports b j → i = j) ∧
    (∀ i, turn (ports b i) = ports b (finRotate 3 i)) := by decide +kernel

private theorem block_mem (p : Port) : ∃ i, ports (block p) i = p := by
  cases p <;> decide +kernel

private theorem at_block {n} (k : Petal n) (p : Port) :
    atVertex (k,p) = (k,block p) := by cases p <;> rfl

theorem polygon_stars (n : ℕ) (v : Vertex (n+1)) : Nonempty (Fan.Star (ends (n+1)) (polygons n) v) := by
  obtain ⟨k,b⟩ := v
  let d (i : Fin 3) := (darts n).symm (k,ports b i)
  have read (i) : darts n (d i) = (k,ports b i) := (darts n).apply_symm_apply _
  refine ⟨⟨d,?_,?_,?_,?_⟩⟩
  · intro i
    rw [start,← vertex_source,read,at_block,(port_facts b).1]
  · intro i j h
    apply (port_facts b).2.1 i j
    exact congrArg Prod.snd ((read i).symm.trans ((congrArg (darts n) h).trans (read j)))
  · intro s hs
    have eq : atVertex (darts n s) = (k,b) := (vertex_source s).trans hs
    rcases h : darts n s with ⟨l,p⟩
    rw [h,at_block] at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨i,hi⟩ := block_mem p
    exact ⟨i,(darts n).injective (by rw [read,hi,h])⟩
  · intro i
    apply (darts n).injective
    rw [polygon_successor,dart_step,rev,dart_reverse,faceStep,(edge_pairing _).1,read,read]
    exact Prod.ext rfl ((port_facts b).2.2 i)

end FlowerRotation

namespace Singular.Rotation
open Rotations

theorem cubic_stars {F} (ends : Fin 27 → Fin 2 → Fin 18)
    (S : SideLists (Fin 27) F) (size : TraceGenus.triples (start ends))
    (c : TraceGenus.Cubic (start ends) (successor S * TraceGenus.rev))
    (v : Fin 18) : Nonempty (Fan.Star ends S v) := by
  let t := successor S * TraceGenus.rev
  obtain ⟨x,hx⟩ := TraceGenus.onto_vertices size v
  have step (s) : start ends (t s) = start ends s := c.1 s
  have one (s) : t s ≠ s := c.2 s
  have two : t (t x) ≠ x := TraceGenus.no_two size c x
  have three : t (t (t x)) = x := by
    rcases TraceGenus.all_three size c ((step (t x)).trans (step x)).symm with h|h|h
    · exact (two h.symm).elim
    · exact (one (t x) h.symm).elim
    · exact h
  let d : Fin 3 → TraceGenus.Flag := ![x,t x,t (t x)]
  refine ⟨⟨d,?_,?_,?_,?_⟩⟩
  · intro i
    fin_cases i <;> simp [d,step,hx]
  · intro i j h
    have a := one x
    have b := one (t x)
    fin_cases i <;> fin_cases j <;> simp [d] at h ⊢ <;> grind
  · intro s hs
    rcases TraceGenus.all_three size c (hx.trans hs.symm) with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,t.injective (three.trans h.symm)⟩
  · intro i
    fin_cases i
    · rfl
    · rfl
    · exact three

theorem first_stars (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 7 9))
    (v : Fin 18) : Nonempty (Fan.Star firstIncidence.ends (scheme w rfl h) v) :=
  cubic_stars _ _ TraceGenus.first_frame.1 (TraceGenus.first_cubic w h) v

theorem second_stars (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 2 3))
    (v : Fin 18) : Nonempty (Fan.Star secondIncidence.ends (scheme w rfl h) v) :=
  cubic_stars _ _ TraceGenus.second_frame.1 (TraceGenus.second_cubic w h) v

end Singular.Rotation
end HomologicalSnark
