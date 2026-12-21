/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripWeights

/-! The two definitions of the singular set agree on the gluing
plane because both regular loci meet it in exactly the open edges. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Set Topology
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular Cellular.Intrinsic Film.Boundary
open PL (Space Plane atLevel xy)
open scoped Classical

namespace Stage

variable {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  {b c : Bool} {m : (a.web[j]!,b) ∈ Disk.marked} {n : (a.web[(j+1)%4]!,c) ∈ Disk.marked}
variable (P : Strip a j V W) (S : Site V m) (T : Site W n)

theorem singular (D : Body V) (t : D.Traced) :
    (P.attach false D t).support \ (P.attach false D t).regular =
      (D.support \ D.regular) ∪ dock D false '' (P.support \ P.regular) := by
  change (D.support ∪ dock D false '' P.support) \ (D.regular ∪ dock D false '' P.regular) = _
  ext x
  constructor
  · rintro ⟨u,h⟩
    rcases u with q | ⟨y,k,rfl⟩
    · exact Or.inl ⟨q,fun z => h (.inl z)⟩
    exact Or.inr ⟨y,⟨k,fun z => h (.inr (mem_image_of_mem _ z))⟩,rfl⟩
  rintro (⟨q,h⟩ | ⟨y,⟨k,h⟩,rfl⟩)
  · refine ⟨.inl q,?_⟩
    rintro (z | ⟨y,k,e⟩)
    · exact h z
    obtain ⟨u,rfl,rfl⟩ := P.seam false D q (P.subset k) e
    exact h ((t.top u).mpr ((P.openEdge _ _ _ le_rfl zero_le_one).mp k))
  · refine ⟨.inr (mem_image_of_mem _ k),?_⟩
    rintro (z|z)
    · obtain ⟨u,v,rfl⟩ := P.seam false D (D.subset z) k rfl
      exact h ((P.openEdge _ _ _ le_rfl zero_le_one).mpr ((t.top u).mp (v ▸ z)))
    exact h ((dock D false).injective.mem_set_image.mp z)

def extended (A : Rep V) := ((scene A).stack (Scene.cylinder S.web.forget.val)).stack (slabFilm P)

def result (A : Rep V) : Body W :=
  let D := (toHalf m S.draw A).collar S.shape
  P.attach false D.body (D.trace S.rim)

theorem align (A : Rep V) (r : Scene.Foam (extended P S A)) :
    Nonempty (Alignment (Raw.onScene r) (result P S A)) := by
  let D := (toHalf m S.draw A).collar S.shape
  refine ⟨⟨spread,?_,?_,?_,?_⟩⟩
  · have e (u : PL.Plane) : atLevel u 1 ∈ A.support ↔ u ∈ S.web.support := by
      rw [S.drawing,prescription_view]
      exact (toHalf_top A u).1
    exact sections D.body rfl (scene A).inside e (fun x hx => (P.bounds x hx).1)
  · rw [result,singular]
    have d : D.body.support \ D.body.regular = D.singular := sdiff_sdiff_cancel_left D.inside
    change _ = (D.body.support \ D.body.regular) ∪ _
    rw [d]
    exact sections D.body rfl (scene A).graph (L:=S.web.vertices) (fun u => (toHalf_top A u).2)
      (fun x (hx : x ∈ P.support \ P.regular) => (P.bounds x hx.1).1)
  · intro u
    change atLevel u (max (4*1) (6*1-1)) = atLevel u (1+3+1)
    norm_num
  · rw [Raw.onScene_dots]
    change (((A.marks.map Subtype.val).map (half 0) ++ [].map (half 1)).map (half 0) ++
      [].map (half 1)).map spread = ((((A.marks.map (halfMark A)).map
        (toHalf m S.draw A).appendDot).map (P.site false D.body)).map Subtype.val)
    simp only [List.map_nil,List.append_nil,List.map_map,Function.comp_def]
    erw [List.map_map,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x _
    exact first ((scene A).inside (A.parts.symm.subset x.property).1)

end Stage

end
end JFlat.Disk.MarkedInput.CutTests
