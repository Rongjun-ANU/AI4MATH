/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.HalfDiagram

/-! Numerical and graded consequences for each choice of half-space
inputs for which the closed-foam evaluation formula holds. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}


open W4Index Sewn.Film.Boundary
variable {t s e : Frame} {C : Selection}

def First (p : cFrame = some t) (H : KR (c_geometry p) C.extend (c_corners p)) :=
  let L := laws (c_realized p) (c_corners p) H
  let P := L.theory (L.c_ranks p)
  let Q := diagram P (Interface.c30 p) (c_realized p) H
  Ready P (Interface.c30 p) Q ∧ CConclusion Q.grading ∧ OppositeObstruction Q.diagram

def Second (p : wFrames = some (t,s,e)) (H : KR (w_geometry p) C.extend (w_corners p)) :=
  let L := laws (w_realized p) (w_corners p) H
  let P := L.theory (L.w_ranks p)
  let M := P.raw (P.x_rank p) (w_rows p).1
  let Q := diagram P (Interface.w4 p).1 (w_realized p) H
  Ready P (Interface.w4 p).1 Q ∧ WConclusion Q.grading ∧
    ((M.det = 1 ∧ Q.diagram.Ordinary wSmall wRanks wHom ∧ Q.grading.ProfileAt wProfile) ∨
     ((∃ V, Integral.Replaced M V first) ∧ Q.diagram.Ordinary wDims wGeneric acyclic))

theorem first_result (p : cFrame = some t) (H : KR (c_geometry p) C.extend (c_corners p)) :
    First p H := by
  let L := laws (c_realized p) (c_corners p) H
  let P := L.theory (L.c_ranks p)
  let Q := diagram P (Interface.c30 p) (c_realized p) H
  have b := Q.presents.c30 (P.c30 p) (P.c_profile p)
  exact ⟨ready _ _ _ _ (shapes (c_rows p) (by decide)),b,obstruction b⟩

theorem second_result (p : wFrames = some (t,s,e)) (H : KR (w_geometry p) C.extend (w_corners p)) :
    Second p H := by
  let L := laws (w_realized p) (w_corners p) H
  let P := L.theory (L.w_ranks p)
  let q := (diagram P (Interface.w4 p).1 (w_realized p) H).presents
  have k : Polygon t.input := by
    rw [(w_input p).2.2]
    exact shapes (w_rows p).2.2 (by decide)
  refine ⟨ready _ _ _ _ k,?_⟩
  obtain ⟨d,h,⟨u,y,z⟩|⟨u,y⟩⟩ := P.w_graded p
  · exact ⟨q.w4 d h (.inl ⟨y,z⟩),.inl ⟨u,q.ordinary y,q.profile z⟩⟩
  · exact ⟨q.w4 d h (.inr y),.inr ⟨u,q.ordinary y⟩⟩

theorem marked_halves :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧ Polygon t.input ∧
      ∀ (C : Selection) (H : KR (c_geometry p) C.extend (c_corners p)), First p H) ∧
    (∃ (t s e : Frame) (p : wFrames = some (t,s,e)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧ Polygon t.input ∧
      ∀ (C : Selection) (H : KR (w_geometry p) C.extend (w_corners p)), Second p H) := by
  obtain ⟨⟨_,p⟩,⟨_,_,_,q⟩⟩ := actual_frames
  exact ⟨⟨_,p,c_drawings p,c_realized p,shapes (c_rows p) (by decide),fun _ => first_result p⟩,
    ⟨_,_,_,q,w_notebook q,w_drawings q,w_realized q,by
      rw [(w_input q).2.2]
      exact shapes (w_rows q).2.2 (by decide),fun _ => second_result q⟩⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
