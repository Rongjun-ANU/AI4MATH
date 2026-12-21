/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FoamSquare

/-! The two marked squares on collared triangulations, projected disks
and their marked and sewn composites. There is no presentation or
rank hypothesis. The closed-foam input is explicit. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn.Film.Boundary
open Points W4Index
variable {t u v : Frame}

theorem ordinary_c30 (p : cFrame = some t) (H : Cellular.Formula (c_geometry p)) :
    CConclusion (Cellular.grading (c_realized p) (c_corners p) (Interface.c30 p) H) := by
  let L := Cellular.laws (c_realized p) (c_corners p) H
  let P := L.theory (L.c_ranks p)
  exact (Cellular.compare (c_realized p) (c_corners p) (Interface.c30 p) H P).c30
    (P.c30 p) (P.c_profile p)

theorem ordinary_w4 (p : wFrames = some (t,u,v)) (H : Cellular.Formula (w_geometry p)) :
    WConclusion (Cellular.grading (w_realized p) (w_corners p) (Interface.w4 p).1 H) := by
  let L := Cellular.laws (w_realized p) (w_corners p) H
  let P := L.theory (L.w_ranks p)
  have h := P.w_graded p
  apply (Cellular.compare (w_realized p) (w_corners p) (Interface.w4 p).1 H P).w4 h.1 h.2.1
  rcases h.2.2 with ⟨_,q⟩ | ⟨_,q⟩
  · exact .inl q
  · exact .inr q

def WPoints (p : wFrames = some (t,u,v)) :=
  let G := w_geometry p
  let m := (w_corners p).x.marked
  let C := (Cellular.sources G).family G.x m
  ∀ X Y : Cellular.Foam G G.x, X.body.degree + Y.body.degree = 0 →
    ∀ z, z = x ∨ z = y →
      dotProduct (Expansion.observe C z (X.forget m)) (Expansion.observe C z (Y.forget m)) =
        bits ((Cellular.Foam.boundary G G.x (Exhaust.all_eight m)).closed X Y)

theorem ordinary_points (p : wFrames = some (t,u,v))
    (H : Cellular.Foam.FormulaAt (w_geometry p) (w_geometry p).x) : WPoints p := by
  have n : (enumerate t.input.web[0]!).size = 180 := by
    rw [← (w_corners p).x.colors]
    exact (w_count p).a0
  exact fun X Y h => Cellular.Foam.two_points _ (w_realized p) (w_corners p) H X Y n h

theorem cellular_squares :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧
      ∀ H : Cellular.Formula (c_geometry p),
        CConclusion (Cellular.grading (c_realized p) (c_corners p) (Interface.c30 p) H)) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧ ∀ H : Cellular.Formula (w_geometry p), WPoints p ∧
        WConclusion (Cellular.grading (w_realized p) (w_corners p) (Interface.w4 p).1 H)) := by
  obtain ⟨⟨a,h,x,y,_⟩,⟨b,d,e,k,n,r,s,_⟩⟩ := section_five
  exact ⟨⟨a,h,x,y,ordinary_c30 h⟩,
    ⟨b,d,e,k,n,r,s,fun H => ⟨ordinary_points k H.x,ordinary_w4 k H⟩⟩⟩

end
end JFlat.Disk.MarkedInput
