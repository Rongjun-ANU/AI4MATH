/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.GeometricClosure

/-! Section 5 on the two named inputs. All spaces are quotients by
testing against the entire generated class. Quantify over the class of
additional cellular testers before imposing the closed-foam theorem. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn.Film.Boundary
variable {t u v : Frame} {Q : Selection}

def cTheory (p : cFrame = some t) (H : Evaluation Q) :=
  let L := laws (four_closed (c_realized p) (c_corners p) H)
  L.theory (L.c_ranks p)

def wTheory (p : wFrames = some (t,u,v)) (H : Evaluation Q) :=
  let L := laws (four_closed (w_realized p) (w_corners p) H)
  L.theory (L.w_ranks p)

def C30 (p : cFrame = some t) (H : Evaluation Q) :=
  let P := cTheory p H
  let D := P.diagram (Interface.c30 p)
  let A := P.grading (Interface.c30 p)
  D.Ordinary ⟨132,222,204,114⟩ ⟨78,142,58,54⟩ ⟨0,2,4,2⟩ ∧ A.ProfileAt cProfile ∧
    quotientDim D.d.induced D.a.induced ≠ quotientDim D.b.induced D.c.induced

def W4 (p : wFrames = some (t,u,v)) (H : Evaluation Q) :=
  let P := wTheory p H
  let D := P.diagram (Interface.w4 p).1
  let A := P.grading (Interface.w4 p).1
  P.GradedResult p ∧ Module.finrank F (A.x.piece (-1)) = 19 ∧
    (Module.finrank F D.L0.State = 178 ∨ Module.finrank F D.L0.State = 180) ∧
    quotientDim D.d.induced D.a.induced = 0 ∧ quotientDim D.b.induced D.c.induced = 0 ∧
    (∀ x ∈ A.w.piece 0, D.d.induced x = 0 → x ∈ LinearMap.range D.c.induced)

theorem c30 (p : cFrame = some t) (H : Evaluation Q) : C30 p H := by
  let P := cTheory p H
  have q := P.c30 p
  refine ⟨q,P.c_profile p,?_⟩
  rw [q.1.2.2.2.2,q.2.2.1.2.2.2.2]
  decide

theorem w4 (p : wFrames = some (t,u,v)) (H : Evaluation Q) : W4 p H := by
  have q := (wTheory p H).w_graded p
  refine ⟨q,q.1,?_⟩
  rcases q.2.2 with ⟨_,h,_⟩|⟨_,h⟩
  · exact ⟨.inl h.1.1,h.1.2.2.2.2,h.2.2.1.2.2.2.2,q.2.1⟩
  · exact ⟨.inr h.1.1,h.1.2.2.2.2,h.2.2.1.2.2.2.2,q.2.1⟩

/-- Both marked geometric diagrams exist without assumptions. Only
the passage to their ordinary numerical invariants uses the closed
evaluation on the assembled carriers for the chosen tester class. -/
theorem section_five :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧
      ∀ (Q : Selection) (H : Evaluation Q), C30 p H) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧
      ∀ (Q : Selection) (H : Evaluation Q), W4 p H) := by
  obtain ⟨⟨a,l⟩,⟨b,c,d,m⟩⟩ := actual_frames
  exact ⟨⟨a,l,c_drawings l,c_realized l,fun _ => c30 l⟩,
    ⟨b,c,d,m,w_notebook m,w_drawings m,w_realized m,fun _ => w4 m⟩⟩

end
end JFlat.Disk.MarkedInput
