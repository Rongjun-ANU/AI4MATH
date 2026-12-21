/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedTheorems
import JFlat.ClosedWeight
import JFlat.MarkedTransport
import JFlat.Joint

/-! For the closed surfaces use only evenness and a symmetric
polynomial identity in the pigment variables. The half-foam rules
give the common degree, including the boundary correction. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
variable {w : Web} {V : View w} {Q : Selection} {D : Body V} {S : Sheet}

theorem Built.collared (m : Built Q D) : D.Collared := by
  induction m with
  | input T _ => exact T.openEdge
  | disk P u chart => exact fun s z lo hi => chart.collar z s lo.le hi
  | mark _ _ ih => exact ih
  | sew P _ _ _ o _ _ _ h _ => exact P.collared o _ h

theorem Built.sewing {a : Input} {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}
    (P : Sewn.Strip a j X Y) (o : Bool)
    {B : Body (Sewn.diagram (a:=a) (j:=j) X Y o)} (m : Built Q B) (h : B.Traced) :
    Joint (Sewn.diagram (a:=a) (j:=j) X Y o) (B.height + 1)
      (P.attach o B h).support (P.attach o B h).regular :=
  P.joint_at_floor o B m.collared

def Sheet.SeamChart (S : Sheet) :=
  ∃ (w : Web) (V : View w) (c : ℝ), Joint V c S.support S.regular ∧
    ∀ z ∈ S.dots, PL.up z.val ≠ c

theorem Assembled.chart (m : Assembled Q S) : S.SeamChart := by
  cases m with
  | @close w V D E a b ok left right =>
    refine ⟨w,V,D.height + 1,Stack.joint_at_lid D E left.collared right.collared,?_⟩
    intro z hz
    change z ∈ Stack.sites D E at hz
    rcases List.mem_append.mp hz with l | r
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp l
      exact (D.interior _ hv).ne
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp r
      change D.height + 1 + (E.height + 1) - PL.up v.val ≠ _
      linarith [E.interior _ hv]

theorem Built.graded (m : Built Q D) : D.Graded := by
  induction m with
  | input T _ => exact T.graded
  | disk P u _ => exact P.homogeneous _ u
  | mark _ R ih => exact R.graded ih
  | sew P _ _ r o _ _ _ h ih => exact P.graded o _ h r ih

theorem Assembled.uniform (m : Assembled Q S) : Sheet.KR.Uniform S := by
  cases m with
  | close a b ok left right => exact Stack.uniform _ _ a b ok left.graded right.graded

def ClosedKR (Q : Selection) :=
  ∀ S : Sheet, Assembled Q S → S.SeamChart → S.Admissible ∧ Sheet.KR.Symmetric S

theorem ClosedKR.evaluate (h : ClosedKR Q) : Evaluation Q := by
  intro A m
  obtain ⟨ok,eq⟩ := h A m m.chart
  exact ⟨ok,Sheet.KR.polynomiality A (Sheet.KR.homogeneous A ok m.uniform eq)⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary

namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn.Film.Boundary

variable {t u v : Frame} {Q : Selection} {E : Diagram}

theorem c30_invariant (p : cFrame = some t) (H : ClosedKR Q) (B : Grading E)
    (P : Presents ((cTheory p H.evaluate).grading (Interface.c30 p)) B) :
    CConclusion B := by
  have h := c30 p H.evaluate
  exact P.c30 h.1 h.2.1

theorem w4_invariant (p : wFrames = some (t,u,v)) (H : ClosedKR Q) (B : Grading E)
    (P : Presents ((wTheory p H.evaluate).grading (Interface.w4 p).1) B) :
    WConclusion B := by
  have h := (w4 p H.evaluate).1
  apply P.w4 h.1 h.2.1
  rcases h.2.2 with ⟨_,q⟩ | ⟨_,q⟩
  · exact .inl q
  · exact .inr q

theorem section_five_from_KR :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧
      ∀ (Q : Selection) (H : ClosedKR Q), C30 p H.evaluate) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧
      ∀ (Q : Selection) (H : ClosedKR Q), W4 p H.evaluate) := by
  obtain ⟨⟨a,h,x,y,c⟩,⟨b,d,e,k,n,r,s,w⟩⟩ := section_five
  exact ⟨⟨a,h,x,y,fun Q H => c Q H.evaluate⟩,⟨b,d,e,k,n,r,s,fun Q H => w Q H.evaluate⟩⟩

end
end JFlat.Disk.MarkedInput
