/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.HalfIsotopy
import JFlat.SewnCongruence
import JFlat.IntrinsicResults

/-! Classes of half-space representatives at the four corners.
The generating moves also apply underneath any sequence of saddles.
The equalities in Descends hold on the sets of generator classes. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}


variable {t s e : Frame} {G : Geometry t.input} {l : Corners t.input} {C : Selection}

def Polygon (a : Input) :=
  (∀ V : View a.web[0]!, PL.Polygonal V.diagram) ∧
  (∀ V : View a.web[1]!, PL.Polygonal V.diagram) ∧
  (∀ V : View a.web[2]!, PL.Polygonal V.diagram) ∧
   ∀ V : View a.web[3]!, PL.Polygonal V.diagram

theorem shapes {d : Quad} (r : All t d) (p : 0 < d.a ∧ 0 < d.b ∧ 0 < d.c ∧ 0 < d.d) :
    Polygon t.input :=
  ⟨polygon_of_support (r.x.supported ⟨0,p.1⟩),polygon_of_support (r.y.supported ⟨0,p.2.1⟩),
   polygon_of_support (r.z.supported ⟨0,p.2.2.1⟩),polygon_of_support (r.w.supported ⟨0,p.2.2.2⟩)⟩

def Descends {X Y : Boundary} {a : StateDegree X} {b : StateDegree Y}
    (i : Identification a) (j : Identification b) (f : Saddle X Y) :=
  (∀ x, (i.attach j f).glue (Quot.mk i.step x) = Quot.mk j.step (f.glue x)) ∧
  (∀ y, (i.attach j f).reflect (Quot.mk j.step y) = Quot.mk i.step (f.reflect y))

def PresentsHalves {a : Input} {G : Geometry a} (C : Selection) (V : View w)
    {b : Bool} (m : (w,b) ∈ Disk.marked) (k : AtRim V)
    (P : Points.Expansion (family G C.extend V m))
    (J : Identification (StateDegree.ofLaw P.law)) :=
  (∀ X Y, J.quotient.closed (Quot.mk J.step X) (Quot.mk J.step Y) =
    ((family G C.extend V m).sheet X Y).ordinary) ∧
  ∃ h : PL.Polygonal V.diagram,
    (∀ (A : Half V) (p : C.accepts A),
      J.grading.wt (Quot.mk J.step (generator m k G (A.collar h) (Selection.admits p h))) =
        A.degree) ∧
    ∀ (A B : Half V) (p : C.accepts A) (q : C.accepts B) (s : Match A B),
      s.marked → Travel s.map →
      Quot.mk J.step (generator m k G (A.collar h) (Selection.admits p h)) =
      Quot.mk J.step (generator m k G (B.collar h) (Selection.admits q h))

theorem present {a : Input} {G : Geometry a} {l : Corners a}
    (g : Realized G) {b : Bool} (m : (w,b) ∈ Disk.marked) (k : AtRim V)
    (P : Points.Expansion (family G C.extend V m)) (H : InputAt (family G C.extend V m))
    (h : PL.Polygonal V.diagram) (J : Identification (StateDegree.ofLaw P.law))
    (inc : ∀ {X Y}, (identify m g l H P isotopy k).step X Y → J.step X Y) :
    PresentsHalves C V m k P J := by
  refine ⟨pair m g l H P,h,fun A _ => A.grade h,?_⟩
  intro A B p q s d t
  exact Quot.sound (inc ⟨_,_,s.change h,rfl,rfl,s.dotted h d,⟨s.motion h t⟩⟩)

variable (P : Theory G (start C.extend) l) (ok : Interface.allFour t = true)
  (g : Realized G) (H : KR G C.extend l)

def diagram := (classes g H P ok isotopy).close (P.reversible ok)

def Ready (J : Identifications (P.grading ok)) :=
  PresentsHalves C G.x l.x.marked (l.x.rim _) P.x J.x ∧
  PresentsHalves C G.y l.y.marked (l.y.rim _) P.y J.y ∧
  PresentsHalves C G.z l.z.marked (l.z.rim _) P.z J.z ∧
  PresentsHalves C G.w l.w.marked (l.w.rim _) P.w J.w ∧
  Descends J.x J.y (P.diagram ok).a ∧ Descends J.y J.z (P.diagram ok).b ∧
  Descends J.z J.w (P.diagram ok).c ∧ Descends J.w J.x (P.diagram ok).d

theorem ready (h : Polygon t.input) : Ready P ok (diagram P ok g H) :=
  let R := classes g H P ok isotopy
  let p : Reversible (P.grading ok) := P.reversible ok
  ⟨present (l := l) g l.x.marked _ P.x H.x (h.1 _) _ (fun r => Identifications.Sew.x r),
   present (l := l) g l.y.marked _ P.y H.y (h.2.1 _) _ (fun r => Identifications.Sew.y r),
   present (l := l) g l.z.marked _ P.z H.z (h.2.2.1 _) _ (fun r => Identifications.Sew.z r),
   present (l := l) g l.w.marked _ P.w H.w (h.2.2.2 _) _ (fun r => Identifications.Sew.w r),
   ⟨R.glue p .ih,R.reflect p .ih⟩,⟨R.glue p .unzip,R.reflect p .unzip⟩,
   ⟨R.glue p .saddle,R.reflect p .saddle⟩,⟨R.glue p .zip,R.reflect p .zip⟩⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
