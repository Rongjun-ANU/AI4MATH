/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutPairings
import JFlat.CutBasis

/-! The four spaces are radical quotients on generic-cut classes.
Their maps are characterized by closed test values with the registered
strips. Grading is read from the Euler degree of the incoming cut. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction
variable {t : Frame} {G : Geometry t.input} {l : Corners t.input}

theorem projection {A : Boundary} {U : Type} {i : U → A.Foam} (h : Full i)
    (g : StateDegree A) (d : ℤ) (v : A.State) :
    (grading i g).project d ((equiv h).symm v) = (equiv h).symm (g.project d v) := by
  have inspect (x : A.State) (a : U) :
      (A.restrictTo i).inspect ((equiv h).symm x) a = A.inspect x (i a) := by
    rw [← JFlat.Boundary.Restriction.pair h]
    exact congrArg (fun y => A.inspect y (i a)) ((equiv h).apply_symm_apply _)
  apply (A.restrictTo i).inspect_injective
  funext a
  rw [StateDegree.read,inspect,inspect,StateDegree.read]
  rfl

def Shifts {A B : Boundary} (g : StateDegree A) (k : StateDegree B)
    (f : A.State →ₗ[F] B.State) (s : ℤ) :=
  ∀ d v, k.project d (f v) = f (g.project (d-s) v)

theorem shifts {A B : Boundary} {U Z : Type} {i : U → A.Foam} {j : Z → B.Foam}
    (h : Full i) (k : Full j) {g : StateDegree A} {e : StateDegree B}
    {f : Saddle A B} {s : ℤ} (p : g.Shifts e f s) :
    Shifts (grading i g) (grading j e) (JFlat.Boundary.Restriction.middle h k f) s := by
  intro d v
  obtain ⟨x,rfl⟩ := (equiv h).symm.surjective v
  rw [JFlat.Boundary.Restriction.inverse,projection,g.commute d e f s p,
    projection,JFlat.Boundary.Restriction.inverse]

structure Sites (G : Geometry t.input) (l : Corners t.input) where
  x : Site G.x l.x.marked
  y : Site G.y l.y.marked
  z : Site G.z l.z.marked
  w : Site G.w l.w.marked

namespace Sites
variable (S : Sites G l) (P : Theory G (start chosen.extend) l)
  (ok : Interface.allFour t = true)

def Compatible (o : Splice.Directed.Order) :=
  S.x.Compatible o ∧ S.y.Compatible o ∧ S.z.Compatible o ∧ S.w.Compatible o

def RealizedWords (G : Geometry t.input) :=
  Site.Realizes (V:=G.x) (b:=true) ∧ Site.Realizes (V:=G.y) (b:=false) ∧
  Site.Realizes (V:=G.z) (b:=false) ∧ Site.Realizes (V:=G.w) (b:=false)

theorem realize {o : Splice.Directed.Order}
    (ds : Splice.Atlas.Triangulation) (s : Splice.Atlas.Separation o)
    (c : Splice.Atlas.Cyclic o) (nb : Splice.Atlas.Collars o) (a : S.Compatible o) :
    RealizedWords G :=
  ⟨S.x.realize ds s c nb a.1,S.y.realize ds s c nb a.2.1,
    S.z.realize ds s c nb a.2.2.1,S.w.realize ds s c nb a.2.2.2⟩

structure Spans : Prop where
  x : Full (A:=P.x.law.boundary) (S.x.pick G)
  y : Full (A:=P.y.law.boundary) (S.y.pick G)
  z : Full (A:=P.z.law.boundary) (S.z.pick G)
  w : Full (A:=P.w.law.boundary) (S.w.pick G)

structure Maps where
  ih : (S.x.space P.x).State →ₗ[F] (S.y.space P.y).State
  unzip : (S.y.space P.y).State →ₗ[F] (S.z.space P.z).State
  saddle : (S.z.space P.z).State →ₗ[F] (S.w.space P.w).State
  zip : (S.w.space P.w).State →ₗ[F] (S.x.space P.x).State

def maps (h : S.Spans P) : S.Maps P :=
  ⟨JFlat.Boundary.Restriction.middle h.x h.y (P.diagram ok).a,
   JFlat.Boundary.Restriction.middle h.y h.z (P.diagram ok).b,
   JFlat.Boundary.Restriction.middle h.z h.w (P.diagram ok).c,
   JFlat.Boundary.Restriction.middle h.w h.x (P.diagram ok).d⟩

def ClosedValues (D : S.Maps P) :=
  S.x.Measures P.x ∧ S.y.Measures P.y ∧ S.z.Measures P.z ∧ S.w.Measures P.w ∧
  (∀ f, S.x.Inserts S.y P.x P.y (P.diagram ok).a f ↔ f = D.ih) ∧
  (∀ f, S.y.Inserts S.z P.y P.z (P.diagram ok).b f ↔ f = D.unzip) ∧
  (∀ f, S.z.Inserts S.w P.z P.w (P.diagram ok).c f ↔ f = D.saddle) ∧
  (∀ f, S.w.Inserts S.x P.w P.x (P.diagram ok).d f ↔ f = D.zip)

theorem closed_values (h : S.Spans P) (g : Realized G) (p : KR G chosen.extend l) :
    S.ClosedValues P ok (S.maps P ok h) :=
  ⟨S.x.measures g l P.x p.x,S.y.measures g l P.y p.y,
   S.z.measures g l P.z p.z,S.w.measures g l P.w p.w,
   S.x.determined S.y g l P.x P.y h.x h.y _ p.y,
   S.y.determined S.z g l P.y P.z h.y h.z _ p.z,
   S.z.determined S.w g l P.z P.w h.z h.w _ p.w,
   S.w.determined S.x g l P.w P.x h.w h.x _ p.x⟩

end Sites

end
end JFlat.Disk.MarkedInput.CutTests
