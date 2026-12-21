/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutSpan

/-! Universal pairings on generic-cut classes. On any representatives
the closed value is the ordinary value of the two collared halves.
A middle map is uniquely characterized by inserting its strip before
making this measurement. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic Film.Boundary
variable {w : Web} {b : Bool} {V : View w} {m : (w,b) ∈ Disk.marked}
open JFlat.Boundary.Restriction

theorem replace_left {A : Boundary} {x y : A.Foam}
    (e : A.classOf (A.gen x) = A.classOf (A.gen y)) (z : A.Foam) :
    A.closed x z = A.closed y z := by
  have t := (A.class_eq _ _).mp e z
  rwa [A.close_gen,A.close_gen] at t

theorem replace_right {A : Boundary} (h : A.Symmetric) {x y : A.Foam}
    (e : A.classOf (A.gen x) = A.classOf (A.gen y)) (z : A.Foam) :
    A.closed z x = A.closed z y :=
  (h _ _).trans ((replace_left e z).trans (h _ _))

namespace Site
variable {a : Input} {G : Geometry a} (S : Site V m)
  {w' : Web} {b' : Bool} {V' : View w'} {m' : (w',b') ∈ Disk.marked}
  (T : Site V' m') (g : Realized G) (l : Corners a)
  (P : Points.Expansion (familyAt G V m)) (Q : Points.Expansion (familyAt G V' m'))

abbrev space := P.law.boundary.restrictTo (S.pick G)
def weight := grading (S.pick G) (StateDegree.ofLaw P.law)

theorem weight_eq (x : S.Tests) :
    (S.weight P).wt x = Cut.degree (Cut.identify empty S.web x) := S.pick_degree G x

def Measures := ∀ A B : Rep V, (S.space P).closed (S.cut A) (S.cut B) =
  ((familyAt G V m).sheet (S.enter G A) (S.enter G B)).ordinary

include g l in
theorem measures (p : InputAt (familyAt G V m)) : S.Measures P := by
  intro A B
  exact (replace_left (S.represents P.law A) (S.pick G (S.cut B))).trans
    ((replace_right (A:=P.law.boundary) (symmetric m P) (S.represents P.law B) (S.enter G A)).trans
      (Cellular.Intrinsic.pair m g l p P _ _))

variable (h : Full (A:=P.law.boundary) (S.pick G))
  (k : Full (A:=Q.law.boundary) (T.pick G)) (f : Saddle P.law.boundary Q.law.boundary)

def Inserts (d : (S.space P).State →ₗ[F] (T.space Q).State) :=
  ∀ (A : Rep V) (B : Rep V'), (T.space Q).inspect
    (d ((S.space P).classOf ((S.space P).gen (S.cut A)))) (T.cut B) =
      ((familyAt G V' m').sheet (f.glue (S.enter G A)) (T.enter G B)).ordinary

include g l in
theorem inserts (q : InputAt (familyAt G V' m')) :
    S.Inserts T P Q f (JFlat.Boundary.Restriction.middle h k f) := by
  intro A B
  refine (middle_test h k f _ _).trans ?_
  refine (f.slide _ _).trans ((replace_left (S.represents P.law A) _).trans ?_)
  exact (f.slide _ _).symm.trans
    ((replace_right k.symm (T.represents Q.law B) _).trans
      (Cellular.Intrinsic.pair m' g l q Q _ _))

include g l in
theorem determined (q : InputAt (familyAt G V' m')) :
    ∀ d, S.Inserts T P Q f d ↔ d = JFlat.Boundary.Restriction.middle h k f := by
  intro d
  have v := S.inserts T g l P Q h k f q
  refine ⟨fun a => ?_,fun e => e.symm ▸ v⟩
  apply JFlat.Boundary.Restriction.unique h k f
  intro x y
  obtain ⟨A,rfl⟩ := S.onto x
  obtain ⟨B,rfl⟩ := T.onto y
  exact (a A B).trans ((v A B).symm.trans (middle_test h k f _ _))

end Site

end
end JFlat.Disk.MarkedInput.CutTests
