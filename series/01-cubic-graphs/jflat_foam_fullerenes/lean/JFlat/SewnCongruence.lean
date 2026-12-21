/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.GeneratorQuotient

/-! Generate the congruence under all four attachments in both
directions. Saddles on the resulting generator classes now agree
on the nose for any representative, before taking the radical. -/
namespace JFlat.Disk.MarkedInput
noncomputable section
variable {D : Diagram} {L : Grading D} {A B : Boundary} {a : StateDegree A} {b : StateDegree B}


inductive Arrow (L : Grading D) :
    {A B : Boundary} → StateDegree A → StateDegree B → Saddle A B → Prop
  | ih : Arrow L L.x L.y D.a
  | unzip : Arrow L L.y L.z D.b
  | saddle : Arrow L L.z L.w D.c
  | zip : Arrow L L.w L.x D.d

def Dual (a : StateDegree A) (b : StateDegree B) (s : Saddle A B) :=
  (∀ x y, A.closed x y = A.closed y x) ∧
  (∀ x y, B.closed x y = B.closed y x) ∧
  ∃ d, a.Shifts b s d ∧ ∀ y, a.wt (s.reflect y) = b.wt y + d

def Reversible (L : Grading D) :=
  ∀ {A B : Boundary} {a : StateDegree A} {b : StateDegree B} {s : Saddle A B},
    Arrow L a b s → Dual a b s

namespace Identifications

inductive Sew (R : Identifications L) : {A : Boundary} → StateDegree A → A.Foam → A.Foam → Prop
  | x {u v} (k : R.x.step u v) : Sew R L.x u v
  | y {u v} (k : R.y.step u v) : Sew R L.y u v
  | z {u v} (k : R.z.step u v) : Sew R L.z u v
  | w {u v} (k : R.w.step u v) : Sew R L.w u v
  | forward {A B : Boundary} {a : StateDegree A} {b : StateDegree B} {s : Saddle A B}
      {u v} (h : Arrow L a b s) (k : Sew R a u v) : Sew R b (s.glue u) (s.glue v)
  | reverse {A B : Boundary} {a : StateDegree A} {b : StateDegree B} {s : Saddle A B}
      {u v} (h : Arrow L a b s) (k : Sew R b u v) : Sew R a (s.reflect u) (s.reflect v)

variable (R : Identifications L) (p : Reversible L)

def EqualTests (a : StateDegree A) (x y : A.Foam) :=
  a.wt x = a.wt y ∧ (∀ z, A.closed x z = A.closed y z) ∧ (∀ z, A.closed z x = A.closed z y)

include p in
theorem stable {x y : A.Foam} (k : R.Sew a x y) : EqualTests a x y := by
  induction k with
  | x k => exact ⟨R.x.degree k,R.x.left k,R.x.right k⟩
  | y k => exact ⟨R.y.degree k,R.y.left k,R.y.right k⟩
  | z k => exact ⟨R.z.degree k,R.z.left k,R.z.right k⟩
  | w k => exact ⟨R.w.degree k,R.w.left k,R.w.right k⟩
  | @forward X Y i j s u v h _ q =>
    obtain ⟨_,sym,d,f,_⟩ := p h
    have e (z) := (s.slide u z).trans ((q.2.1 _).trans (s.slide v z).symm)
    exact ⟨by rw [f,f,q.1],e,fun z => (sym z _).trans ((e z).trans (sym _ z))⟩
  | @reverse X Y i j s u v h _ q =>
    obtain ⟨sym,_,d,_,f⟩ := p h
    have e (z) := (s.slide z u).symm.trans ((q.2.2 _).trans (s.slide z v))
    exact ⟨by rw [f,f,q.1],fun z => (sym _ z).trans ((e z).trans (sym z _)),e⟩

def saturated (p : Reversible L) (a : StateDegree A) : Identification a where
  step := R.Sew a
  degree k := (R.stable p k).1
  left k := (R.stable p k).2.1
  right k := (R.stable p k).2.2

def close (p : Reversible L) : Identifications L :=
  ⟨R.saturated p L.x,R.saturated p L.y,R.saturated p L.z,R.saturated p L.w⟩

variable {s : Saddle A B}

theorem glue (h : Arrow L a b s) (x : A.Foam) :
    ((R.saturated p a).attach (R.saturated p b) s).glue (Quot.mk (R.Sew a) x) =
      Quot.mk (R.Sew b) (s.glue x) := by
  let F := Quot.map s.glue (show ∀ ⦃u v⦄, R.Sew a u v → R.Sew b (s.glue u) (s.glue v)
    from fun _ _ t => .forward h t)
  exact congrArg F (Quot.out_eq (Quot.mk (R.Sew a) x))

theorem reflect (h : Arrow L a b s) (y : B.Foam) :
    ((R.saturated p a).attach (R.saturated p b) s).reflect (Quot.mk (R.Sew b) y) =
      Quot.mk (R.Sew a) (s.reflect y) := by
  let F := Quot.map s.reflect (show ∀ ⦃u v⦄, R.Sew b u v → R.Sew a (s.reflect u) (s.reflect v)
    from fun _ _ t => .reverse h t)
  exact congrArg F (Quot.out_eq (Quot.mk (R.Sew b) y))

end Identifications

open Spherical.Fixed Spherical.Fixed.Ordinary

theorem Theory.reversible {t : Frame} {G : Geometry t.input} {T : Testers} {h : Corners t.input}
    (P : Theory G T h) (ok : Interface.allFour t = true) : Reversible (P.grading ok) := by
  have x (u v) := congrArg (fun z : Integral.S => z.coeff 0) (P.x.law.symmetric u v)
  have y (u v) := congrArg (fun z : Integral.S => z.coeff 0) (P.y.law.symmetric u v)
  have z (u v) := congrArg (fun q : Integral.S => q.coeff 0) (P.z.law.symmetric u v)
  have w (u v) := congrArg (fun z : Integral.S => z.coeff 0) (P.w.law.symmetric u v)
  intro A B a b s e
  cases e with
  | ih => exact ⟨x,y,1,(P.grading ok).ih,fun _ => rfl⟩
  | unzip => exact ⟨y,z,1,(P.grading ok).unzip,fun _ => rfl⟩
  | saddle => exact ⟨z,w,2,(P.grading ok).saddle,fun _ => rfl⟩
  | zip => exact ⟨w,x,1,(P.grading ok).zip,fun _ => rfl⟩

end
end JFlat.Disk.MarkedInput
