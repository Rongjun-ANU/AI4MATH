/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedTransport

/-! Quotient before the universal construction. These are classes of
individual representatives, before taking the free vector space.
The reflection identity ensures that arbitrary representative choices
in a gluing give the same state, even for a relation which is not
closed under gluing. -/
namespace JFlat.Disk.MarkedInput
noncomputable section

variable {A B : Boundary} {a : StateDegree A} {b : StateDegree B}

structure Identification (a : StateDegree A) where
  step : A.Foam → A.Foam → Prop
  degree : ∀ {x y}, step x y → a.wt x = a.wt y
  left : ∀ {x y}, step x y → ∀ z, A.closed x z = A.closed y z
  right : ∀ {x y}, step x y → ∀ z, A.closed z x = A.closed z y

namespace Identification
variable (P : Identification a) (Q : Identification b)

def quotient : Boundary where
  Foam := Quot P.step
  closed x y := Quot.liftOn₂ x y A.closed (fun z _ _ h => P.right h z)
    (fun _ _ z h => P.left h z)

def proj : Correspondence A P.quotient where
  rel x u := Quot.mk P.step x = u
  left _ := ⟨_,rfl⟩
  right u := ⟨_,Quot.out_eq u⟩
  pair := by rintro _ _ _ _ rfl rfl; rfl

def grading : StateDegree P.quotient where
  wt := Quot.lift a.wt (fun _ _ h => P.degree h)
  pair x y := by
    induction x using Quot.inductionOn with
    | _ x =>
      induction y using Quot.inductionOn with
      | _ y => exact a.pair x y

theorem graded : P.proj.Graded a P.grading := by rintro _ _ rfl; rfl

def attach (D : Saddle A B) : Saddle P.quotient Q.quotient where
  glue x := Quot.mk Q.step (D.glue (Quot.out x))
  reflect y := Quot.mk P.step (D.reflect (Quot.out y))
  slide x y := by
    have s := P.proj.pair (Quot.out_eq x) (show P.proj.rel (D.reflect (Quot.out y)) _ from rfl)
    have t := Q.proj.pair (show Q.proj.rel (D.glue (Quot.out x)) _ from rfl) (Quot.out_eq y)
    exact t.symm.trans ((D.slide _ _).trans s)

theorem compatible (D : Saddle A B) :
    P.proj.Matches Q.proj D (P.attach Q D) := by
  intro x u z v l r
  exact (D.slide x z).trans ((P.proj.pair l (show P.proj.rel (D.reflect z) _ from rfl)).trans
    (by
      have e := P.proj.pair (Quot.out_eq u) (show P.proj.rel (D.reflect z) _ from rfl)
      rw [← e,← D.slide]
      exact Q.proj.pair (show Q.proj.rel (D.glue (Quot.out u)) _ from rfl) r))

theorem shifts {D : Saddle A B} {s : ℤ} (h : a.Shifts b D s) :
    P.grading.Shifts Q.grading (P.attach Q D) s := by
  intro u
  exact (h (Quot.out u)).trans (congrArg (· + s) (P.graded (Quot.out_eq u)))

theorem image (D : Saddle A B) {x y : A.Foam} (e : Quot.mk P.step x = Quot.mk P.step y) :
    Q.quotient.classOf (Q.quotient.gen (Quot.mk Q.step (D.glue x))) =
      Q.quotient.classOf (Q.quotient.gen (Quot.mk Q.step (D.glue y))) := by
  rw [Q.quotient.class_eq]
  intro z
  erw [Boundary.close_gen,Boundary.close_gen]
  induction z using Quot.inductionOn with
  | _ z =>
    change B.closed (D.glue x) z = B.closed (D.glue y) z
    rw [D.slide,D.slide]
    exact P.proj.pair e (show P.proj.rel (D.reflect z) _ from rfl)

end Identification

variable {D : Diagram} {L : Grading D}

structure Identifications (L : Grading D) where
  x : Identification L.x
  y : Identification L.y
  z : Identification L.z
  w : Identification L.w

namespace Identifications
variable (R : Identifications L)

def diagram : Diagram where
  L0 := R.x.quotient
  L1 := R.y.quotient
  K0 := R.z.quotient
  K1 := R.w.quotient
  a := R.x.attach R.y D.a
  b := R.y.attach R.z D.b
  c := R.z.attach R.w D.c
  d := R.w.attach R.x D.d

def grading : Grading R.diagram :=
  ⟨R.x.grading,R.y.grading,R.z.grading,R.w.grading,R.x.shifts R.y L.ih,
    R.y.shifts R.z L.unzip,R.z.shifts R.w L.saddle,R.w.shifts R.x L.zip⟩

def presents : Presents L R.grading :=
  ⟨R.x.proj,R.y.proj,R.z.proj,R.w.proj,R.x.graded,R.y.graded,R.z.graded,R.w.graded,
    R.x.compatible R.y _,R.y.compatible R.z _,R.z.compatible R.w _,R.w.compatible R.x _⟩

end Identifications
end
end JFlat.Disk.MarkedInput
