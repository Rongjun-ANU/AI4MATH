/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntrinsicAssembly

/-! Apply the universal construction to representatives modulo motions.
The affine domains need not be a triangulation. The parameter R can
impose the relative isotopy condition, or allow any endpoint carrying
the marked strata and the upper boundary correctly. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

structure Motion {A B : Carrier V} (h : Change A B) where
  stage : ℝ → XYZ ≃ₜ XYZ
  continuous : Continuous (fun p : ℝ × XYZ => stage p.1 p.2)
  inverse : Continuous (fun p : ℝ × XYZ => (stage p.1).symm p.2)
  start : ∀ x, stage 0 x = x
  finish : stage 1 = h.map
  fixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ u, stage t (PL.atLevel u (A.level + 1)) =
    PL.atLevel u (A.level + 1)

structure Moves where
  allow : ∀ {w : Web} {V : View w} {A B : Carrier V}, Change A B → Prop

def isotopy : Moves := ⟨fun h => Nonempty (Motion h)⟩
def endpoint : Moves := ⟨fun _ => True⟩

variable {a : Input} {G : Geometry a} {C : Class} {b : Bool} (m : (w,b) ∈ Disk.marked)
  (k : AtRim V) (g : Realized G) (l : Corners a)

def generator (G : Geometry a) (A : Carrier V) (p : C.accepts A) :
    (family G C V m).Generator := ⟨_,enters G A p k⟩

def step (R : Moves) (X Y : (family G C V m).Generator) :=
  ∃ (A B : Carrier V) (h : Change A B), X.val = A.body ∧ Y.val = B.body ∧
    h.dotted ∧ R.allow h

variable (H : InputAt (family G C V m)) (P : Points.Expansion (family G C V m))

include g l H in
theorem pair (X Y : (family G C V m).Generator) :
    P.law.boundary.closed X Y = ((family G C V m).sheet X Y).ordinary := by
  obtain ⟨s,t⟩ := formula g l m H X Y
  exact Family.direct P X Y s t

theorem symmetric (X Y : (family G C V m).Generator) :
    P.law.boundary.closed X Y = P.law.boundary.closed Y X := by
  exact congrArg (fun z : Integral.S => z.coeff 0) (P.law.symmetric X Y)

include g l H k in
theorem slide_left {R : Moves} {X Y : (family G C V m).Generator} (s : step m R X Y)
    (Z : (family G C V m).Generator) : P.law.boundary.closed X Z = P.law.boundary.closed Y Z := by
  rw [pair m g l H P,pair m g l H P]
  obtain ⟨A,B,h,e,f,d,_⟩ := s
  obtain ⟨_,hx⟩ := X
  obtain ⟨_,hy⟩ := Y
  dsimp at e f
  subst_vars
  exact h.pairing d k _ (Registered.properties Z.property).1 m

def identify (g : Realized G) (l : Corners a) (H : InputAt (family G C V m))
    (P : Points.Expansion (family G C V m)) (R : Moves) (k : AtRim V) :
    Identification (StateDegree.ofLaw P.law) where
  step := step m R
  degree := by
    rintro X Y ⟨A,B,h,e,f,d,_⟩
    change (X : (family G C V m).Generator).val.degree =
      (Y : (family G C V m).Generator).val.degree
    rw [e,f]
    exact h.degree d
  left s Z := slide_left m k g l H P s Z
  right s Z := (symmetric m P Z _).trans ((slide_left m k g l H P s Z).trans (symmetric m P _ Z))

theorem represented {A B : Carrier V} (p : C.accepts A) (q : C.accepts B)
    (h : Change A B) (d : h.dotted) (R : Moves) (r : R.allow h) :
    Quot.mk (identify m g l H P R k).step (generator m k G A p) =
      Quot.mk (identify m g l H P R k).step (generator m k G B q) :=
  Quot.sound (show step m R (generator m k G A p) (generator m k G B q) from
    ⟨A,B,h,rfl,rfl,d,r⟩)

theorem on_representatives (R : Moves) (X Y : (family G C V m).Generator) :
    let I := identify m g l H P R k
    I.quotient.closed (Quot.mk I.step X) (Quot.mk I.step Y) =
      ((family G C V m).sheet X Y).ordinary ∧ I.grading.wt (Quot.mk I.step X) = X.val.degree :=
  ⟨pair m g l H P X Y,rfl⟩

variable {t : Frame} {J : Geometry t.input} {c : Corners t.input}
  (j : Realized J) (h : KR J C c)
  (L : Theory J (start C) c) (ok : Interface.allFour t = true) (R : Moves)

def classes : Identifications (L.grading ok) where
  x := identify c.x.marked j c h.x L.x R (c.x.rim _)
  y := identify c.y.marked j c h.y L.y R (c.y.rim _)
  z := identify c.z.marked j c h.z L.z R (c.z.rim _)
  w := identify c.w.marked j c h.w L.w R (c.w.rim _)

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
