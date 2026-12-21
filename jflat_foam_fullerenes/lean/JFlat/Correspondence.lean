/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StateDegree

/-! Two descriptions of a universal construction may use different
generator sets. A correspondence covering both sets and preserving
closed pairings suffices. Distinct presentations need not be identified
before taking the radical quotient. -/
namespace JFlat.Disk
noncomputable section
open Module Submodule

structure Correspondence (A B : Boundary) where
  rel : A.Foam → B.Foam → Prop
  left : ∀ x, ∃ y, rel x y
  right : ∀ y, ∃ x, rel x y
  pair : ∀ {x y u v}, rel x u → rel y v → A.closed x y = B.closed u v

namespace Correspondence
variable {A B C D : Boundary} (P : Correspondence A B) (Q : Correspondence C D)

def reverse : Correspondence B A :=
  ⟨fun x y => P.rel y x,P.right,P.left,fun h k => (P.pair h k).symm⟩

def free : A.Free →ₗ[F] B.Free :=
  Finsupp.linearCombination F (fun x => B.gen (P.left x).choose)

theorem agree (v : A.Free) {a b} (ab : P.rel a b) :
    B.close (P.free v) b = A.close v a := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y h k => simp [h,k]
  | single x c =>
    rw [free,Finsupp.linearCombination_single,map_smul,Pi.smul_apply,B.close_gen,
      Boundary.close,Finsupp.linearCombination_single,Pi.smul_apply]
    rw [P.pair (P.left x).choose_spec ab]

theorem descends : A.radical ≤ LinearMap.ker (B.classOf.comp P.free) := by
  intro v hv
  rw [LinearMap.mem_ker,LinearMap.comp_apply,← map_zero B.classOf,B.class_eq]
  intro b
  obtain ⟨a,ab⟩ := P.right b
  rw [P.agree v ab,LinearMap.mem_ker.mp hv,map_zero]
  rfl

def send : A.State →ₗ[F] B.State :=
  A.radical.liftQ (B.classOf.comp P.free) P.descends

theorem read (v : A.State) {a b} (ab : P.rel a b) :
    B.inspect (P.send v) b = A.inspect v a := by
  obtain ⟨x,rfl⟩ := A.radical.mkQ_surjective v
  exact P.agree x ab

theorem back (v : A.State) : P.reverse.send (P.send v) = v := by
  apply A.inspect_injective
  funext a
  obtain ⟨b,ab⟩ := P.left a
  rw [P.reverse.read _ (a:=b) ab,P.read _ ab]

def equiv : A.State ≃ₗ[F] B.State :=
  LinearEquiv.ofLinearMap P.send P.reverse.send (LinearMap.ext P.reverse.back) (LinearMap.ext P.back)

theorem represents {a b} (ab : P.rel a b) :
    P.equiv (A.classOf (A.gen a)) = B.classOf (B.gen b) := by
  apply B.inspect_injective
  funext d
  obtain ⟨c,cd⟩ := P.right d
  change B.inspect (P.send _) _ = _
  rw [P.read _ cd,A.inspect_class,B.inspect_class,A.close_gen,B.close_gen]
  exact P.pair ab cd

/-- The two saddles agree after closing against every corresponding
test. This includes a change of subdivision on either side. -/
def Matches (f : Saddle A C) (g : Saddle B D) :=
  ∀ {a b c d}, P.rel a b → Q.rel c d → C.closed (f.glue a) c = D.closed (g.glue b) d

theorem commute {f : Saddle A C} {g : Saddle B D} (h : P.Matches Q f g) :
    g.induced.comp P.equiv.toLinearMap = Q.equiv.toLinearMap.comp f.induced := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := A.radical.mkQ_surjective v
  change (g.induced.comp P.equiv.toLinearMap) (A.classOf x) =
    (Q.equiv.toLinearMap.comp f.induced) (A.classOf x)
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single a s =>
    have e : Finsupp.single a s = s • A.gen a := by simp [Boundary.gen]
    rw [e,map_smul,map_smul,map_smul]
    apply congrArg (s • ·)
    obtain ⟨b,ab⟩ := P.left a
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change g.induced (P.equiv (A.classOf (A.gen a))) = Q.send (f.induced (A.classOf (A.gen a)))
    rw [P.represents ab]
    apply D.inspect_injective
    funext d
    obtain ⟨c,cd⟩ := Q.right d
    rw [Q.read _ cd,g.induced_class,f.induced_class,D.inspect_class,C.inspect_class]
    simp only [Saddle.onFree,Boundary.gen,Finsupp.linearCombination_single,one_smul,
      Function.comp_apply,Boundary.close]
    exact (h ab cd).symm

def Graded (a : StateDegree A) (b : StateDegree B) :=
  ∀ {x y}, P.rel x y → a.wt x = b.wt y

variable {a : StateDegree A} {b : StateDegree B}

theorem pieces (h : P.Graded a b) (d : ℤ) :
    (a.piece d).map P.equiv.toLinearMap = b.piece d := by
  rw [StateDegree.piece,map_span,StateDegree.piece]
  apply congrArg (span F)
  ext y
  constructor
  · rintro ⟨_,⟨⟨x,hx⟩,rfl⟩,rfl⟩
    obtain ⟨u,hu⟩ := P.left x
    exact ⟨⟨u,(h hu).symm.trans hx⟩,(P.represents hu).symm⟩
  · rintro ⟨⟨u,hu⟩,rfl⟩
    obtain ⟨x,hx⟩ := P.right u
    exact ⟨_,⟨⟨x,(h hx).trans hu⟩,rfl⟩,P.represents hx⟩

theorem dimension (h : P.Graded a b) (d : ℤ) :
    finrank F (b.piece d) = finrank F (a.piece d) :=
  (P.equiv.ofSubmodules _ _ (P.pieces h d)).finrank_eq.symm

end Correspondence
end
end JFlat.Disk
