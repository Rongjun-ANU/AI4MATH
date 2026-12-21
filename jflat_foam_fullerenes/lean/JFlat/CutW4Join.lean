/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutW4Grade

/-! A generator entering L₀ at degree minus five cannot acquire a
new class by sewing. The adjoint of I–H and the zip both raise the
degree by one, and the source has no class at degree minus six. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint Unbounded.Shell.Joint.Tables
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular.Intrinsic JFlat.Boundary.Restriction
variable {t : Frame} {G : Geometry t.input} {l : Corners t.input}
namespace Oblique
open W4Index
variable {s e : Frame}

theorem forward_zero {A B : Boundary} (f : Saddle A B) (x : A.Foam)
    (h : A.classOf (A.gen x) = 0) : B.classOf (B.gen (f.glue x)) = 0 := by
  have e := congrArg f.induced h
  rw [f.induced_class,map_zero] at e
  simpa [Saddle.onFree,Boundary.gen,Finsupp.linearCombination_single] using e

theorem back_zero {A B : Boundary} (f : Saddle A B) (a : A.Symmetric) (b : B.Symmetric)
    (x : B.Foam) (h : B.classOf (B.gen x) = 0) :
    A.classOf (A.gen (f.reflect x)) = 0 := by
  rw [← map_zero A.classOf,A.class_eq]
  intro y
  have e := (B.class_eq _ _).mp (h.trans (map_zero B.classOf).symm) (f.glue y)
  rw [A.close_gen,a,← f.slide,b,map_zero]
  rwa [B.close_gen,map_zero] at e

variable (P : Theory G (start chosen.extend) l) (ok : Interface.allFour t = true)
  (card : Count t.input wDims) (ny : Missing P.y) (nw : Missing P.w)

set_option maxHeartbeats 800000 in
include ok card ny nw in
theorem joined (x : (familyAt G G.x l.x.marked).Generator) (wt : x.val.degree = -5)
    {a : Input} {j : ℕ} {X : View a.web[j]!} {Y : View a.web[(j+1)%4]!}
    (F : Strip a j X Y) (u : Uses G F) (o : Bool)
    {D : Body (Sewn.diagram (a:=a) (j:=j) X Y o)}
    (d : Registered (G.sources (start chosen.extend)) D) (q : D.Traced)
    (top : Sewn.graph a j (!o) = t.input.web[0]!)
    (eq : HEq (F.attach o D q) x.val) :
    P.x.law.boundary.classOf (P.x.law.boundary.gen x) = 0 := by
  have ne (i : ℕ) {c : ℕ} (a : t.input.colors[i]!.size = c)
      (b : t.input.colors[i]! = enumerate t.input.web[i]!) (n : c ≠ 180) :
      t.input.web[i]! ≠ t.input.web[0]! := by
    intro v
    rw [b,v,← l.x.colors,card.a0] at a
    exact n a.symm
  have y := ne 1 card.a1 l.y.colors (by decide)
  have z := ne 2 card.a2 l.z.colors (by decide)
  have w := ne 3 card.a3 l.w.colors (by decide)
  cases u <;> cases o
  · exact (y top).elim
  · have e := eq_of_heq eq
    have a : D.degree = -6 := by
      rw [← e,G.ih.degree] at wt
      change D.degree + 1 = -5 at wt
      omega
    have y0 := ny ⟨D,d⟩ a
    have key := back_zero (P.diagram ok).a (symmetric l.x.marked P.x)
      (symmetric l.y.marked P.y) _ y0
    have v : (P.diagram ok).a.reflect (⟨D,d⟩ : (familyAt G G.y l.y.marked).Generator) = x :=
      Subtype.ext (p:=(familyAt G G.x l.x.marked).included) e
    rw [v] at key
    exact key
  · exact (z top).elim
  · exact (y top).elim
  · exact (w top).elim
  · exact (z top).elim
  · have e := eq_of_heq eq
    have a : D.degree = -6 := by
      rw [← e,G.zip.degree] at wt
      change D.degree + 1 = -5 at wt
      omega
    have key := forward_zero (P.diagram ok).d _ (nw ⟨D,d⟩ a)
    have v : (P.diagram ok).d.glue (⟨D,d⟩ : (familyAt G G.w l.w.marked).Generator) = x :=
      Subtype.ext (p:=(familyAt G G.x l.x.marked).included) e
    rw [v] at key
    exact key
  · exact (w top).elim

def Origins {w : Web} {V : View w} (D : Body V) (J : Geometry t.input) :=
  (∃ A : Carrier V, chosen.extend.accepts A ∧ A.body = D) ∨
  (∃ (b : Bool) (e : Expression) (P : Supported w b e) (u : Supported.Index e),
    P.exhibit V u = D) ∨
  (∃ (B : Body V) (_ : Registered (J.sources (start chosen.extend)) B)
    (R : Body.Track B), R.add = D) ∨
  ∃ (a : Input) (j : ℕ) (X : View a.web[j]!) (Y : View a.web[(j+1)%4]!)
    (F : Strip a j X Y) (_ : Uses J F) (o : Bool)
    (B : Body (Sewn.diagram (a:=a) (j:=j) X Y o))
    (_ : Registered (J.sources (start chosen.extend)) B) (q : B.Traced),
    Sewn.graph a j (!o) = w ∧ HEq (F.attach o B q) D

theorem origins {w : Web} {V : View w} {D : Body V}
    (r : Registered (G.sources (start chosen.extend)) D) : Origins D G := by
  cases r with
  | initial A p => exact .inl p
  | disk R u => exact .inr (.inl ⟨_,_,R,u,rfl⟩)
  | mark h k => exact .inr (.inr (.inl ⟨_,h,k,rfl⟩))
  | join F u _ o d h _ => exact .inr (.inr (.inr ⟨_,_,_,_,F,u,o,_,d,h,rfl,HEq.rfl⟩))

def spanOf (A : Boundary) {U : Type} (i : U → A.Foam) :=
  LinearMap.range (A.classOf.comp (extend i))

theorem in_span {A : Boundary} {U : Type} (i : U → A.Foam) (v : A.Free) (u : U)
    (h : A.classOf v = A.classOf (A.gen (i u))) : A.classOf v ∈ spanOf A i :=
  ⟨(A.restrictTo i).gen u,by rw [LinearMap.comp_apply,extend_gen,h]⟩

include ok card ny nw in
theorem minus_five (S : Sites G l) (r : Sites.RealizedWords G)
    (only : ∀ b, (t.input.web[0]!,b) ∈ Disk.marked → b = true) :
    (StateDegree.ofLaw P.x.law).piece (-5) ≤ spanOf P.x.law.boundary (S.x.pick G) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨x,w⟩,rfl⟩
  change P.x.law.boundary.classOf (P.x.law.boundary.gen x) ∈ spanOf _ _
  change (x : (familyAt G G.x l.x.marked).Generator).val.degree = -5 at w
  have E := origins (G:=G) (x : (familyAt G G.x l.x.marked).Generator).property
  rcases E with ⟨A,⟨T,q,⟨b,m,j,d,B,eq⟩,rfl⟩,e⟩|⟨b,u,M,v,e⟩|⟨B,h,R,e⟩|⟨a,j,X,Y,F,u,o,D,h,q,z,k⟩
  · subst T
    have v : S.x.enter G B = x := Subtype.ext (p:=(familyAt G G.x l.x.marked).included) e
    exact in_span _ _ (S.x.cut B) (v ▸ (S.x.represents P.x.law B).symm)
  · have eq := only b M.marked
    subst b
    obtain ⟨B,_,a⟩ := S.x.supported P.x.law r.1 M v x e.symm
    exact in_span _ _ (S.x.cut B) a
  · have v : (⟨R.add,Registered.mark h R⟩ : (familyAt G G.x l.x.marked).Generator) = x :=
      Subtype.ext e
    have q := triple (m:=l.x.marked) (J:=G) P.x h R
    rw [v] at q
    rw [q]
    exact zero_mem _
  · have a := joined P ok card ny nw x w F u o h q z k
    rw [a]
    exact zero_mem _

end Oblique

end
end JFlat.Disk.MarkedInput.CutTests
