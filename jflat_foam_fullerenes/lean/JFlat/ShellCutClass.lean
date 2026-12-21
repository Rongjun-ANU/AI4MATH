/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellIncoming

/-! Comparison with closed cuts at generic planes, using simultaneous
dot motions in the slab. The only restriction on the collared side
is an incoming filling, which the closed side supplies automatically.
In particular the comparison from the empty web is unconditional. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
noncomputable section
open Set Topology
open JFlat.PL (Space Plane atLevel xy)
open JFlat.Disk.Spherical.Fixed (Components atom transfer transfer_at)
open JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
open Sweep
open scoped Classical
variable {S Z T U : Set Space} {P : Prescribed.Diagram} {W : Set Plane}
  {A B : Representative P W} {K : Type} [Field K]

namespace WebObject
open Scene.Straighten
variable {G H I J : Oriented} {a b : Scene}

def Actual (G H : Oriented) (a : Scene) :=
  Scene.ClosedCut a G.forget.val H.forget.val

theorem Actual.inSlab (p : Actual G H a) : InSlab G H a :=
  ⟨Scene.ClosedCut.actual p,(Scene.ClosedCut.charts p).1,(Scene.ClosedCut.charts p).2⟩

namespace Cut

abbrev Piece (G H : Oriented) := Family G H (Actual G H)
abbrev Hom (G H : Oriented) := Family.Classes G H (Actual G H)

def mk (p : Actual G H a) : Hom G H :=
  Quot.mk Family.marked ⟨a,p.inSlab,p⟩

theorem representative (X : Hom G H) : ∃ a, ∃ p : Actual G H a, mk p = X := by
  induction X using Quot.inductionOn with
  | _ x => exact ⟨x.val,x.property.2,rfl⟩

theorem exact (p : Actual G H a) (q : Actual G H b) :
    mk p = mk q ↔ Scene.Simultaneous a b :=
  Family.exact ⟨a,p.inSlab,p⟩ ⟨b,q.inSlab,q⟩

def forget : Hom G H → Arrow G H := Family.map

theorem injective : Function.Injective (@forget G H) := Family.injective

theorem raw (p : Actual G H a) :
    (forget (mk p)).underlying.val.val = Quot.mk Scene.Related a := rfl

theorem source (X : Hom G H) : Admits G := by
  obtain ⟨_,p,_⟩ := representative X
  exact incoming (G:=G) (H:=H) p

def equivalence (p : Admits G) (H : Oriented) : Hom G H ≃ Arrow G H :=
  Family.comparison (fun m => (closed_iff m).mpr p)

theorem image (V : Arrow G H) : (∃ X : Hom G H, forget X = V) ↔ Admits G :=
  ⟨fun h => source h.choose,fun p => (equivalence p H).surjective V⟩

def comparison (G H : Oriented) : Hom G H ≃ {_V : Arrow G H // Admits G} where
  toFun X := ⟨forget X,source X⟩
  invFun Y := (equivalence Y.property H).symm Y.val
  left_inv X := (equivalence (source X) H).symm_apply_apply X
  right_inv Y := Subtype.ext ((equivalence Y.property H).apply_symm_apply Y.val)

def fromEmpty (H : Oriented) : Hom empty H ≃ Arrow empty H :=
  equivalence admit_empty H

def half (G : Oriented) (e : G.support = Prescribed.view P all) :
    FullClass P G.vertices ≃ Hom empty G :=
  (classes G e).trans (fromEmpty G).symm

theorem forget_half (e : G.support = Prescribed.view P all) (X : FullClass P G.vertices) :
    forget (half G e X) = classes G e X := (fromEmpty G).apply_symm_apply _

theorem half_mk (e : G.support = Prescribed.view P all) (A : Representative P G.vertices) :
    ∃ h : Actual empty G (scene A), half G e (Quot.mk full A) = mk h := by
  have m := classes_mk G e A
  refine ⟨(Arrow.half_closed m).closed,injective ?_⟩
  rw [forget_half]
  exact Arrow.ext m.2.2.2.symm

theorem model (X : Hom empty G) (e : G.support = Prescribed.view P all) :
    ∃ A : Representative P G.vertices, half G e (Quot.mk full A) = X := by
  obtain ⟨Y,rfl⟩ := (half G e).surjective X
  induction Y using Quot.inductionOn with
  | _ A => exact ⟨A,rfl⟩

def identity (p : Admits G) : Hom G G := (equivalence p G).symm (Arrow.identity G)

theorem forget_identity (p : Admits G) : forget (identity p) = Arrow.identity G :=
  (equivalence p G).apply_symm_apply _

theorem cylinder (p : Admits G) :
    ∃ h : Actual G G (Scene.cylinder G.forget.val), identity p = mk h := by
  refine ⟨(closed_iff (Arrow.cylinder G)).mpr p,injective ?_⟩
  rw [forget_identity]
  exact Arrow.ext rfl

theorem admits_iff : Admits G ↔ Nonempty (Hom G G) :=
  ⟨fun p => ⟨identity p⟩,fun h => source h.some⟩

def comp (U : Hom H I) (V : Hom G H) : Hom G I :=
  (equivalence (source V) I).symm (Arrow.comp (forget U) (forget V))

theorem forget_comp (U : Hom H I) (V : Hom G H) :
    forget (comp U V) = Arrow.comp (forget U) (forget V) :=
  (equivalence (source V) I).apply_symm_apply _

theorem identity_comp (p : Admits H) (V : Hom G H) : comp (identity p) V = V := by
  apply injective
  rw [forget_comp,forget_identity,Arrow.identity_comp]

theorem comp_identity (p : Admits G) (V : Hom G H) : comp V (identity p) = V := by
  apply injective
  rw [forget_comp,forget_identity,Arrow.comp_identity]

theorem assoc (U : Hom I J) (V : Hom H I) (X : Hom G H) :
    comp (comp U V) X = comp U (comp V X) := by
  apply injective
  simp only [forget_comp,Arrow.comp_assoc]

theorem stack (p : Actual G H a) (q : Actual H I b) :
    ∃ c : Scene, ∃ r : Actual G I c, Scene.Simultaneous (a.stack b) c ∧
      comp (mk q) (mk p) = mk r := by
  obtain ⟨c,h,t⟩ := p.inSlab.concat q.inSlab
  refine ⟨c,(closed_iff h).mpr (source (mk p)),t,injective ?_⟩
  rw [forget_comp]
  exact Arrow.ext h.2.2.2.symm

theorem stack_exact (p : Actual G H a) (q : Actual H I b) {c : Scene} (r : Actual G I c) :
    comp (mk q) (mk p) = mk r ↔ Scene.Simultaneous (a.stack b) c := by
  rw [← injective.eq_iff,forget_comp,← Scene.related_iff_simultaneous
    (p.inSlab.stack_foam q.inSlab).distinct r.inSlab.foam.distinct,← Scene.exact_iff,
    ← Scene.compose_mk]
  exact ⟨fun e => congrArg (fun (V : Arrow G I) => V.underlying.val.val) e,
    fun t => by apply Arrow.ext; exact t⟩

def degree (X : Hom G H) := WebObject.degree (forget X)

theorem degree_mk (p : Actual G H a) : degree (mk p) = Scene.degree a := p.inSlab.degree

theorem degree_comp (p : Actual G H a) (q : Actual H I b) :
    degree (comp (mk q) (mk p)) = Scene.degree (a.stack b) := by
  rw [degree,forget_comp]
  exact p.inSlab.comp_degree q.inSlab

end Cut

end WebObject

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
