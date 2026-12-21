/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellEulerTop
import JFlat.ShellClosedCut
import JFlat.ShellMotionWebCollar

/-! Generic product cuts and simultaneous marked isotopy. The comparison
takes the class of the original foam, independently of chart choices or
any choice of representative after straightening. -/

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

structure InSlab (G H : Oriented) (a : Scene) : Prop where
  foam : Scene.Foam a
  bottom : GenericAt false a G.forget.val
  top : GenericAt true a H.forget.val

theorem Arrow.Represents.inSlab {V : Arrow G H} (p : Arrow.Represents a V) :
    InSlab G H a := ⟨p.1,generic p.2.1,generic p.2.2.1⟩

theorem Arrow.ext {X Y : Arrow G H} (e : X.underlying.val.val = Y.underlying.val.val) :
    X = Y := (Arrow.forget _ _).injective (Subtype.ext (Subtype.ext e))

def InSlab.arrow (p : InSlab G H a) : Arrow G H :=
  ⟨⟨⟨Quot.mk Scene.Related a,by
    obtain ⟨c,_,i,j,r⟩ := straighten p.foam G.forget.property H.forget.property p.bottom p.top
    exact ⟨c,i,j,Quot.sound r.symm⟩⟩,by
    obtain ⟨c,f,i,j,r⟩ := straighten p.foam G.forget.property H.forget.property p.bottom p.top
    exact ⟨c,f,i,j,Quot.sound r.symm⟩⟩⟩

theorem InSlab.marked (p : InSlab G H a) (q : InSlab G H b) :
    p.arrow = q.arrow ↔ Scene.Simultaneous a b := by
  rw [← Scene.related_iff_simultaneous p.foam.distinct q.foam.distinct,← Scene.exact_iff]
  exact ⟨fun e => congrArg (fun (V : Arrow G H) => V.underlying.val.val) e,fun h => by apply Arrow.ext; exact h⟩

theorem InSlab.degree (p : InSlab G H a) : WebObject.degree p.arrow = Scene.degree a := by
  obtain ⟨c,f,i,j,r⟩ := Arrow.represented p.arrow
  exact (degree_mk (show Arrow.Represents c p.arrow from ⟨f,i,j,r⟩)).trans
    (Scene.degree_eq f p.foam (Scene.exact_iff.mp r))

theorem InSlab.concat (p : InSlab G H a) (q : InSlab H I b) :
    ∃ F : Scene, Arrow.Represents F (Arrow.comp q.arrow p.arrow) ∧
      Scene.Simultaneous (a.stack b) F := by
  obtain ⟨F,r⟩ := Arrow.represented (Arrow.comp q.arrow p.arrow)
  have e : Quot.mk Scene.Related (a.stack b) = Quot.mk Scene.Related F :=
    (Scene.compose_mk a b).symm.trans r.2.2.2.symm
  exact ⟨F,r,(Scene.related_iff_simultaneous (Scene.dot_split p.foam.distinct
    q.foam.distinct) r.1.distinct).mp (Scene.exact_iff.mp e)⟩

theorem InSlab.stack_foam (p : InSlab G H a) (q : InSlab H I b) : Scene.Foam (a.stack b) := by
  obtain ⟨F,h,e⟩ := p.concat q
  have u := Scene.dot_split p.foam.distinct q.foam.distinct
  have m := (Scene.related_iff_simultaneous u h.1.distinct).mpr e
  exact Scene.Straighten.transfer h.1 m.symm
    (.join (Scene.scaled _ p.foam.flat) (Scene.scaled _ q.foam.flat))
    ((Scene.wires_half _ p.foam.wires).join (Scene.wires_half _ q.foam.wires)) u

theorem InSlab.comp_degree (p : InSlab G H a) (q : InSlab H I b) :
    WebObject.degree (Arrow.comp q.arrow p.arrow) = Scene.degree (a.stack b) := by
  obtain ⟨F,h,e⟩ := p.concat q
  exact (degree_mk h).trans (Scene.degree_eq h.1 (p.stack_foam q)
    ((Scene.related_iff_simultaneous (p.stack_foam q).distinct h.1.distinct).mpr e).symm)

/-- Restrict to a family of geometric representatives before taking the quotient. -/
def Family (G H : Oriented) (D : Scene → Prop) := {a : Scene // InSlab G H a ∧ D a}

namespace Family
variable {D : Scene → Prop}

def marked (x y : Family G H D) := Scene.Simultaneous x.val y.val

abbrev Classes (G H : Oriented) (D : Scene → Prop) := Quot (@marked G H D)

def map : Classes G H D → Arrow G H := Quot.lift (fun a => a.property.1.arrow)
  (fun x y e => (x.property.1.marked y.property.1).mpr e)

theorem injective : Function.Injective (@map G H D) := by
  intro x y
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y =>
      exact fun e => Quot.sound ((x.property.1.marked y.property.1).mp e)

theorem exact (x y : Family G H D) :
    Quot.mk marked x = Quot.mk marked y ↔ Scene.Simultaneous x.val y.val :=
  ⟨fun e => (x.property.1.marked y.property.1).mp (congrArg map e),fun e => Quot.sound (r:=marked) (a:=x) (b:=y) e⟩

def comparison (p : ∀ {a : Scene} {V : Arrow G H}, Arrow.Represents a V → D a) :
    Classes G H D ≃ Arrow G H :=
  Equiv.ofBijective map ⟨injective,by
    intro V
    obtain ⟨a,h⟩ := Arrow.represented V
    exact ⟨Quot.mk marked ⟨a,h.inSlab,p h⟩,Arrow.ext h.2.2.2⟩⟩

end Family

def genericClasses (G H : Oriented) :
    Family.Classes G H (fun _ => True) ≃ Arrow G H :=
  Family.comparison (fun _ => trivial)

end WebObject

end
end JFlat.Disk.Unbounded.Shell.Joint.Standard.Slab
