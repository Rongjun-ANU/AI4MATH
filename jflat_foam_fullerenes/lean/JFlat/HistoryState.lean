/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.EulerResults

/-! Compare arbitrary composite histories at their endpoints, without
aligning their sequences of sewing operations or their dot groupings.
For intrinsic colorings the endpoint alone transports the color test. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

variable {A B : Body V}

def Native (D : Body V) (c : Paint) (f : Components D.regular → ℕ) :=
  (∀ i, f i < 3) ∧ (∀ x ∈ D.support \ D.regular, ∀ k < 3, x ∈ nearColor f k) ∧
    ∀ e ∈ edges w, ∀ u, rim V e u → ∀ m : D.lid u ∈ D.regular, f (atom m) = hue c e

def LocalRule (D : Body V) :=
  ∀ c ∈ (enumerate w).toList, ∀ f, D.legal c f ↔ Native D c f

theorem local_carrier (T : Carrier V) : LocalRule T.body := by
  intro c _ f
  have eq : T.body.support \ T.body.regular = T.singular := by
    change T.support \ (T.support \ T.singular) = T.singular
    exact sdiff_sdiff_cancel_left T.inside
  rw [Native,eq]
  rfl

structure Endpoint (A B : Body V) where
  map : XYZ ≃ₜ XYZ
  charts : ∃ U, A.support ⊆ U ∧ Sweep.Charts map U
  support : map '' A.support = B.support
  regular : map '' A.regular = B.regular
  lid : ∀ u, map (A.lid u) = B.lid u

namespace Endpoint
variable (h : Endpoint A B)

theorem singular : h.map '' (A.support \ A.regular) = B.support \ B.regular := by
  rw [image_sdiff h.map.injective,h.support,h.regular]

def parts := transfer h.map.isEmbedding h.regular
def pull (f : Components B.regular → ℕ) := f ∘ h.parts

def dotted := (A.marks.map fun x => h.parts (atom x.property)).Perm
  (B.marks.map fun y => atom y.property)

theorem at_point {x : XYZ} (r : x ∈ A.regular) (s : h.map x ∈ B.regular)
    (f : Components B.regular → ℕ) : h.pull f (atom r) = f (atom s) :=
  congrArg f (transfer_at h.map.isEmbedding h.regular r s)

theorem mem {x : XYZ} : h.map x ∈ B.regular ↔ x ∈ A.regular := by
  rw [← h.regular,h.map.injective.mem_set_image]

theorem near (f : Components B.regular → ℕ) (k : ℕ) :
    h.map '' nearColor (h.pull f) k = nearColor f k := by
  rw [nearColor,nearColor,h.map.image_closure]
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨x,⟨r,l⟩,rfl⟩
    exact ⟨h.mem.mpr r,by rwa [← h.at_point r (h.mem.mpr r) f]⟩
  · rintro ⟨s,l⟩
    obtain ⟨x,rfl⟩ := h.map.surjective y
    exact ⟨x,⟨h.mem.mp s,by rwa [h.at_point _ s]⟩,rfl⟩

theorem retained (f : Components B.regular → ℕ) (k : ℕ) :
    h.map '' band (h.pull f) (· ≠ k) = band f (· ≠ k) := by
  let _ := A.finite
  let _ := B.finite
  rw [← closure_chosen,← closure_chosen,h.map.image_closure]
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨x,⟨r,l⟩,rfl⟩
    exact ⟨h.mem.mpr r,by rwa [← h.at_point r (h.mem.mpr r) f]⟩
  · rintro ⟨s,l⟩
    obtain ⟨x,rfl⟩ := h.map.surjective y
    exact ⟨x,⟨h.mem.mp s,by rwa [h.at_point _ s]⟩,rfl⟩

theorem local_legal (c : Paint) (f : Components B.regular → ℕ) :
    Native B c f ↔ Native A c (h.pull f) := by
  constructor
  · rintro ⟨l,s,d⟩
    refine ⟨fun _ => l _,fun x m k u => ?_,?_⟩
    · have t := s _ (h.singular ▸ mem_image_of_mem h.map m) k u
      rwa [← h.near,h.map.injective.mem_set_image] at t
    · intro e he u a v
      have r := h.mem.mpr v
      rw [h.at_point v r]
      have t : B.lid u ∈ B.regular := h.lid u ▸ r
      refine Eq.trans (congrArg f ?_) (d e he u a t)
      apply Subtype.ext
      simp only [atom]
      rw [h.lid]
  · rintro ⟨l,s,d⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨j,rfl⟩ := h.parts.surjective i
      exact l j
    · intro x m k u
      rw [← h.singular] at m
      obtain ⟨y,v,rfl⟩ := m
      rw [← h.near]
      exact mem_image_of_mem _ (s y v k u)
    · intro e he u a v
      have r : h.map (A.lid u) ∈ B.regular := by rwa [h.lid]
      have p := d e he u a (h.mem.mp r)
      rw [h.at_point _ r] at p
      exact (congrArg f (by apply Subtype.ext; simp only [atom]; rw [h.lid])).trans p

def respects := ∀ c ∈ (enumerate w).toList, ∀ f, B.legal c f ↔ A.legal c (h.pull f)

theorem transports (a : LocalRule A) (b : LocalRule B) : h.respects := by
  intro c m f
  rw [b c m,a c m,h.local_legal]

variable (d : h.dotted) (r : h.respects)

def relabel (r : h.respects) (c : Stack.Label w) : B.Color c.val ≃ A.Color c.val :=
  (Equiv.arrowCongr h.parts.symm (Equiv.refl ℕ)).subtypeEquiv (r c.val c.property)

include r in
theorem count (p : Correct A) (q : Correct B) (c : Stack.Label w)
    (f : B.Color c.val) (k : ℕ) (l : k < 3) :
    B.count _ f k = A.count _ (h.relabel r c f) k := by
  have y := p (h.relabel r c f) k l
  have z := q f k l
  obtain ⟨_,sub,charts⟩ := h.charts
  have m := charts.invariant y.1 ((A.contained _ k).trans sub)
  change Sweep.euler (h.map '' band (h.pull f.val) (· ≠ k)) = _ at m
  rw [h.retained] at m
  exact (Sweep.read z.2).symm.trans (m.trans (Sweep.read y.2))

include d r in
theorem colors (c : Stack.Label w) (f : B.Color c.val) :
    (B.marks.map fun x => f.val (atom x.property)).Perm
      (A.marks.map fun x => (h.relabel r c f).val (atom x.property)) := by
  have e := d.symm.map f.val
  rw [List.map_map,List.map_map] at e
  exact e

end Endpoint

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! Reindex the two sides of a closed stack by the same Tait label.
Compare individual dots after expansion, so regrouping their multiplicities
is allowed. No polynomiality is required for equality of the sums. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

variable {A B : Body V}

namespace Endpoint
variable (h : Endpoint A B) (r : h.respects) (d : h.dotted) (T : Body V)
  (aa : A.Traced) (bb : B.Traced) (t : T.Traced) (ok : Exhaust.Exact w (enumerate w).toList)

def pairs (r : h.respects) (T : Body V) : Stack.Pairing B T ≃ Stack.Pairing A T :=
  Equiv.sigmaCongrRight fun c => (h.relabel r c).prodCongr (Equiv.refl _)

def whole (r : h.respects) (T : Body V) (aa : A.Traced) (bb : B.Traced)
    (t : T.Traced) (ok : Exhaust.Exact w (enumerate w).toList) :
    Stack.Color B T ≃ Stack.Color A T :=
  (Stack.cutEquiv B T bb t ok).symm.trans ((h.pairs r T).trans (Stack.cutEquiv A T aa t ok))

theorem sites (T : Body V) (aa : A.Traced) (t : T.Traced)
    (ok : Exhaust.Exact w (enumerate w).toList) (F : Stack.Color A T) :
    let p := Stack.splitPair A T aa t ok F
    (Stack.close A T aa t ok).hues F =
      A.marks.map (fun x => p.2.1.val (atom x.property)) ++
      T.marks.map (fun x => p.2.2.val (atom x.property)) := by
  dsimp only
  rw [A.grouped,T.grouped]
  exact (Stack.sites_read A T aa t ok F).trans (List.flatMap_append)

include r d in
theorem rational (p : Correct A) (q : Correct B) :
    Sheet.KR.rational (Stack.close B T bb t ok) =
      Sheet.KR.rational (Stack.close A T aa t ok) := by
  apply Sheet.fraction_congr (h.whole r T aa bb t ok)
  intro f
  change Stack.Color B T at f
  let l := Stack.splitPair B T bb t ok f
  let g := h.whole r T aa bb t ok f
  have j : Stack.splitPair A T aa t ok g = h.pairs r T l :=
    (Stack.cutEquiv A T aa t ok).symm_apply_apply _
  have m (k : ℕ) (u : k < 3) :
      Stack.counts B T bb t ok f k = Stack.counts A T aa t ok g k := by
    unfold Stack.counts
    rw [j]
    change B.count _ l.2.1 k + T.count _ l.2.2 k - webEuler w (hue l.1.val) k =
      A.count _ (h.relabel r l.1 l.2.1) k + T.count _ l.2.2 k - webEuler w (hue l.1.val) k
    rw [h.count r p q l.1 _ k u]
  refine ⟨m _ (by decide),m _ (by decide),m _ (by decide),?_⟩
  change ((Stack.close B T bb t ok).hues f).Perm ((Stack.close A T aa t ok).hues g)
  rw [sites T bb t ok f,sites T aa t ok g]
  rw [j]
  exact (h.colors d r l.1 l.2.1).append_right _

end Endpoint

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic

/-! A comparison is allowed between unrelated assembly histories.
The statement in the radical quotient also covers histories with no
extensions. No comparison of their formal degrees is necessary. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Sewn
variable {a : Input} {G : Geometry a} {D : Body V} {C : Class}

variable {A B : Body V}

theorem local_mark (h : LocalRule D) (R : Body.Track D) : LocalRule R.add := h

def Endpoint.ofCarrier {R T : Carrier V} (e : Change R T) : Endpoint R.body T.body :=
  ⟨e.map,e.charts,e.support,e.regular,e.lid⟩

theorem Endpoint.ofCarrier_respects {R T : Carrier V} (e : Change R T) :
    (Endpoint.ofCarrier e).respects :=
  (Endpoint.ofCarrier e).transports (local_carrier _) (local_carrier _)

theorem realized_count (g : Realized G) (l : Corners a) (u : ExactCuts G)
    (h : Registered (G.sources (start C)) D) : Correct D :=
  correct g l u PageCount.disk_euler h

variable {b : Bool} (m : (w,b) ∈ Disk.marked)
  (g : Realized G) (l : Corners a) (u : ExactCuts G)
  {X Y : (family G C V m).Generator} (h : Endpoint X.val Y.val)

include g l u in
theorem same_fraction (d : h.dotted) (r : h.respects) (Z : (family G C V m).Generator) :
    Sheet.KR.rational ((family G C V m).sheet X Z) =
    Sheet.KR.rational ((family G C V m).sheet Y Z) :=
  (h.rational r d Z.val (Registered.properties X.property).1 (Registered.properties Y.property).1
    (Registered.properties Z.property).1 (Exhaust.all_eight m)
    (realized_count g l u X.property) (realized_count g l u Y.property)).symm

include g l u in
theorem same_ordinary (d : h.dotted) (r : h.respects) (Z : (family G C V m).Generator) :
    ((family G C V m).sheet X Z).ordinary = ((family G C V m).sheet Y Z).ordinary :=
  Sheet.scalar_congr (same_fraction m g l u h d r Z)

variable (i : InputAt (family G C V m)) (P : Points.Expansion (family G C V m))

include g l u i in
theorem same_state (d : h.dotted) (r : h.respects)
    (J : Identification (StateDegree.ofLaw P.law)) :
    J.quotient.classOf (J.quotient.gen (Quot.mk J.step X)) =
      J.quotient.classOf (J.quotient.gen (Quot.mk J.step Y)) := by
  rw [J.quotient.class_eq]
  intro z
  erw [J.quotient.close_gen,J.quotient.close_gen]
  change Quot J.step at z
  induction z using Quot.inductionOn with
  | _ Z =>
    change P.law.boundary.closed X Z = P.law.boundary.closed Y Z
    erw [pair m g l i P,pair m g l i P]
    exact same_ordinary m g l u h d r Z

include g l u i in
theorem local_state (d : h.dotted) (s : LocalRule X.val) (t : LocalRule Y.val)
    (J : Identification (StateDegree.ofLaw P.law)) :
    J.quotient.classOf (J.quotient.gen (Quot.mk J.step X)) =
      J.quotient.classOf (J.quotient.gen (Quot.mk J.step Y)) :=
  same_state m g l u h i P d (h.transports s t) J

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
