/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IntrinsicBody

/-! The endpoint of a PL motion can have its own affine domains.
They need not refine any cells of the foam. Dots can move in their
facets and the list of dots can be permuted. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

structure Change (A B : Carrier V) where
  map : XYZ ≃ₜ XYZ
  charts : ∃ U, A.support ⊆ U ∧ Sweep.Charts map U
  support : map '' A.support = B.support
  singular : map '' A.singular = B.singular
  lid : ∀ u, map (PL.atLevel u (A.level + 1)) = PL.atLevel u (B.level + 1)

namespace Change
variable {A B : Carrier V} (h : Change A B)

theorem regular : h.map '' A.regular = B.regular := by
  rw [Carrier.regular,Carrier.regular,image_sdiff h.map.injective,h.support,h.singular]

def parts := transfer h.map.isEmbedding h.regular
def pull (f : Components B.regular → ℕ) := f ∘ h.parts

def dotted := (A.dots.map fun x => h.parts (atom x.property)).Perm
  (B.dots.map fun y => atom y.property)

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

theorem legal (c : Paint) (f : Components B.regular → ℕ) :
    B.Legal c f ↔ A.Legal c (h.pull f) := by
  constructor
  · rintro ⟨l,s,d⟩
    refine ⟨fun _ => l _,fun x m k u => ?_,?_⟩
    · have t := s _ (h.singular ▸ mem_image_of_mem h.map m) k u
      rwa [← h.near,h.map.injective.mem_set_image] at t
    · intro e he u a v
      have r := h.mem.mpr v
      rw [h.at_point v r]
      have t : PL.atLevel u (B.level + 1) ∈ B.regular := h.lid u ▸ r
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
      have r : h.map (PL.atLevel u (A.level + 1)) ∈ B.regular := by rwa [h.lid]
      have p := d e he u a (h.mem.mp r)
      rw [h.at_point _ r] at p
      exact (congrArg f (by apply Subtype.ext; simp only [atom]; rw [h.lid])).trans p

def reindex (c : Paint) : B.body.Color c ≃ A.body.Color c :=
  (Equiv.arrowCongr h.parts.symm (Equiv.refl ℕ)).subtypeEquiv (h.legal c)

theorem degree (d : h.dotted) : A.degree = B.degree := by
  obtain ⟨_,sub,charts⟩ := h.charts
  have p := charts.invariant (Sweep.covered A.poly) sub
  have q := charts.invariant (Sweep.covered A.graph.poly) (A.inside.trans sub)
  rw [h.support] at p
  rw [h.singular] at q
  have e := d.length_eq
  simp only [List.length_map] at e
  rw [Carrier.degree,Carrier.degree,e,p,q]

theorem count (c : Paint) (f : B.body.Color c) (k : ℕ) :
    B.body.count c f k = A.body.count c (h.reindex c f) k := by
  obtain ⟨_,sub,charts⟩ := h.charts
  let _ := A.finite
  have b := band_inside (h.pull f.val) k sdiff_subset (PL.Cone.uniform A.poly 0).1.isClosed
  have m := charts.invariant (Sweep.retained A.poly A.graph (h.pull f.val) k) (b.trans sub)
  erw [h.retained] at m
  exact m

def relabel (d : h.dotted) : Relabel B.body A.body where
  colors := h.reindex
  keeps c f := by
    refine ⟨h.count _ f 0,h.count _ f 1,h.count _ f 2,?_⟩
    have e := d.symm.map fun i => (f.val i,(1:ℕ))
    erw [List.map_map,List.map_map] at e
    exact e

theorem pairing (d : h.dotted) (k : AtRim V) (T : Body V) (p : T.Traced)
    {b : Bool} (m : (w,b) ∈ Disk.marked) :
    (Stack.close A.body T (A.trace k) p k.2.2).ordinary =
      (Stack.close B.body T (B.trace k) p k.2.2).ordinary :=
  (Sheet.scalar_congr ((h.relabel d).rational T (B.trace k) (A.trace k) p k.2.2
    (edge_twice m))).symm

end Change

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
