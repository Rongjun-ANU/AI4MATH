/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.ComponentCover

/-! A continuous map from a compact carrier with connected fibers
induces a bijection on connected components over every subset of
the target. Regular loci need not be closed. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {s : Set X} {t : Set Y} {f : X → Y}

structure Collapse (s : Set X) (f : X → Y) (t : Set Y) : Prop where
  compact : IsCompact s
  cont : Continuous f
  onto : f '' s = t
  fiber : ∀ y ∈ t, IsPreconnected (s ∩ f ⁻¹' {y})

namespace Collapse
variable (P : Collapse s f t) {u : Set Y}

include P in
theorem lift_connected (sub : u ⊆ t) (h : IsPreconnected u) :
    IsPreconnected (s ∩ f ⁻¹' u) := by
  refine isPreconnected_closed_iff.mpr ?_
  intro a b ha hb cover left right
  have closed (c : Set X) (hc : IsClosed c) : IsClosed (f '' (s ∩ c)) :=
    ((P.compact.inter_right hc).image P.cont).isClosed
  have v : u ⊆ f '' (s ∩ a) ∪ f '' (s ∩ b) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := P.onto.symm.subset (sub hy)
    rcases cover ⟨hx,hy⟩ with k|k
    · exact Or.inl ⟨x,⟨hx,k⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hx,k⟩,rfl⟩
  obtain ⟨l,⟨ls,lu⟩,la⟩ := left
  obtain ⟨r,⟨rs,ru⟩,rb⟩ := right
  obtain ⟨y,hy,⟨x,⟨hx,xa⟩,e⟩,z,⟨hz,zb⟩,d⟩ :=
    isPreconnected_closed_iff.mp h _ _ (closed a ha) (closed b hb) v
      ⟨f l,lu,l,⟨ls,la⟩,rfl⟩ ⟨f r,ru,r,⟨rs,rb⟩,rfl⟩
  have inc : s ∩ f ⁻¹' ({y} : Set Y) ⊆ s ∩ f ⁻¹' u :=
    inter_subset_inter_right _ (preimage_mono (singleton_subset_iff.mpr hy))
  obtain ⟨w,hw,k⟩ := isPreconnected_closed_iff.mp (P.fiber _ (sub hy)) a b ha hb
    (inc.trans cover) ⟨x,⟨hx,e⟩,xa⟩ ⟨z,⟨hz,d⟩,zb⟩
  exact ⟨w,inc hw,k⟩

include P in
theorem component (sub : u ⊆ t) {x : X} (hx : x ∈ s ∩ f ⁻¹' u) :
    connectedComponentIn (s ∩ f ⁻¹' u) x = s ∩ f ⁻¹' connectedComponentIn u (f x) := by
  have k : connectedComponentIn u (f x) ⊆ u := connectedComponentIn_subset _ _
  refine Subset.antisymm ?_ ((P.lift_connected (k.trans sub)
    isPreconnected_connectedComponentIn).subset_connectedComponentIn
      ⟨hx.1,mem_connectedComponentIn hx.2⟩ (inter_subset_inter_right _ (preimage_mono k)))
  have q := P.cont.continuousOn.image_connectedComponentIn_subset hx
  intro y hy
  refine ⟨(connectedComponentIn_subset _ _ hy).1,?_⟩
  have i : f '' (s ∩ f ⁻¹' u) ⊆ u :=
    fun _ ⟨_,a,e⟩ => e ▸ a.2
  exact connectedComponentIn_mono _ i (q (mem_image_of_mem f hy))

def expand (sub : u ⊆ t) (C : Components u) : Components (s ∩ f ⁻¹' u) :=
  ⟨s ∩ f ⁻¹' C.val,by
    obtain ⟨y,hy,h⟩ := C.property
    obtain ⟨x,hx,rfl⟩ := P.onto.symm.subset (sub hy)
    exact ⟨x,⟨hx,hy⟩,(P.component sub ⟨hx,hy⟩).trans (by rw [h])⟩⟩

include P in
theorem restore (sub : u ⊆ t) (C : Components u) :
    f '' (P.expand sub C).val = C.val := by
  have k : C.val ⊆ u := by
    obtain ⟨_,_,e⟩ := C.property
    rw [← e]
    exact connectedComponentIn_subset _ _
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  · intro hy
    obtain ⟨x,hx,rfl⟩ := P.onto.symm.subset (sub (k hy))
    exact ⟨x,⟨hx,hy⟩,rfl⟩

def components (sub : u ⊆ t) : Components u ≃ Components (s ∩ f ⁻¹' u) :=
  Equiv.ofBijective (P.expand sub) (by
    constructor
    · intro C D e
      apply Subtype.ext
      rw [← P.restore sub C,e,P.restore]
    · rintro ⟨_,x,hx,rfl⟩
      exact ⟨atom hx.2,Subtype.ext (P.component sub hx).symm⟩)

theorem at_point (sub : u ⊆ t) {x : X} (hx : x ∈ s ∩ f ⁻¹' u) :
    P.components sub (atom hx.2) = atom hx := Subtype.ext (P.component sub hx).symm

end Collapse
end
end JFlat.Disk.Spherical.Fixed
