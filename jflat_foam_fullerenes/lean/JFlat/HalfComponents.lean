/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Glued

/-! Transport actual components under each of the two embeddings.
Use the complement of the image of the closed triple sides. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial Radial.Spatial

abbrev Components {X : Type} [TopologicalSpace X] (s : Set X) :=
  {C : Set X // ∃ x ∈ s, connectedComponentIn s x = C}

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → Y} {s : Set X} {t : Set Y} {x : X}

theorem component_image (hf : IsEmbedding f) (e : f '' s = t) (hx : x ∈ s) :
    f '' connectedComponentIn s x = connectedComponentIn t (f x) := by
  subst t
  apply Subset.antisymm (hf.continuous.continuousOn.image_connectedComponentIn_subset hx)
  let C := connectedComponentIn (f '' s) (f x)
  have u : C ⊆ f '' s := connectedComponentIn_subset _ _
  have v : C ⊆ range f := u.trans (image_subset_range _ _)
  have h : IsPreconnected (f ⁻¹' C) := by
    rw [← hf.isInducing.isPreconnected_image,image_preimage_eq_of_subset v]
    exact isPreconnected_connectedComponentIn
  have k : f ⁻¹' C ⊆ s := (preimage_mono u).trans (by rw [preimage_image_eq _ hf.injective])
  have g : x ∈ f ⁻¹' C := mem_connectedComponentIn (mem_image_of_mem f hx)
  exact (image_preimage_eq_of_subset v).symm.subset.trans
    (image_mono (h.subset_connectedComponentIn g k))

def send (hf : IsEmbedding f) (e : f '' s = t) (C : Components s) : Components t :=
  ⟨f '' C.val,by
    obtain ⟨x,hx,k⟩ := C.property
    exact ⟨f x,e ▸ mem_image_of_mem f hx,(component_image hf e hx).symm.trans (by rw [k])⟩⟩

def transfer (hf : IsEmbedding f) (e : f '' s = t) : Components s ≃ Components t :=
  Equiv.ofBijective (send hf e) (by
    constructor
    · intro C D k
      apply Subtype.ext
      have m : f '' C.val = f '' D.val := congrArg Subtype.val k
      exact (Set.image_injective.mpr hf.injective) m
    · rintro ⟨_,y,hy,rfl⟩
      rw [← e] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      exact ⟨⟨_,x,hx,rfl⟩,Subtype.ext (component_image hf e hx)⟩)

theorem transfer_at (hf : IsEmbedding f) (e : f '' s = t) (hx : x ∈ s)
    (hy : f x ∈ t) :
    transfer hf e ⟨_,x,hx,rfl⟩ = ⟨_,f x,hy,rfl⟩ := Subtype.ext (component_image hf e hx)

end

namespace Common
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : Nat}
  (H : Common w a ts d s n)

def smooth := H.spatial.surface.pt ⁻¹' regular a d

def seamsAt (o : Bool) :=
  (H.half o).pt '' (H.spatial.surface.pt ⁻¹' singular a d)

def regularAt (o : Bool) := range (H.half o).pt \ H.seamsAt o

theorem smooth_image : H.spatial.surface.pt '' H.smooth = regular a d := by
  apply image_preimage_eq_of_subset
  rw [H.spatial.image]
  exact regular_subset

theorem regular_image (o : Bool) :
    (H.half o).pt '' H.smooth = H.regularAt o := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x,rfl⟩,?_⟩
    rintro ⟨z,hz,e⟩
    have k : z = x := (H.half o).inj e
    subst z
    change H.spatial.surface.pt x ∈ regular a d at hx
    rw [H.spatial.complement] at hx
    exact hx.2 hz
  · rintro ⟨⟨x,rfl⟩,k⟩
    refine ⟨x,?_,rfl⟩
    change H.spatial.surface.pt x ∈ regular a d
    rw [H.spatial.complement,← H.spatial.image]
    exact ⟨⟨x,rfl⟩,fun u => k ⟨x,u,rfl⟩⟩

def carry (o : Bool) : Facets a d ≃ Components (H.regularAt o) :=
  (transfer H.spatial.surface.embedded.isEmbedding H.smooth_image).symm.trans
    (transfer (H.half o).embedded.isEmbedding (H.regular_image o))

theorem carry_at (o : Bool) (x : H.spatial.surface.Dom)
    (hx : H.spatial.surface.pt x ∈ regular a d) :
    (H.carry o ⟨_,H.spatial.surface.pt x,hx,rfl⟩).val =
      connectedComponentIn (H.regularAt o) ((H.half o).pt x) := by
  have m : x ∈ H.smooth := hx
  have u := transfer_at H.spatial.surface.embedded.isEmbedding H.smooth_image m hx
  simp only [carry,Equiv.trans_apply,← u,Equiv.symm_apply_apply]
  exact component_image (H.half o).embedded.isEmbedding (H.regular_image o) m

end Common
end
end JFlat.Disk.Spherical.Fixed
