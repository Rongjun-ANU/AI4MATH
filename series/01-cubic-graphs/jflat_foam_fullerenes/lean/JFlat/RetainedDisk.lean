/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RetainedCut

/-! Under collar collapse, a retained disk surface maps exactly to the
closed projected pages of the two surviving pigments. -/
namespace JFlat.Disk.Spherical.Fixed.Aligned
noncomputable section
open Set Topology Rays Radial Roots Ordinary
variable {w : Web} {p : Path} {A : Atlas w p} (h : Aligned A) (V : View w)
  (b : Bordered A) (ds : List ℕ) {c : Paint} (F : (h.body V b ds).Color c) (k : ℕ)

def keepPages (f : ℕ → ℕ) (k : ℕ) :=
  ⋃ i : {i : Page A.grid // f i.val ≠ k}, (h.common.belowPlane V).pt ''
    {x : h.common.spatial.surface.Dom | x.val ∈ Radial.Closed (coords A) (face i.val)}

theorem closed_pages (f : ℕ → ℕ) : IsClosed (h.keepPages V f k) := by
  apply isClosed_iUnion_of_finite
  intro i
  apply (h.common.belowPlane V).embedded.isClosedMap
  exact (compact _ _).isClosed.preimage continuous_subtype_val

theorem dense {i : Page A.grid} {x : h.common.spatial.surface.Dom}
    (m : x.val ∈ Radial.Closed (coords A) (face i)) :
    x ∈ closure {z : h.common.spatial.surface.Dom |
      Part (coords A) i (h.common.spatial.surface.pt z)} := by
  let S := {z : h.common.spatial.surface.Dom | Part (coords A) i (h.common.spatial.surface.pt z)}
  let f := Radial.mix x.val (center (face i))
  have cont : Continuous f := by
    apply continuous_pi
    intro j
    unfold f Radial.mix
    fun_prop
  have cl : IsClosed (Subtype.val '' closure S) :=
    (Spatial.domain_compact (coords A) A.grid).isClosed.isClosedMap_subtype_val _ isClosed_closure
  have s : f '' Ioc 0 1 ⊆ Subtype.val '' closure S := by
    rintro _ ⟨t,⟨l,r⟩,rfl⟩
    have m' := internal m (central (h.common.spatial.admissible i)) l r
    exact ⟨⟨f t,mem_iUnion.mpr ⟨i,m'.1⟩⟩,subset_closure ⟨_,rfl,Or.inl m'⟩,rfl⟩
  have z : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by rw [closure_Ioc zero_ne_one]; simp
  have e : f 0 = x.val := by ext; simp [f,Radial.mix]
  have w := closure_minimal s cl (image_closure_subset_closure_image cont ⟨0,z,e⟩)
  obtain ⟨y,hy,e⟩ := w
  exact (Subtype.ext e : y = x) ▸ hy

theorem retained_pages :
    Crush.squash (h.common.baseHeight V) '' (h.body V b ds).retained F k =
      h.keepPages V F.property.1.choose k := by
  let D := h.body V b ds
  let _ := D.finite
  let g := Crush.squash (h.common.baseHeight V)
  have cont : Continuous g := Crush.continuous _
  have cl : IsClosed (g '' D.retained F k) :=
    ((D.compact.of_isClosed_subset (D.retained_closed F k) (D.contained F k)).image cont).isClosed
  apply Subset.antisymm
  · rw [Body.retained,← closure_chosen]
    apply (image_closure_subset_closure_image cont).trans
    refine closure_minimal ?_ (h.closed_pages V k _)
    rintro _ ⟨y,⟨hy,n⟩,rfl⟩
    obtain ⟨x,m,t⟩ := (show g y ∈ h.common.faceRegion V from hy.2)
    obtain ⟨i,v⟩ := (show h.common.spatial.surface.pt x ∈ regular (coords A) A.grid from m)
    have q := (F.property.1.choose_spec.2 i x v).2 ⟨y,hy⟩ t.symm
    obtain ⟨z,hz,e⟩ := contained v
    have u : z = x.val := h.common.spatial.restricted (mem_iUnion.mpr ⟨i,hz⟩) x.property e
    exact mem_iUnion.mpr ⟨⟨i,by rwa [q]⟩,x,show x.val ∈ _ from u ▸ hz,t⟩
  · intro y hy
    obtain ⟨⟨i,n⟩,x,m,rfl⟩ := mem_iUnion.mp hy
    refine closure_minimal ?_ (cl.preimage (h.common.belowPlane V).cont) (h.dense (i:=i) m)
    intro z v
    obtain ⟨⟨u,e⟩,r⟩ := F.property.1.choose_spec.2 i z v
    have ne : F.val (atom u.property) ≠ k := fun q => n ((r u e).trans q)
    exact ⟨_,mem_iUnion.mpr ⟨⟨_,ne⟩,subset_closure (mem_connectedComponentIn u.property)⟩,e⟩

end
end JFlat.Disk.Spherical.Fixed.Aligned
