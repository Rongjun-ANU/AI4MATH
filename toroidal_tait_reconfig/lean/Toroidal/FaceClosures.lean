import Toroidal.OriginalDisks

namespace Toroidal.FaceClosures
open Dir EmbeddedHoneycomb TorusCover FlatHexagons PhysicalTiles PhysicalCellPaths
open PlanarComplement OriginalRegions HoneycombEuler Topology Set
noncomputable section
variable {a b : ℤ} [Finite (X a b)]

def regionOpen (c : Labels a b) (r : Region c) : Set (Realization (lattice a b)) :=
  Subtype.val '' ((label c) ⁻¹' {r})

theorem actual_component (c : Labels a b) (p : ↥((support c)ᶜ)) :
    regionOpen c (label c p) = connectedComponentIn (support c)ᶜ p.val := by
  ext y; constructor
  · rintro ⟨q,h,rfl⟩
    exact (same_component_iff c p q).2 h
  · intro h
    exact ⟨⟨y,connectedComponentIn_subset _ _ h⟩,(same_component_iff c p _).1 h,rfl⟩

private theorem every_region (c : Labels a b) (r : Region c) : ∃ p : ↥((support c)ᶜ), label c p=r := by
  induction r using Quot.inductionOn with
  | _ x =>
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    have ins : integerGrid z ∈ PhysicalCellPaths.inner z := by simp [PhysicalCellPaths.inner,integerGrid]
    let p : ↥((support c)ᶜ) := ⟨Q a b (integerGrid z),inner_safe c ins⟩
    exact ⟨p,label_spec c p (show p.val∈tileImage (project a b z) by
      rw [placed]; exact ⟨integerGrid z,by simp [hex,integerGrid],rfl⟩)⟩

/-- Actual open components as subsets of the original topological torus. -/
abbrev Face (c : Labels a b) := {s : Set (Realization (lattice a b)) //
    ∃ p : ↥((support c)ᶜ), s=connectedComponentIn (support c)ᶜ p.val}

def components (c : Labels a b) : Region c ≃ Face c := by
  let g (r : Region c) : Face c := ⟨regionOpen c r,by
    obtain ⟨p,rfl⟩ := every_region c r; exact ⟨p,actual_component c p⟩⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro r t h
    obtain ⟨p,hp⟩ := every_region c r
    have mem : p.val∈(g r).val := ⟨p,hp,rfl⟩
    rw [h] at mem
    obtain ⟨q,hq,eq⟩ := mem
    have same : q=p := Subtype.ext eq
    exact hp.symm.trans (same ▸ hq)
  · rintro ⟨_,p,rfl⟩; exact ⟨label c p,Subtype.ext (actual_component c p)⟩

theorem closure_inner {z : Grid} {p : Plane} (hp : p∈hex z) : p∈closure (inner z) := by
  let f (t : ℝ) := integerGrid z+t • (p-integerGrid z)
  have maps : MapsTo f (Ico 0 1) (inner z) :=
    fun t ht => innerPath hp ⟨t,ht.1,ht.2.le⟩ ht.2
  have cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have atOne : (1:ℝ)∈closure (Ico (0:ℝ) 1) := by rw [closure_Ico (by norm_num : (0:ℝ)≠1)]; norm_num
  simpa [f] using maps.closure cont atOne

/-- The closure of a particular physical face is exactly the union of its
closed original hexagons, with all boundary identifications in the torus retained. -/
theorem closure_face (c : Labels a b) (r : Region c) :
    closure (regionOpen c r) = ⋃ x : {x : X a b // region c x=r}, tileImage x.val := by
  let : T1Space (Realization (lattice a b)) := QuotientAddGroup.t1Space_iff.mpr
    (grid_embedding.isClosedMap _ (isClosed_discrete _))
  apply subset_antisymm
  · apply closure_minimal _ ((isCompact_iUnion (fun _ => (compact_hex _).image QuotientAddGroup.continuous_mk)).isClosed)
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨_,hit⟩ := covers ((QuotientAddGroup.mk'_surjective _ p.val).choose)
    rename_i z
    have eq := (QuotientAddGroup.mk'_surjective ((lattice a b).map integerGrid) p.val).choose_spec
    have placed' : p.val∈tileImage (project a b z) := placed z ▸ ⟨_,hit,eq⟩
    exact Set.mem_iUnion.mpr ⟨⟨_,(label_spec c p placed').symm.trans hp⟩,placed'⟩
  · intro y hy
    obtain ⟨⟨x,hx⟩,hit⟩ := mem_iUnion.mp hy
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    rw [placed] at hit
    obtain ⟨p,hp,rfl⟩ := hit
    have maps : MapsTo (Q a b) (inner z) (regionOpen c r) := by
      intro t ht
      let v : ↥((support c)ᶜ) := ⟨Q a b t,inner_safe c ht⟩
      refine ⟨v,(label_spec c v ?_).trans hx,rfl⟩
      rw [placed]; exact ⟨t,⟨ht.1.le,ht.2.1.le,ht.2.2.le⟩,rfl⟩
    exact maps.closure QuotientAddGroup.continuous_mk (closure_inner hp)

theorem frontier_face (c : Labels a b) (r : Region c) :
    frontier (regionOpen c r) = closure (regionOpen c r) ∩ support c := by
  let : T1Space (Realization (lattice a b)) := QuotientAddGroup.t1Space_iff.mpr
    (grid_embedding.isClosedMap _ (isClosed_discrete _))
  have oc : IsOpen ((support c)ᶜ) := (compact_support c).isClosed.isOpen_compl
  have op : IsOpen (regionOpen c r) := oc.isOpenEmbedding_subtypeVal.isOpenMap _ (clopen_label c r).isOpen
  rw [frontier,show interior (regionOpen c r)=regionOpen c r from op.interior_eq]
  ext p; constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩; by_contra outside
    rw [closure_face] at h
    obtain ⟨x,hx⟩ := mem_iUnion.mp h
    let q : ↥((support c)ᶜ) := ⟨p,outside⟩
    exact k ⟨q,(label_spec c q hx).trans x.property,rfl⟩
  · rintro ⟨h,k⟩
    exact ⟨h,fun ⟨q,_,eq⟩ => q.property (eq ▸ k)⟩

theorem six_sided_disks [Fintype (X a b)] (c : Labels a b) (hc : Proper c)
    (cop : IsCoprime a b) (pos : 0<nBranch c) :
    ∃ e : Rays.Boundary c hc ≃ Face c, (∀ t, (e t).val = regionOpen c (FaceCorners.regionOfBoundary c hc t)) ∧
      Nat.card (Face c)=Nat.card (Rays.BranchOn c false) ∧ DiskComplement c ∧
      ∀ dart, (Rays.face c hc)^[6] dart=dart := by
  obtain ⟨bij,num,_,six⟩ := HexagonalFaces.hexagons c hc cop pos
  let e := (Equiv.ofBijective _ bij).trans (components c)
  exact ⟨e,fun _ => rfl,(Nat.card_congr e).symm.trans num,OriginalDisks.physical_disks c hc cop pos,six⟩

end
end Toroidal.FaceClosures
