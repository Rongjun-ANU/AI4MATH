import Toroidal.FaceOccurrences

namespace Toroidal.DevelopedFaceInterior
open Dir TorusCover FlatHexagons EmbeddedHoneycomb HoneycombEuler PhysicalTiles PhysicalCellPaths
open PlanarComplement RegionDevelopment RegionRows DevelopedHeights OriginalRegions FaceClosures
open FaceOccurrences Topology Set
noncomputable section
variable {a b : ℤ} [Fintype (X a b)] (c : Labels a b) (P : X a b → Grid)
variable (lifted : ∀ x, project a b (P x)=x)
variable (across : ∀ e : RegionEuler.Mesh.Omitted (keep c), P ((mesh a b).left e)-P ((mesh a b).right e)=delta e.val.2)

private theorem to_patch (r : Region c) {p} (h : p∈domain c P r) : p∈patch P := by
  obtain ⟨z,hz⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨project a b z.val,z.property.1.symm ▸ hz⟩

private theorem interior_incidence (r : Region c) {p : Plane} (hp : p∈interior (domain c P r)) (z : Grid)
    (hz : p∈hex z) : z∈centers c P r := by
  obtain ⟨q,hd,inside⟩ := mem_closure_iff.mp (closure_inner hz) _ isOpen_interior hp
  obtain ⟨w,hw⟩ := mem_iUnion.mp (show q∈domain c P r from interior_subset hd)
  exact (interior_disjoint z w.val inside hw).symm ▸ w.property

private theorem compact_face (r : Region c) : IsCompact (domain c P r) := by
  let : Finite (centers c P r) := Set.finite_coe_iff.mp ((finite_range P).subset (fun z h => ⟨project a b z,h.1⟩))
  exact isCompact_iUnion fun z => compact_hex z.val

include lifted across in
/-- The developed interior projects homeomorphically onto the physical open
face, and the planar frontier consists exactly of the lifts of the changed
support incident to the face. -/
theorem stratum (r : Region c)
    (row : ∀ z d, z∈centers c P r → neighborCenter z d∈centers c P r → c (project a b (anchor z d)) d=d) :
    (∃ H : ↥(interior (domain c P r)) ≃ₜ ↥(regionOpen c r), ∀ p, (H p).val=Q a b p.val) ∧
      frontier (domain c P r)=domain c P r ∩ (Q a b) ⁻¹' support c := by
  obtain ⟨s,emb,patches,right,back⟩ := section_of_development c P lifted across
  let V := (label c) ⁻¹' {r}
  let g (x : V) := s x.val
  have op : IsOpenEmbedding g := emb.comp (clopen_label c r).isOpen.isOpenEmbedding_subtypeVal
  have safeFace {p : Plane} (h : p∈domain c P r) (safe : Q a b p∉support c) :
      label c ⟨Q a b p,safe⟩=r := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp h
    exact (label_spec c ⟨Q a b p,safe⟩ (show Q a b p∈tileImage (project a b z.val) by
      rw [placed]; exact ⟨p,hz,rfl⟩)).trans z.property.2
  have rangeSub : range g⊆domain c P r := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (patches (mem_range_self x.val))
    have incident : x.val.val∈tileImage i := by
      rw [←lifted i,placed]; exact ⟨s x.val,hi,right x.val⟩
    have reg : region c i=r := (label_spec c x.val incident).symm.trans x.property
    have center : P i∈centers c P r := by constructor <;> rw [lifted]; exact reg
    exact mem_iUnion.mpr ⟨⟨P i,center⟩,hi⟩
  have avoid {p : Plane} (h : p∈interior (domain c P r)) : Q a b p∉support c := by
    intro hit; obtain ⟨w,d,t,eq,active⟩ := on_changed hit
    obtain ⟨hw,hn⟩ := side_tiles w d t
    rw [←eq] at hw hn
    exact active (row w d (interior_incidence c P r h w hw) (interior_incidence c P r h _ hn))
  have stratumEq {p : Plane} : p∈interior (domain c P r) ↔ p∈domain c P r ∧ Q a b p∉support c := by
    refine ⟨fun h => ⟨interior_subset h,avoid h⟩,?_⟩
    rintro ⟨h,safe⟩
    have eq := back p (to_patch c P r h) safe
    have hRange : p∈range g := ⟨⟨⟨Q a b p,safe⟩,safeFace h safe⟩,eq⟩
    exact (interior_maximal rangeSub op.isOpen_range) hRange
  have image : range g=interior (domain c P r) := by
    apply Subset.antisymm (interior_maximal rangeSub op.isOpen_range)
    intro p hp; have safe := avoid hp
    exact ⟨⟨⟨Q a b p,safe⟩,safeFace (interior_subset hp) safe⟩,back p (to_patch c P r (interior_subset hp)) safe⟩
  let U := op.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr image)
  let H : V ≃ₜ ↥(regionOpen c r) :=
    { toFun x := ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
      invFun x := ⟨⟨x.val,by obtain ⟨w,_,eq⟩ := x.property; exact eq ▸ w.property⟩,
        by obtain ⟨w,hw,eq⟩ := x.property; simpa only [←eq] using hw⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨⟨U.symm.trans H,?_⟩,?_⟩
  · intro p; obtain ⟨v,rfl⟩ := U.surjective p
    change (H (U.symm (U v))).val=Q a b (g v); rw [U.symm_apply_apply]; exact (right v.val).symm
  · ext p; rw [frontier,(compact_face c P r).isClosed.closure_eq]
    change (p∈domain c P r ∧ p∉interior (domain c P r)) ↔ p∈domain c P r ∧ Q a b p∈support c
    rw [stratumEq]; tauto

/-- Simultaneous interior and boundary conclusions under the hypotheses of
Lemma 4.1. -/
theorem physical_face_strata (hc : Proper c) (cop : IsCoprime a b) (pos : 0<nBranch c) :
    ∃ P : X a b → Grid, ∀ r : Region c,
      (∃ H : ↥(interior (domain c P r)) ≃ₜ ↥(regionOpen c r), ∀ p, (H p).val=Q a b p.val) ∧
      frontier (domain c P r)=domain c P r ∩ (Q a b) ⁻¹' support c := by
  obtain ⟨P,hP,along,rows⟩ := row_convex c hc cop pos
  refine ⟨P,fun r => stratum c P hP along r ?_⟩
  intro z d h₁ h₂
  have one : advance d z 1=neighborCenter z d := by rw [show 1=0+1 by rfl,advance_succ]; simp [advance]
  simpa only [advance,Nat.cast_zero,zero_zsmul,add_zero] using (rows r z d 1 h₁ (one.symm ▸ h₂)).2 0 (by decide)

end
end Toroidal.DevelopedFaceInterior
