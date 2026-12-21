import HomologicalSnark.SurfaceSphere
import HomologicalSnark.FaceFrontiers

/-! Independent singular two-classes in the quotient by a cellularly embedded graph.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory AlgebraicTopology Topology Set Filter
open scoped OnePoint

namespace HomologicalSnark.Singular.EmbeddingFaces

/-- This is the target of the quotient map `collapseGraph`, indexed by the
actual components of the complement. The construction also works for an
infinite family of planes. -/
abbrev CompactifiedFaces (J : Type) := OnePoint (Σ _ : J, Plane)

private instance {J : Type} : WeaklyLocallyCompactSpace (Σ _ : J, Plane) where
  exists_compact_mem_nhds := by
    rintro ⟨i,x⟩
    obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
    exact ⟨Sigma.mk i '' K,hK.image continuous_sigmaMk,isOpenMap_sigmaMk.image_mem_nhds hx⟩

private def component {J : Type} (i : J) (p : Plane) : CompactifiedFaces J :=
  ((⟨i,p⟩ : Σ _ : J, Plane) : CompactifiedFaces J)

private theorem component_open {J : Type} (i : J) : IsOpenEmbedding (component i) :=
  OnePoint.isOpenEmbedding_coe.comp IsOpenEmbedding.sigmaMk

private noncomputable def includeSphere {J : Type} (i : J) :
    TopCat.of (OnePoint Plane) ⟶ TopCat.of (CompactifiedFaces J) :=
  TopCat.ofHom ⟨OnePoint.map (Sigma.mk (β := fun _ : J => Plane) i),
    OnePoint.continuous_map continuous_sigmaMk (by
      simpa only [coclosedCompact_eq_cocompact] using
        (show IsClosedEmbedding (Sigma.mk (β := fun _ : J => Plane) i) from
          IsClosedEmbedding.sigmaMk).tendsto_cocompact)⟩

private noncomputable def pinch {J : Type} (i : J) :
    TopCat.of (CompactifiedFaces J) ⟶ TopCat.of (OnePoint Plane) :=
  let e := (component_open i).isEmbedding.toHomeomorph.symm.onePointCongr
  TopCat.ofHom ⟨e ∘ collapse (range (component i)),
    e.continuous.comp (continuous_collapse (component_open i).isOpen_range)⟩

private theorem split_self {J : Type} (i : J) : includeSphere i ≫ pinch i = 𝟙 _ := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    have h : ∞ ∉ range (component i) := by rintro ⟨p,h⟩; exact OnePoint.coe_ne_infty _ h
    change OnePoint.map _ (collapse _ ∞) = ∞
    rw [collapse_outside h]; rfl
  | coe p =>
    let y : range (component i) := ⟨component i p,⟨p,rfl⟩⟩
    change OnePoint.map _ (collapse _ y.val) = _
    rw [collapse_inside (range (component i)) y,OnePoint.map_some]
    exact congrArg _ ((component_open i).isEmbedding.toHomeomorph_symm_apply p)

private theorem split_other {J : Type} {i j : J} (ne : i ≠ j) : includeSphere i ≫ pinch j =
    TopCat.ofHom (ContinuousMap.const _ (∞ : OnePoint Plane)) := by
  ext x
  have outside : OnePoint.map (Sigma.mk (β := fun _ : J => Plane) i) x ∉ range (component j) := by
    induction x using OnePoint.rec with
    | infty => rintro ⟨p,h⟩; exact OnePoint.coe_ne_infty _ h
    | coe p =>
      rintro ⟨q,h⟩
      exact ne (congrArg Sigma.fst (OnePoint.coe_injective h)).symm
  change OnePoint.map _ (collapse _ (OnePoint.map (Sigma.mk (β := fun _ : J => Plane) i) x)) = ∞
  rw [collapse_outside outside]; rfl

private noncomputable abbrev homology₂ := (singularHomologyFunctor (ModuleCat.{0} F₂) 2).obj coeff

private noncomputable def planeIso : H₂ (TopCat.of (OnePoint Plane)) ≅ coeff :=
  homology₂.mapIso (TopCat.isoOfHomeo ((onePointEquivSphereOfFinrankEq
    (ι := Fin 3) (V := Plane) (by simp)).trans Homeomorph.ulift.symm)) ≪≫ sphere₂_H₂_iso

noncomputable def faceGenerator {J : Type} (i : J) : H₂ (TopCat.of (CompactifiedFaces J)) :=
  (homology₂.map (includeSphere i)) (planeIso.inv (1 : F₂))

private noncomputable def coefficient {J : Type} (i : J) :
    H₂ (TopCat.of (CompactifiedFaces J)) →ₗ[F₂] F₂ :=
  (homology₂.map (pinch i) ≫ planeIso.hom).hom

private theorem pairing {J : Type} [DecidableEq J] (i j : J) :
    coefficient j (faceGenerator i) = if i = j then 1 else 0 := by
  change (homology₂.map (includeSphere i) ≫ homology₂.map (pinch j) ≫ planeIso.hom)
    (planeIso.inv (1 : F₂)) = _
  rw [← Category.assoc,← Functor.map_comp]
  by_cases h : i = j
  · subst j
    rw [split_self,homology₂.map_id,Category.id_comp,ite_eq_left (by rfl)]
    exact congrArg (fun f : coeff ⟶ coeff => f (1 : F₂)) planeIso.inv_hom_id
  · rw [ite_eq_right h,split_other h]
    let a := TopCat.ofHom (ContinuousMap.const (OnePoint Plane) ())
    let b := TopCat.ofHom (ContinuousMap.const Unit (∞ : OnePoint Plane))
    have zero := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} F₂) 2 coeff (TopCat.of Unit) (by decide)
    change (homology₂.map (a ≫ b) ≫ _) _ = _
    rw [Functor.map_comp,zero.eq_of_tgt (homology₂.map a) 0,Limits.zero_comp,Limits.zero_comp]
    rfl

/-- Each actual disk face contributes its own independent singular class
after collapsing the graph. No regular-neighborhood or finiteness assumption
on the face set appears in the statement. -/
theorem independent_face_classes (J : Type) : LinearIndependent F₂ (faceGenerator (J := J)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a zero j hj
  have h := congrArg (coefficient j) zero
  simp only [map_sum,map_smul,map_zero,pairing,smul_eq_mul] at h
  simpa [mul_ite,Finset.sum_ite_eq',hj] using h

/-- Finite-dimensional singular homology of the graph quotient bounds the
number of faces, even if their finiteness is not given. -/
theorem face_count_le_quotient_betti (J : Type)
    [Module.Finite F₂ (H₂ (TopCat.of (CompactifiedFaces J)))] :
    Finite J ∧ Nat.card J ≤ Module.finrank F₂ (H₂ (TopCat.of (CompactifiedFaces J))) := by
  let _ := (independent_face_classes J).finite
  let _ := Fintype.ofFinite J
  exact ⟨inferInstance, Nat.card_eq_fintype_card.trans_le
    (independent_face_classes J).fintype_card_le_finrank⟩

/-- Face data obtained directly from a cellularly drawn finite graph in a
closed surface. The homology classes in degree two lie in the graph quotient. -/
theorem embedded_disk_face_data {V E : Type} [Finite V] [Finite E] (ends : E → Fin 2 → V)
    {Y : TopCat.{0}} [T2Space Y] [CompactSpace Y] [ChartedSpace Plane Y] (f : graphSpace ends ⟶ Y)
    (nonempty : (range f).Nonempty) (disks : ∀ t : Face (range f), region (range f) t ≃ₜ Plane) :
    IsQuotientMap (collapseGraph ends f disks) ∧
      LinearIndependent F₂ (faceGenerator (J := Face (range f))) ∧
      ∀ t, _root_.IsConnected (frontier (region (range f) t)) ∧
        IsCompact (frontier (region (range f) t)) ∧ frontier (region (range f) t) ⊆ range f ∧
        Module.finrank F₂ (H₁ (TopCat.of (OnePoint (region (range f) t)))) = 0 ∧
        Module.finrank F₂ (H₂ (TopCat.of (OnePoint (region (range f) t)))) = 1 := by
  refine ⟨(collapseGraph_quotient ends f nonempty disks).1,independent_face_classes _,fun t => ?_⟩
  obtain ⟨connected,compact,inside⟩ := disk_face_frontier ends f t (disks t)
  exact ⟨connected,compact,inside,face_quotient_betti t (disks t)⟩

end HomologicalSnark.Singular.EmbeddingFaces
