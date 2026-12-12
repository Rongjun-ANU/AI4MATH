import HomologicalSnark.ArcHomology
import HomologicalSnark.EmbeddingFaces

/-! Local mod-two degrees of a relative filling are constant on each face.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits TauCeti Set Topology
noncomputable section
namespace HomologicalSnark.SurfaceTopology
open HomologicalSnark.Singular.EmbeddingFaces (Face region mem_region)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [CompactSpace M] [ConnectedSpace M]

def topLine (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [CompactSpace M] [ConnectedSpace M] : supportH (univ : Set M) 2 ≅ coeff := by
  haveI : IsIso ((TopPair.ofSubset ((univ : Set M)ᶜ : Set (TopCat.of M))).singularHomologyπ coeff 2) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (singularHomologyπ_compl_univ_bijective M coeff 2)
  exact (asIso ((TopPair.ofSubset ((univ : Set M)ᶜ : Set (TopCat.of M))).singularHomologyπ coeff 2)).symm ≪≫
    surface_modTwo_top_iso M

variable {A : Set M}

def tag (x : (Aᶜ : Set M)) : supportH Aᶜ 2 →ₗ[F₂] F₂ :=
  (topLine M).hom.hom.comp ((LinearEquiv.ofBijective
    (res (subset_univ {x.val}) 2).hom (point_top x.val)).symm.toLinearMap.comp
    (res (singleton_subset_iff.mpr x.property) 2).hom)

theorem tag_eq (x : (Aᶜ : Set M)) (z : supportH Aᶜ 2) (w : supportH (univ : Set M) 2) :
    tag x z = (topLine M).hom w ↔
    res (singleton_subset_iff.mpr x.property) 2 z = res (subset_univ {x.val}) 2 w := by
  let e := LinearEquiv.ofBijective (res (subset_univ {x.val}) 2).hom (point_top x.val)
  change (topLine M).hom (e.symm _) = _ ↔ _
  rw [(ConcreteCategory.bijective_of_isIso (topLine M).hom).1.eq_iff,e.symm_apply_eq]
  rfl

theorem tag_local (z : supportH Aᶜ 2) :
    IsLocallyConstant (fun x : (Aᶜ : Set M) => tag x z) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨w,hw⟩ := (ConcreteCategory.bijective_of_isIso (topLine M).hom).2 (tag x z)
  have pt := (tag_eq x z w).mp hw.symm
  let a := res (subset_univ Aᶜ) 2 w
  have h : res (singleton_subset_iff.mpr x.property) 2 (z-a) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact pt.trans (res_trans _ _ _ _).symm
  obtain ⟨U,op,mem,zero⟩ := locally_zero (z-a) x.property h
  refine Filter.eventually_of_mem ((op.preimage continuous_subtype_val).mem_nhds mem) ?_
  intro y hy
  have q := zero {y.val} (singleton_subset_iff.mpr y.property) (singleton_subset_iff.mpr hy)
  rw [map_sub,sub_eq_zero] at q
  exact ((tag_eq y z w).mpr (q.trans (res_trans _ _ _ _))).trans hw

def faceDegree (t : Face A) : supportH Aᶜ 2 →ₗ[F₂] F₂ :=
  tag (Classical.choose (ConnectedComponents.surjective_coe t))

theorem degree_at (t : Face A) (z : supportH Aᶜ 2) (x : (Aᶜ : Set M)) (hx : x.val ∈ region A t) :
    faceDegree t z = tag x z := by
  let y : (Aᶜ : Set M) := Classical.choose (ConnectedComponents.surjective_coe t)
  have eq : (x : Face A) = (y : Face A) := ((mem_region x t).mp hx).trans
    (Classical.choose_spec (ConnectedComponents.surjective_coe t)).symm
  exact (tag_local z).apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (mem_connectedComponent : y ∈ connectedComponent y) (ConnectedComponents.coe_eq_coe'.mp eq)

/-- A single global class accounts for every compact part of the open
complement on which all face degrees agree. -/
theorem constant_on_compact {K : Set M} (sub : K ⊆ Aᶜ) (compact : IsCompact K)
    (z : supportH Aᶜ 2) (c : F₂)
    (eq : ∀ t x, x ∈ K → x ∈ region A t → faceDegree t z = c) :
    ∃ w : supportH (univ : Set M) 2, res sub 2 z = res (subset_univ K) 2 w := by
  obtain ⟨w,hw⟩ := (ConcreteCategory.bijective_of_isIso (topLine M).hom).2 c
  refine ⟨w,localHomology_ext_of_isCompact coeff plane_dim compact ?_⟩
  intro x hx
  let u : (Aᶜ : Set M) := ⟨x,sub hx⟩
  have h : x ∈ region A (u : Face A) := (mem_region u _).mpr rfl
  have same : tag u z = (topLine M).hom w :=
    (degree_at _ z u h).symm.trans ((eq _ _ hx h).trans hw.symm)
  exact (res_trans _ _ _ _).trans (((tag_eq u z w).mp same).trans (res_trans _ _ _ _).symm)

end HomologicalSnark.SurfaceTopology
end
