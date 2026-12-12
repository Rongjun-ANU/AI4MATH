import HomologicalSnark.AmbientBetti

/-! The two-sided bound on the actual complementary regions incident with an
embedded open edge. Deleting one edge can merge at most two distinct regions.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti Set Topology

noncomputable section
namespace HomologicalSnark.SurfaceTopology
open HomologicalSnark.Singular.EmbeddingFaces

variable {M : Type} [TopologicalSpace M]

def Touches (A B : Set M) (t : Face A) : Prop :=
  ∃ x ∈ A \ B, x ∈ closure (region A t)

theorem region_component {A : Set M} (x : (Aᶜ : Set M)) :
    region A (x : Face A) = connectedComponentIn Aᶜ x.val := by
  rw [connectedComponentIn_eq_image x.property]
  unfold region
  exact congrArg (fun s : Set (Aᶜ : Set M) => Subtype.val '' s)
    (Set.ext fun y => ConnectedComponents.coe_eq_coe')

theorem region_join {A : Set M} {S : Set M} (h : IsPreconnected S)
    (x : M) (hx : x ∈ S) (sub : S ⊆ Aᶜ) :
    S ⊆ region A (⟨x,sub hx⟩ : (Aᶜ : Set M)) := by
  rw [region_component]
  exact h.subset_connectedComponentIn hx sub

/-- When the part removed from a compact drawing is connected, all the
regions that meet it in their closure become one complementary component. -/
theorem merged_regions [LocallyConnectedSpace M] {A B : Set M}
    (closed : IsClosed B) (sub : B ⊆ A) (conn : IsConnected (A \ B))
    [Finite (Face A)] :
    Finite (Face B) ∧ Nat.card (Face B) + Nat.card {t // Touches A B t} ≤ Nat.card (Face A) + 1 := by
  classical
  obtain ⟨x,hx⟩ := conn.nonempty
  let p : Face B := (⟨x,hx.2⟩ : (Bᶜ : Set M))
  have merged : A \ B ⊆ region B p :=
    region_join conn.isPreconnected x hx (fun _ h => h.2)
  let f : Face A → Face B := (continuous_inclusion (compl_subset_compl.mpr sub)).connectedComponentsMap
  have inside (t : Face A) : region A t ⊆ region B (f t) := by
    obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe t
    change region A (a : Face A) ⊆ region B (Set.inclusion (compl_subset_compl.mpr sub) a)
    rw [region_component,region_component]
    exact connectedComponentIn_mono _ (compl_subset_compl.mpr sub)
  have hit (t : Face A) (ht : Touches A B t) : f t = p := by
    obtain ⟨y,h,hy⟩ := ht
    by_contra ne
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hy (region B p) (region_open closed p) (merged h)
    exact Set.disjoint_left.mp (regions_disjoint ne) (inside t hz') hz
  let q : Option {t // ¬ Touches A B t} → Face B := fun u => u.elim p (fun t => f t.val)
  have onto : Function.Surjective q := by
    intro b
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe b
    by_cases hy : y.val ∈ A
    · exact ⟨none,((mem_region y p).mp (merged ⟨hy,y.property⟩)).symm⟩
    let a : (Aᶜ : Set M) := ⟨y.val,hy⟩
    by_cases h : Touches A B (a : Face A)
    · exact ⟨none,(hit _ h).symm⟩
    · exact ⟨some ⟨(a : Face A),h⟩,rfl⟩
  letI := Finite.of_surjective q onto
  letI := Fintype.ofFinite (Face A)
  letI := Fintype.ofFinite (Face B)
  have size := Fintype.card_le_of_surjective q onto
  rw [Fintype.card_option] at size
  have sum := Fintype.card_subtype_compl (Touches A B)
  refine ⟨inferInstance,?_⟩
  simp only [Nat.card_eq_fintype_card]
  have le := Fintype.card_subtype_le (Touches A B)
  omega

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace Plane M]

/-- For a noncellular subdrawing the ambient homology bounds from below
the number of complementary components. -/
theorem region_lower_bound {A : Set M} {d : ℤ} (closed : IsClosed A)
    (count : SupportCount A d) (ne : A.Nonempty) [Module.Finite F₂ (ambient M 1)] :
    2 ≤ (dim (ambient M 1) : ℤ) + Nat.card (Face A) + d := by
  let _ := ChartedSpace.locallyPathConnectedSpace Plane M
  let P := TopPair.ofSubset (Aᶜ : Set (TopCat.of M))
  have := count.first
  have := count.top
  obtain ⟨x,hx⟩ := ne
  have top : 1 ≤ dim (supportH A 2) := by
    let u := res (singleton_subset_iff.mpr hx) 2
    have le := LinearMap.finrank_le_finrank_of_surjective (f := u.hom) (restrict_point_onto x hx 2)
    have e : dim (supportH {x} 2) = 1 :=
      (localHomologySingletonLinearEquiv coeff plane_dim (LinearEquiv.refl F₂ F₂) x).finrank_eq.trans
        (Module.finrank_self F₂)
    exact e.ge.trans le
  haveI : Module.Finite F₂ (ambient M 0) :=
    Module.finite_of_finrank_eq_succ (surface_modTwo_end_betti M).1
  haveI : Module.Finite F₂ ((TopCat.toSSet.obj P.fst).homology coeff 0 : Binary) :=
    inferInstanceAs (Module.Finite F₂ (ambient M 0))
  haveI : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) coeff 0) :=
    P.epi_homologyMap_map_of_isZero coeff count.low
  haveI : Module.Finite F₂ (ambient (Aᶜ : Set M) 0) :=
    finite_middle (P.singularHomology_exact_subspace coeff 1 0)
  haveI : Module.Finite F₂ ((TopPair.toSSetPair.obj P).left.homology coeff 0 : Binary) :=
    inferInstanceAs (Module.Finite F₂ (ambient (Aᶜ : Set M) 0))
  obtain ⟨_,faces⟩ := count_summands _ _ (complement_zero_iso closed)
  have a := split_rank (P.singularHomology_exact_relative coeff 1 0)
  have b := split_rank (P.singularHomology_exact_subspace coeff 1 0)
  erw [epi_rank (SSet.homologyMap (TopCat.toSSet.map P.map) coeff 0)] at b
  let δ := P.singularHomologyδ coeff 1 0
  let π := P.singularHomologyπ coeff 1
  haveI : Module.Finite F₂ ((TopPair.toSSetPair.obj P).right.homology coeff 1 : Binary) :=
    inferInstanceAs (Module.Finite F₂ (ambient M 1))
  have le : Module.finrank F₂ (LinearMap.range π.hom) ≤ dim (ambient M 1) :=
    LinearMap.finrank_range_le π.hom
  change Module.finrank F₂ (LinearMap.range δ.hom) +
    Module.finrank F₂ (LinearMap.range π.hom) = dim (supportH A 1) at a
  change dim (ambient M 0) + Module.finrank F₂ (LinearMap.range δ.hom) =
    dim (ambient (Aᶜ : Set M) 0) at b
  change dim (ambient (Aᶜ : Set M) 0) = _ at faces
  have h0 : dim (ambient M 0) = 1 := (surface_modTwo_end_betti M).1
  have c := count.count
  omega

theorem at_most_two {A B : Set M} {d : ℤ} (ca : IsClosed A) (cb : IsClosed B)
    (sub : B ⊆ A) (ne : B.Nonempty) (conn : IsConnected (A \ B))
    (a : SupportCount A d) (b : SupportCount B (d+1))
    (disk : ∀ t : Face A, region A t ≃ₜ Plane) :
    Nat.card {t // Touches A B t} ≤ 2 := by
  let _ := ChartedSpace.locallyPathConnectedSpace Plane M
  obtain ⟨fin,rank,eq⟩ := betti_of_support ca a disk
  have merge := (merged_regions cb sub conn).2
  have lower := region_lower_bound cb b ne
  omega

end HomologicalSnark.SurfaceTopology
end
