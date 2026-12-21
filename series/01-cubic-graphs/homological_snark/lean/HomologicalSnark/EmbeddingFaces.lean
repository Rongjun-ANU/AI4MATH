import HomologicalSnark.GraphRealization
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-! Faces as actual complementary components of a finite embedded graph.
The quotient constructions allow identifications on a face boundary.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits Topology Set
open scoped OnePoint

namespace HomologicalSnark.Singular.EmbeddingFaces

private theorem compact_coproduct {J : Type} [Finite J] (D : J → TopCat.{0})
    (h : ∀ j, CompactSpace (D j)) : CompactSpace (∐ D : TopCat) := by
  let _ := h
  let e := (TopCat.homeoOfIso (TopCat.sigmaIsoSigma D)).symm
  exact e.surjective.compactSpace e.continuous

private theorem compact_coequalizer {X Y : TopCat.{0}} (f g : X ⟶ Y) [CompactSpace Y] :
    CompactSpace (coequalizer f g : TopCat) :=
  ((TopCat.epi_iff_surjective (coequalizer.π f g)).mp inferInstance).compactSpace
    (coequalizer.π f g).hom.continuous

theorem compact_graph {V E : Type} [Finite V] [Finite E] (ends : E → Fin 2 → V) :
    CompactSpace (graphSpace ends) := by
  unfold graphSpace
  refine @compact_coequalizer _ _ _ _ (compact_coproduct _ ?_)
  rintro (v|e)
  · exact inferInstanceAs (CompactSpace (ULift (Convexity.StdSimplex ℝ (Fin 1))))
  · exact inferInstanceAs (CompactSpace (ULift (Convexity.StdSimplex ℝ (Fin 2))))

theorem closed_graph_image {V E : Type} [Finite V] [Finite E] (ends : E → Fin 2 → V)
    {X : TopCat.{0}} [T2Space X] (f : graphSpace ends ⟶ X) : IsClosed (range f) := by
  let _ := compact_graph ends
  exact (isCompact_range f.hom.continuous).isClosed

variable {X : Type*} [TopologicalSpace X]

/-- Intrinsic face indices and their open subsets, with no dart data given. -/
abbrev Face (A : Set X) := ConnectedComponents (Aᶜ : Set X)

def region (A : Set X) (t : Face A) : Set X :=
  Subtype.val '' {x : (Aᶜ : Set X) | (x : ConnectedComponents _) = t}

theorem mem_region {A : Set X} (x : (Aᶜ : Set X)) (t : Face A) :
    x.val ∈ region A t ↔ (x : ConnectedComponents _) = t := by
  rw [region,Subtype.val_injective.mem_set_image]
  rfl

theorem region_subset {A : Set X} (t : Face A) : region A t ⊆ Aᶜ :=
  fun _ ⟨x,_,h⟩ => h ▸ x.property

theorem regions_cover (A : Set X) : (⋃ t, region A t) = Aᶜ := by
  ext x
  constructor
  · exact fun h => let ⟨t,ht⟩ := mem_iUnion.mp h; region_subset t ht
  · intro hx
    let y : (Aᶜ : Set X) := ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨(y : ConnectedComponents _),(mem_region y _).mpr rfl⟩

theorem regions_disjoint {A : Set X} {t u : Face A} (h : t ≠ u) :
    Disjoint (region A t) (region A u) := by
  apply Set.disjoint_left.mpr
  intro x ht hu
  let y : (Aᶜ : Set X) := ⟨x,region_subset t ht⟩
  exact h (((mem_region y t).mp ht).symm.trans ((mem_region y u).mp hu))

theorem region_open [LocallyConnectedSpace X] {A : Set X} (closed : IsClosed A) (t : Face A) :
    IsOpen (region A t) := by
  let _ := closed.isOpen_compl.locallyConnectedSpace
  apply closed.isOpen_compl.isOpenMap_subtype_val
  exact (isOpen_discrete ({t} : Set (Face A))).preimage ConnectedComponents.continuous_coe

/-- Boundary points of each actual complementary region belong to the graph. -/
theorem frontier_region [LocallyConnectedSpace X] {A : Set X} (closed : IsClosed A) (t : Face A) :
    frontier (region A t) ⊆ A := by
  intro x hx
  by_contra outside
  let y : (Aᶜ : Set X) := ⟨x,outside⟩
  let u : Face A := y
  have mem : x ∈ region A u := (mem_region y _).mpr rfl
  rw [(region_open closed t).frontier_eq] at hx
  by_cases eq : u = t
  · exact hx.2 (eq ▸ mem)
  · obtain ⟨z,hzu,hzt⟩ := mem_closure_iff.mp hx.1 (region A u) (region_open closed u) mem
    exact Set.disjoint_left.mp (regions_disjoint eq) hzu hzt

/-- Collapse the complement of an open subset to the point at infinity. -/
noncomputable def collapse (U : Set X) (x : X) : OnePoint U := by
  classical
  exact if h : x ∈ U then ((⟨x,h⟩ : U) : OnePoint U) else ∞

omit [TopologicalSpace X] in
theorem collapse_inside (U : Set X) (x : U) : collapse U x = (x : OnePoint U) := by
  simp [collapse,x.property]

omit [TopologicalSpace X] in
theorem collapse_outside {U : Set X} {x : X} (h : x ∉ U) : collapse U x = ∞ := by
  simp [collapse,h]

omit [TopologicalSpace X] in
private theorem collapse_preimage {U : Set X} (s : Set (OnePoint U)) (h : ∞ ∉ s) :
    collapse U ⁻¹' s = Subtype.val '' ((↑) ⁻¹' s : Set U) := by
  ext x
  by_cases hx : x ∈ U
  · let y : U := ⟨x,hx⟩
    change collapse U y ∈ s ↔ y.val ∈ _
    rw [collapse_inside,Subtype.val_injective.mem_set_image]
    rfl
  · constructor
    · exact fun mem => (h (collapse_outside hx ▸ mem)).elim
    · rintro ⟨y,_,rfl⟩
      exact (hx y.property).elim

theorem continuous_collapse [T2Space X] {U : Set X} (openU : IsOpen U) : Continuous (collapse U) := by
  apply continuous_def.mpr
  intro s hs
  by_cases contains : ∞ ∈ s
  · rw [← isClosed_compl_iff,← preimage_compl,collapse_preimage sᶜ (fun h => h contains)]
    exact (((OnePoint.isOpen_iff_of_mem contains).mp hs).2.image continuous_subtype_val).isClosed
  · rw [collapse_preimage s contains]
    exact openU.isOpenMap_subtype_val _ ((OnePoint.isOpen_iff_of_notMem contains).mp hs)

omit [TopologicalSpace X] in
theorem collapse_eq_iff (U : Set X) (x y : X) :
    collapse U x = collapse U y ↔ x = y ∨ x ∉ U ∧ y ∉ U := by
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [collapse,hx,hy] <;> grind

theorem quotient_collapse [T2Space X] [CompactSpace X] {U : Set X}
    (openU : IsOpen U) (outside : Uᶜ.Nonempty) : IsQuotientMap (collapse U) := by
  let _ := openU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have cont := continuous_collapse openU
  apply cont.isClosedMap.isQuotientMap cont
  intro z
  induction z using OnePoint.rec with
  | infty =>
    obtain ⟨x,hx⟩ := outside
    exact ⟨x,collapse_outside hx⟩
  | coe x => exact ⟨x,collapse_inside U x⟩

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev Sphere₂ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A disk component is a copy of the plane. Its *ambient quotient* by everything
outside that component is a genuine two-sphere, including for a repeated boundary. -/
noncomputable def faceSphere {A : Set X} {t : Face A} (chart : region A t ≃ₜ Plane) :
    OnePoint (region A t) ≃ₜ Sphere₂ :=
  chart.onePointCongr.trans (onePointEquivSphereOfFinrankEq (by simp))

theorem face_sphere_quotient [CompactSpace X] [T2Space X] [LocallyConnectedSpace X]
    {A : Set X} (closed : IsClosed A) (nonempty : A.Nonempty) (t : Face A)
    (chart : region A t ≃ₜ Plane) :
    IsQuotientMap (faceSphere chart ∘ collapse (region A t)) :=
  (faceSphere chart).isQuotientMap.comp (quotient_collapse (region_open closed t)
    (nonempty.mono fun _ hx mem => region_subset t mem hx))

/-- The open complement is the topological disjoint union of its disk faces.
The index type is derived from the embedded subset. -/
noncomputable def complementPlanes [LocallyConnectedSpace X] {A : Set X} (closed : IsClosed A)
    (chart : ∀ t : Face A, region A t ≃ₜ Plane) : (Σ _ : Face A, Plane) ≃ₜ (Aᶜ : Set X) := by
  let U := (Aᶜ : Set X)
  let idx (x : U) := (x : ConnectedComponents U)
  let fiber (t : Face A) := {x : U | idx x = t}
  let _ := closed.isOpen_compl.locallyConnectedSpace
  have openFiber (t : Face A) : IsOpen (fiber t) :=
    (isOpen_discrete ({t} : Set (Face A))).preimage ConnectedComponents.continuous_coe
  let p (t : Face A) : Plane ≃ₜ fiber t :=
    (chart t).symm.trans (IsEmbedding.subtypeVal.homeomorphImage (fiber t)).symm
  let e := (Equiv.sigmaCongrRight (fun t => (p t).toEquiv)).trans (Equiv.sigmaFiberEquiv idx)
  apply e.toHomeomorphOfContinuousOpen
  · exact continuous_sigma fun t => continuous_subtype_val.comp (p t).continuous
  · exact isOpenMap_sigma.mpr fun t => (openFiber t).isOpenMap_subtype_val.comp (p t).isOpenMap

/-- Collapsing just the embedded graph gives the one-point compactification
of the disjoint union of the face planes. No boundary parametrizations, face
count, Euler formula or singular Betti number enter this construction. -/
noncomputable def collapseGraph {V E : Type} [Finite V] [Finite E] (ends : E → Fin 2 → V)
    {Y : TopCat.{0}} [T2Space Y] [ChartedSpace Plane Y] (f : graphSpace ends ⟶ Y)
    (disks : ∀ t : Face (range f), region (range f) t ≃ₜ Plane) :
    Y → OnePoint (Σ _ : Face (range f), Plane) := by
  let _ := ChartedSpace.locallyConnectedSpace Plane Y
  exact (complementPlanes (closed_graph_image ends f) disks).symm.onePointCongr ∘ collapse (range f)ᶜ

theorem collapseGraph_quotient {V E : Type} [Finite V] [Finite E] (ends : E → Fin 2 → V)
    {Y : TopCat.{0}} [T2Space Y] [CompactSpace Y] [ChartedSpace Plane Y] (f : graphSpace ends ⟶ Y)
    (nonempty : (range f).Nonempty) (disks : ∀ t : Face (range f), region (range f) t ≃ₜ Plane) :
    IsQuotientMap (collapseGraph ends f disks) ∧ ∀ x y,
      collapseGraph ends f disks x = collapseGraph ends f disks y ↔ x = y ∨ x ∈ range f ∧ y ∈ range f := by
  let _ := ChartedSpace.locallyConnectedSpace Plane Y
  let h := (complementPlanes (closed_graph_image ends f) disks).symm.onePointCongr
  refine ⟨h.isQuotientMap.comp (quotient_collapse (closed_graph_image ends f).isOpen_compl
    (by simpa only [compl_compl] using nonempty)),?_⟩
  intro x y
  change h _ = h _ ↔ _
  rw [h.injective.eq_iff,collapse_eq_iff]
  simp only [notMem_compl_iff]

end HomologicalSnark.Singular.EmbeddingFaces
