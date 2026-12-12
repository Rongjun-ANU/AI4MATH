import HomologicalSnark.EdgeFaces
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue
import HomologicalSnark.BlanusaFaces
import HomologicalSnark.GraphArcs
import HomologicalSnark.CellularObstructions
import HomologicalSnark.Edmonds
import HomologicalSnark.CircleWinding
import Mathlib.Topology.UrysohnsLemma
import HomologicalSnark.RelativeFilling
import HomologicalSnark.SingularCycles
import HomologicalSnark.TightCuts
import Mathlib.Algebra.BigOperators.Fin

/-! Incidences, local degrees and generation of ambient singular homology.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

section EdgeIncidences

/-! The face incidences along the open edges of a topological embedding. -/

open Set Topology Metric
open scoped unitInterval

noncomputable section
namespace HomologicalSnark.SurfaceTopology
open HomologicalSnark.Singular.EmbeddingFaces

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]

/-- An embedded arc cannot contain a nonempty open surface patch. In chart
coordinates, a smaller circle inside the patch would inject into the real
line. A continuous real function on the circle takes equal values at two
antipodes by the intermediate value theorem. -/
theorem arc_thin (f : C(I,M)) (inj : Function.Injective f)
    {U : Set M} (op : IsOpen U) (ne : U.Nonempty) (inside : U ⊆ range f) : False := by
  obtain ⟨x,hx⟩ := ne
  let φ := chartAt Plane x
  have src : x ∈ φ.source := mem_chart_source Plane x
  let W := φ.target ∩ φ.symm ⁻¹' U
  have hw : W ∈ 𝓝 (φ x) := Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source src))
    ((φ.continuousAt_symm (φ.map_source src)).preimage_mem_nhds
      (op.mem_nhds (by rw [φ.left_inv src]; exact hx)))
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp hw
  let S := sphere (0 : Plane) (ε/2)
  have conn : IsConnected S :=
    isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [Plane])) _ (by linarith)
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp conn.isPreconnected
  let shift (y : S) := φ x + y.val
  have good (y : S) : shift y ∈ W := by
    apply sub
    have hy : ‖y.val‖ = ε/2 := by simpa [S,mem_sphere] using y.property
    simpa [shift,hy] using (show ‖y.val‖ < ε by linarith)
  let a (y : S) : range f := ⟨φ.symm (shift y),inside (good y).2⟩
  let e := (f.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph
  let g (y : S) : ℝ := (e.symm (a y) : ℝ)
  have ca : Continuous a := Continuous.subtype_mk
    (φ.continuousOn_symm.comp_continuous (continuous_const.add continuous_subtype_val)
      (fun y => (good y).1)) _
  have cg : Continuous g := continuous_subtype_val.comp (e.symm.continuous.comp ca)
  let antipode (y : S) : S := ⟨-y.val,by simpa [S,mem_sphere] using y.property⟩
  have neg : Continuous antipode := Continuous.subtype_mk continuous_subtype_val.neg _
  have twice (y : S) : antipode (antipode y) = y := Subtype.ext (neg_neg _)
  obtain ⟨u,hu⟩ := conn.nonempty
  let y : S := ⟨u,hu⟩
  obtain ⟨p,hp⟩ : ∃ p, g p = g (antipode p) := by
    rcases le_total (g y) (g (antipode y)) with h|h
    · exact intermediate_value_univ₂ (a := y) (b := antipode y) cg (cg.comp neg) h
        (by simpa [Function.comp_def,twice])
    · exact intermediate_value_univ₂ (a := antipode y) (b := y) cg (cg.comp neg)
        (by simpa [Function.comp_def,twice]) h
  have same : a p = a (antipode p) := e.symm.injective (Subtype.ext hp)
  have eq := φ.symm.injOn (good p).1 (good (antipode p)).1 (congrArg Subtype.val same)
  have h : p.val = -p.val := add_left_cancel eq
  have zero : p.val = 0 := by
    have e₂ : (2:ℝ) • p.val = 0 := by rw [two_smul,← sub_neg_eq_add,← h,sub_self]
    exact (smul_eq_zero.mp e₂).resolve_left (by norm_num)
  have pos : ‖p.val‖ = ε/2 := by simpa [S,mem_sphere] using p.property
  rw [zero,norm_zero] at pos
  linarith

namespace EmbeddedArcs
open scoped Classical

variable {V E : Type} (D : EmbeddedArcs M V E) [Fintype V] [Fintype E]

abbrev allEdges := D.drawing Finset.univ
abbrev without (e : E) := D.drawing (Finset.univ.erase e)
def IncidentFace (e : E) := Touches D.allEdges (D.without e)

theorem without_sub (e : E) : D.without e ⊆ D.allEdges := by
  rintro x (h|h)
  · exact .inl h
  obtain ⟨a,h⟩ := mem_iUnion.mp h
  obtain ⟨_,hx⟩ := mem_iUnion.mp h
  exact .inr (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨Finset.mem_univ _,hx⟩⟩)

theorem deleted (e : E) : D.allEdges \ D.without e = D.edge e '' Ioo 0 1 := by
  classical
  ext x
  constructor
  · rintro ⟨h,out⟩
    rcases h with hv|h
    · exact False.elim (out (.inl hv))
    obtain ⟨a,h⟩ := mem_iUnion.mp h
    obtain ⟨ha,t,rfl⟩ := mem_iUnion.mp h
    by_cases eq : a = e
    · subst a
      have off : D.edge e t ∉ range D.vertex := fun h => out (.inl h)
      have ends : D.edge e t ∉ ({D.edge e 0,D.edge e 1} : Set M) := by
        rw [← D.endpoints]
        exact fun h => off h.1
      exact ⟨t,⟨lt_of_le_of_ne bot_le (fun h => ends (.inl (congrArg (D.edge e) h.symm))),
        lt_of_le_of_ne le_top (fun h => ends (.inr (mem_singleton_iff.mpr (congrArg (D.edge e) h))))⟩,rfl⟩
    · exact False.elim (out (.inr (mem_iUnion.mpr ⟨a,mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨eq,ha⟩,mem_range_self t⟩⟩)))
  · rintro ⟨t,ht,rfl⟩
    have no : D.edge e t ∉ range D.vertex := by
      intro mem
      have pair := (D.endpoints e) ▸ (show D.edge e t ∈ range D.vertex ∩ range (D.edge e) from
        ⟨mem,mem_range_self t⟩)
      rcases pair with h|h
      · exact ht.1.ne' (D.edge_inj e h)
      · exact ht.2.ne (D.edge_inj e (mem_singleton_iff.mp h))
    refine ⟨.inr (mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨Finset.mem_univ _,mem_range_self t⟩⟩),?_⟩
    rintro (h|h)
    · exact no h
    obtain ⟨b,h⟩ := mem_iUnion.mp h
    obtain ⟨hb,hit⟩ := mem_iUnion.mp h
    exact no (D.meet e b (Finset.mem_erase.mp hb).1.symm ⟨mem_range_self _,hit⟩)

variable [CompactSpace M] [ConnectedSpace M]

theorem dense_at_deleted (e : E) {x : M} (hx : x ∈ D.allEdges \ D.without e) :
    x ∈ closure (D.allEdgesᶜ) := by
  have op := D.closed_drawing (Finset.univ.erase e)
  by_contra h
  let U := (closure (D.allEdgesᶜ))ᶜ ∩ (D.without e)ᶜ
  apply arc_thin (D.edge e) (D.edge_inj e) (U := U)
    (isClosed_closure.isOpen_compl.inter op.isOpen_compl) ⟨x,h,hx.2⟩
  intro y hy
  have yA : y ∈ D.allEdges := by by_contra n; exact hy.1 (subset_closure n)
  have mem : y ∈ D.allEdges \ D.without e := ⟨yA,hy.2⟩
  rw [D.deleted] at mem
  exact image_subset_range _ _ mem

theorem incident_faces (e : E)
    (disk : ∀ t : Face D.allEdges, region D.allEdges t ≃ₜ Plane) :
    1 ≤ Nat.card {t // D.IncidentFace e t} ∧ Nat.card {t // D.IncidentFace e t} ≤ 2 := by
  classical
  have fin := (cellular_betti D disk).1
  have op := D.closed_drawing (Finset.univ.erase e)
  have conn : IsConnected (D.allEdges \ D.without e) := by
    rw [D.deleted]
    exact (isConnected_Ioo (show (0 : I) < 1 by exact zero_lt_one)).image _
      (D.edge e).continuous.continuousOn
  have nonempty : (D.without e).Nonempty := by
    have h : D.edge e 0 ∈ range D.vertex ∩ range (D.edge e) := by rw [D.endpoints]; simp
    exact ⟨_,.inl h.1⟩
  have count : SupportCount (D.without e) (↑(Fintype.card V) - (↑(Finset.univ : Finset E).card : ℤ) + 1) := by
    convert D.graph_count (Finset.univ.erase e) using 1
    have h := Finset.card_erase_add_one (Finset.mem_univ e)
    omega
  refine ⟨?_,at_most_two (D.closed_drawing _) op (D.without_sub e) nonempty conn (D.graph_count _) count disk⟩
  obtain ⟨x,hx⟩ := conn.nonempty
  have hx' := D.dense_at_deleted e hx
  rw [← regions_cover,closure_iUnion_of_finite] at hx'
  obtain ⟨t,ht⟩ := mem_iUnion.mp hx'
  exact Nat.card_pos_iff.mpr ⟨⟨⟨t,x,hx,ht⟩⟩,inferInstance⟩

end EmbeddedArcs
end HomologicalSnark.SurfaceTopology
end

end EdgeIncidences

section DualIncidences

/-! Connectivity of the geometric dual of a cellular drawing. -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti Set Topology
noncomputable section
namespace HomologicalSnark.SurfaceTopology
open HomologicalSnark.Singular.EmbeddingFaces
open scoped Classical

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [CompactSpace M] [ConnectedSpace M]

theorem punctures_connected {A : Set M} (fin : A.Finite) : IsPreconnected Aᶜ := by
  letI := ChartedSpace.locallyPathConnectedSpace Plane M
  obtain ⟨count,off⟩ := support_vertices fin.toFinset
  rw [fin.coe_toFinset] at count off
  let P := TopPair.ofSubset (Aᶜ : Set (TopCat.of M))
  haveI : IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) coeff 0) :=
    P.isIso_homologyMap_map_of_isZero coeff off count.low
  have dim0 : dim (ambient (Aᶜ : Set M) 0) = 1 :=
    (asIso (SSet.homologyMap (TopCat.toSSet.map P.map) coeff 0)).toLinearEquiv.finrank_eq.trans
      (surface_modTwo_end_betti M).1
  haveI : Module.Finite F₂ (ambient (Aᶜ : Set M) 0) := Module.finite_of_finrank_eq_succ dim0
  obtain ⟨_,faces⟩ := count_summands _ _ (complement_zero_iso fin.isClosed)
  haveI : Subsingleton (Face A) := (Nat.card_eq_one_iff_unique.mp (faces.symm.trans dim0)).1
  refine isPreconnected_iff_preconnectedSpace.mpr (preconnectedSpace_iff_connectedComponent.mpr ?_)
  intro x
  exact eq_univ_of_forall fun y => ConnectedComponents.coe_eq_coe'.mp
    (Subsingleton.elim (y : Face A) (x : Face A))

namespace EmbeddedArcs
variable {V E : Type} (D : EmbeddedArcs M V E) [Fintype V] [Fintype E]

theorem on_deleted {x : M} (mem : x ∈ D.allEdges) (off : x ∉ range D.vertex) :
    ∃ e, x ∈ D.allEdges \ D.without e := by
  obtain ⟨e,h⟩ := mem_iUnion.mp (mem.resolve_left off)
  obtain ⟨_,hx⟩ := mem_iUnion.mp h
  refine ⟨e,mem,?_⟩
  intro h
  obtain ⟨a,h⟩ := mem_iUnion.mp (h.resolve_left off)
  obtain ⟨ha,hit⟩ := mem_iUnion.mp h
  exact off (D.meet e a (Finset.mem_erase.mp ha).1.symm ⟨hx,hit⟩)

/-- No separation of the actual complementary regions can be constant on
the regions incident to each open edge. Vertices are removed before testing
the closed separation, so merely touching at a vertex does not count. -/
theorem dual_connected (disk : ∀ t : Face D.allEdges, region D.allEdges t ≃ₜ Plane)
    (f : Face D.allEdges → Bool)
    (same : ∀ e t u, D.IncidentFace e t → D.IncidentFace e u → f t = f u) :
    ∀ t u, f t = f u := by
  letI := ChartedSpace.locallyPathConnectedSpace Plane M
  haveI := (cellular_betti D disk).1
  let C (b : Bool) := ⋃ t : {t // f t = b}, closure (region D.allEdges t.val)
  have closed (b : Bool) : IsClosed (C b) := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have cover : (range D.vertex)ᶜ ⊆ C false ∪ C true := by
    intro x off
    have hx : x ∈ closure (D.allEdgesᶜ) := by
      by_cases h : x ∈ D.allEdges
      · obtain ⟨e,he⟩ := D.on_deleted h off
        exact D.dense_at_deleted e he
      exact subset_closure h
    rw [← regions_cover,closure_iUnion_of_finite] at hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp hx
    cases hf : f t
    · exact .inl (mem_iUnion.mpr ⟨⟨t,hf⟩,ht⟩)
    · exact .inr (mem_iUnion.mpr ⟨⟨t,hf⟩,ht⟩)
  have meet (t : Face D.allEdges) : ((range D.vertex)ᶜ ∩ C (f t)).Nonempty := by
    obtain ⟨x,hx⟩ := (disk t).symm 0
    exact ⟨x,fun h => region_subset t hx (.inl h),mem_iUnion.mpr ⟨⟨t,rfl⟩,subset_closure hx⟩⟩
  intro t u
  by_contra ne
  have both : (range D.vertex)ᶜ ⊆ C (f t) ∪ C (f u) := by
    cases ht : f t <;> cases hu : f u <;> simp_all only [not_true_eq_false,union_comm]
  obtain ⟨x,off,xt,xu⟩ := isPreconnected_closed_iff.mp
    (punctures_connected (finite_range D.vertex)) _ _ (closed _) (closed _) both (meet t) (meet u)
  obtain ⟨⟨a,ha⟩,xa⟩ := mem_iUnion.mp xt
  obtain ⟨⟨b,hb⟩,xb⟩ := mem_iUnion.mp xu
  apply ne
  rw [← ha,← hb]
  by_cases h : x ∈ D.allEdges
  · obtain ⟨e,he⟩ := D.on_deleted h off
    exact same e a b ⟨x,he,xa⟩ ⟨x,he,xb⟩
  have inside (v : Face D.allEdges) (hv : x ∈ closure (region D.allEdges v)) :
      x ∈ region D.allEdges v := by
    by_contra out
    exact h (frontier_region (D.closed_drawing _) v ⟨hv,fun hx => out (interior_subset hx)⟩)
  exact congrArg f (((mem_region ⟨x,h⟩ a).mp (inside a xa)).symm.trans
    ((mem_region ⟨x,h⟩ b).mp (inside b xb)))

theorem side_pair (disk : ∀ t : Face D.allEdges, region D.allEdges t ≃ₜ Plane) (e : E) :
    ∃ p : Face D.allEdges × Face D.allEdges, ∀ t,
      D.IncidentFace e t ↔ t = p.1 ∨ t = p.2 := by
  haveI := (cellular_betti D disk).1
  letI := Fintype.ofFinite (Face D.allEdges)
  let s := Finset.univ.filter (D.IncidentFace e)
  have card : Nat.card {t // D.IncidentFace e t} = s.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have h := D.incident_faces e disk
  rw [card] at h
  have mem (t) : D.IncidentFace e t ↔ t ∈ s := by simp [s]
  rcases (show s.card = 1 ∨ s.card = 2 by omega) with h1 | h2
  · obtain ⟨t,ht⟩ := Finset.card_eq_one.mp h1
    exact ⟨(t,t),fun u => by rw [mem,ht]; simp⟩
  · obtain ⟨t,u,_,htu⟩ := Finset.card_eq_two.mp h2
    exact ⟨(t,u),fun v => by rw [mem,htu]; simp⟩

open BlanusaFaces in
/-- The two labels are allowed to coincide. The paths here are exactly
the dual paths used by the finite surface obstruction. -/
theorem dual_sides {m : ℕ} (B : EmbeddedArcs M V (Fin m))
    (disk : ∀ t : Face B.allEdges, region B.allEdges t ≃ₜ Plane) :
    ∃ side : Fin m → Face B.allEdges × Face B.allEdges,
      (∀ e t, B.IncidentFace e t ↔ t = (side e).1 ∨ t = (side e).2) ∧
      ∀ a b, DualPath side a b := by
  choose side hit using B.side_pair disk
  refine ⟨side,hit,?_⟩
  intro a b
  let f (t : Face B.allEdges) := decide (DualPath side a t)
  have same (e t u) (ht : B.IncidentFace e t) (hu : B.IncidentFace e u) : f t = f u := by
    have eq : f (side e).1 = f (side e).2 := by
      have iff : DualPath side a (side e).1 ↔ DualPath side a (side e).2 :=
        ⟨fun p => p.trans (.step e),fun p => p.trans (.symm (.step e))⟩
      simp only [f,iff]
    rcases (hit e t).mp ht with rfl|rfl <;> rcases (hit e u).mp hu with rfl|rfl
    · rfl
    · exact eq
    · exact eq.symm
    · rfl
  have ha : f a = true := decide_eq_true (DualPath.refl _)
  exact of_decide_eq_true ((B.dual_connected disk f same a b).symm.trans ha)

end EmbeddedArcs
end HomologicalSnark.SurfaceTopology
end

end DualIncidences

section EmbeddingBetti

/-! The ambient singular groups from an arbitrary cellular embedding,
with the actual complement of the image as face set. -/

open CategoryTheory CategoryTheory.Limits Set
noncomputable section
namespace HomologicalSnark.Singular
open EmbeddingFaces (Face region)
open SurfaceTopology

variable {V E : Type} [Fintype V] [Fintype E]
    {X : TopCat.{0}} [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]

/-- The vertex and edge maps are recovered from the single injection
out of the coequalizer. No finiteness, homology or walk data for the
complementary components need to be supplied. -/
theorem cellular_embedding {ends : E → Fin 2 → V} (loopless : ∀ e, ends e 0 ≠ ends e 1)
    (g : graphSpace ends ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    Finite (Face (range g)) ∧ Module.Finite F₂ (H₁ X) ∧
    dim (ambient X 0) = 1 ∧ dim (ambient X 2) = 1 ∧
    (∀ n, 2 < n → IsZero (ambient X n)) ∧
    Module.finrank F₂ (H₁ X) + Fintype.card V + Nat.card (Face (range g)) =
      Fintype.card E + 2 := by
  rw [← embeddedCells_range ends g inj loopless] at disk ⊢
  obtain ⟨fin,h,b₀,b₂,eq⟩ := cellular_betti (embeddedCells ends g inj loopless) disk
  exact ⟨fin,h,b₀,b₂,(surface_modTwo_end_betti X).2.2,eq⟩

theorem cellular_faces_pos [Nonempty E] {ends : E → Fin 2 → V}
    (loopless : ∀ e, ends e 0 ≠ ends e 1) (g : graphSpace ends ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) : 0 < Nat.card (Face (range g)) := by
  rw [← embeddedCells_range ends g inj loopless] at disk ⊢
  let D := embeddedCells ends g inj loopless
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨⟨⟨t,_⟩⟩,_⟩ := Nat.card_pos_iff.mp (D.incident_faces e disk).1
  exact Nat.card_pos_iff.mpr ⟨⟨t⟩,(cellular_betti D disk).1⟩

open FlowerSingular FlowerCells

theorem flower_loopless {k : ℕ} [NeZero k] (large : 5 ≤ k) (e : Edge k) :
    FlowerSingular.ends k e 0 ≠ FlowerSingular.ends k e 1 := by
  rcases e with ⟨i,b,j⟩
  cases b
  · simp only [FlowerSingular.ends,ite_true,one_ne_zero,ite_false,Bool.false_eq_true]
    split
    · intro h
      have hi := congrArg (fun v : Vertex k => v.1.val) h
      simp at hi
    · intro h
      have hi := congrArg (fun v : Vertex k => v.1.val) h
      change i.val = 0 at hi
      omega
  · simp [FlowerSingular.ends]

theorem flower_embedding_betti {k : ℕ} [NeZero k] (large : 5 ≤ k)
    (g : FlowerSingular.realization k ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    Finite (Face (range g)) ∧ Module.Finite F₂ (H₁ X) ∧
      0 < Nat.card (Face (range g)) ∧
      Module.finrank F₂ (H₁ X) + Nat.card (Face (range g)) = 2*k + 2 := by
  have pos := cellular_faces_pos (flower_loopless large) g inj disk
  rw [← embeddedCells_range _ g inj (flower_loopless large)] at disk pos ⊢
  obtain ⟨fin,h,eq⟩ := flower_betti (embeddedCells _ g inj (flower_loopless large)) disk
  exact ⟨fin,h,pos,eq⟩

/-- Theorem 4.1(b) for the original topological embedding. -/
theorem flower_cellular_embedding {k : ℕ} [NeZero k] (large : 5 ≤ k) (odd : k%2 = 1)
    (g : FlowerSingular.realization k ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (many : 3 ≤ Nat.card (Face (range g))) :
    ∃ a b c : Space k, Factor a.val ∧ Factor b.val ∧ Factor c.val ∧
      flowerClass g a + flowerClass g b = flowerClass g c := by
  obtain ⟨_,h,_,eq⟩ := flower_embedding_betti large g inj disk
  exact flower_map_low_betti g large odd (by omega)

/-- The only possibilities for a sum-free image. In particular an even
first Betti number forces two faces and half the Betti number equal to k. -/
theorem flower_cellular_options {k : ℕ} [NeZero k] (large : 5 ≤ k) (odd : k%2 = 1)
    (g : FlowerSingular.realization k ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (sf : ∀ a b c : Space k, Factor a.val → Factor b.val → Factor c.val →
      flowerClass g a + flowerClass g b ≠ flowerClass g c) :
    (Nat.card (Face (range g)) = 2 ∧ Module.finrank F₂ (H₁ X) = 2*k) ∨
    (Nat.card (Face (range g)) = 1 ∧ Module.finrank F₂ (H₁ X) = 2*k+1) := by
  obtain ⟨_,h,pos,eq⟩ := flower_embedding_betti large g inj disk
  have no : ¬ 3 ≤ Nat.card (Face (range g)) := by
    intro many
    obtain ⟨a,b,c,ha,hb,hc,rel⟩ := flower_cellular_embedding large odd g inj disk many
    exact sf a b c ha hb hc rel
  omega

theorem blanusa_embedding_betti {G : Presentation 27} (which : G = blanusaOne ∨ G = blanusaTwo)
    (J : EdgeIncidence G) (g : realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    Finite (Face (range g)) ∧ Module.Finite F₂ (H₁ X) ∧
      Module.finrank F₂ (H₁ X) + Nat.card (Face (range g)) = 11 := by
  obtain ⟨fin,h,_,_,_,eq⟩ := cellular_embedding (Edmonds.loopless J) g inj disk
  have verts : G.stars.length = 18 := by rcases which with rfl|rfl <;> rfl
  simp only [Fintype.card_fin,verts] at eq
  exact ⟨fin,h,by omega⟩

end HomologicalSnark.Singular
end

end EmbeddingBetti

section EdgeDetector

/-! A winding detector for a single edge away from a compact subset
of its incident open faces. -/

open CategoryTheory Set Topology
open scoped unitInterval Classical
noncomputable section
namespace HomologicalSnark.SurfaceTopology.EmbeddedArcs
open Singular.Winding
open HomologicalSnark.Singular.EmbeddingFaces
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
  [CompactSpace M] [ConnectedSpace M] {V E : Type} [Fintype V] [Fintype E]
  (D : EmbeddedArcs M V E)

/-- Only the edge to be measured can acquire nonzero winding. The
exceptional set is compact and every face meeting it touches that edge. -/
theorem edge_detector (disk : ∀ t : Face D.allEdges, region D.allEdges t ≃ₜ Plane) (e : E) :
    ∃ (K : Set M) (F : M → Singular.Winding.Circle) (u : C(M,ℝ)), IsCompact K ∧
      K ⊆ D.allEdgesᶜ ∧ (∀ t x, x ∈ K → x ∈ region D.allEdges t → D.IncidentFace e t) ∧
      ContinuousOn F Kᶜ ∧
      u (D.edge e 0) = 0 ∧ u (D.edge e 1) = 1 ∧
      (∀ s, F (D.edge e s) = (u (D.edge e s) : Singular.Winding.Circle)) ∧
      ∀ b, b ≠ e → ∀ s, F (D.edge b s) = 0 := by
  haveI := (cellular_betti D disk).1
  let a := D.edge e 0
  let b := D.edge e 1
  have ne : a ≠ b := (D.edge_inj e).ne zero_ne_one
  obtain ⟨U,ou,hu,cu⟩ := normal_exists_closure_subset (isClosed_singleton (x := a))
    (isClosed_singleton (x := b)).isOpen_compl (singleton_subset_iff.mpr ne)
  obtain ⟨W,ow,hw,cw⟩ := normal_exists_closure_subset (isClosed_singleton (x := b))
    (isClosed_closure (s := U)).isOpen_compl
    (singleton_subset_iff.mpr fun h => cu h (mem_singleton b))
  obtain ⟨u,h₀,h₁,_⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure (disjoint_left.mpr
    (fun _ hx hy => cw hy hx))
  have l : u (D.edge e 0) = 0 := h₀ (subset_closure (hu (mem_singleton a)))
  have r : u (D.edge e 1) = 1 := h₁ (subset_closure (hw (mem_singleton b)))
  let R := U ∪ W
  have op : IsOpen R := ou.union ow
  have vanish (x : M) (hx : x ∈ R) : (u x : Singular.Winding.Circle) = 0 := by
    rcases hx with h|h
    · rw [show u x = 0 from h₀ (subset_closure h),AddCircle.coe_zero]
    · rw [show u x = 1 from h₁ (subset_closure h),AddCircle.coe_period]
  let B := D.without e ∪ ⋃ t : {t // ¬ D.IncidentFace e t}, closure (region D.allEdges t.val)
  have cb : IsClosed B := (D.closed_drawing _).union (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have away : range (D.edge e) \ R ⊆ Bᶜ := by
    rintro x ⟨⟨s,rfl⟩,out⟩
    have h0 : (0:I) < s := lt_of_le_of_ne bot_le fun h => out (.inl (h ▸ hu (mem_singleton a)))
    have h1 : s < (1:I) := lt_of_le_of_ne le_top fun h => out (.inr (h.symm ▸ hw (mem_singleton b)))
    have h : D.edge e s ∈ D.allEdges \ D.without e := by
      rw [D.deleted]
      exact ⟨s,⟨h0,h1⟩,rfl⟩
    rintro (mem|mem)
    · exact h.2 mem
    obtain ⟨t,hit⟩ := mem_iUnion.mp mem
    exact t.property ⟨_,h,hit⟩
  obtain ⟨P,openP,mid,cl⟩ := normal_exists_closure_subset
    ((isCompact_range (D.edge e).continuous).isClosed.sdiff op) cb.isOpen_compl away
  let K := frontier P \ R
  let F : M → Singular.Winding.Circle := fun x => if x ∈ P then (u x : Singular.Winding.Circle) else 0
  have Kout : K ⊆ D.allEdgesᶜ := by
    rintro x ⟨hx,hR⟩ h
    have mem : x ∈ D.allEdges \ D.without e := ⟨h,fun h' => cl hx.1 (.inl h')⟩
    rw [D.deleted] at mem
    exact hx.2 (openP.interior_eq.symm ▸ mid ⟨image_subset_range _ _ mem,hR⟩)
  refine ⟨K,F,u,(isClosed_frontier.sdiff op).isCompact,Kout,?_,?_,l,r,?_,?_⟩
  · intro t x hx ht
    by_contra no
    exact cl hx.1.1 (.inr (mem_iUnion.mpr ⟨⟨t,no⟩,subset_closure ht⟩))
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    by_cases h : x ∈ P
    · have c : Continuous (fun x => (u x : Singular.Winding.Circle)) :=
        (AddCircle.continuous_mk' (1:ℝ)).comp u.continuous
      exact c.continuousAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (openP.mem_nhds h) fun y hy => ite_eq_left hy)
    apply (continuousAt_const (y := (0 : Singular.Winding.Circle))).congr_of_eventuallyEq
    by_cases hc : x ∈ closure P
    · have inR : x ∈ R := by
        by_contra out
        exact hx ⟨⟨hc,fun hi => h (interior_subset hi)⟩,out⟩
      exact Filter.eventually_of_mem (op.mem_nhds inR) fun y hy => by simp [F,vanish y hy]
    exact Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hc)
      fun y hy => ite_eq_right (fun mem => hy (subset_closure mem))
  · intro s
    by_cases h : D.edge e s ∈ R
    · simp [F,vanish _ h]
    exact ite_eq_left (mid ⟨mem_range_self _,h⟩)
  · intro b ne s
    apply ite_eq_right
    intro h
    exact cl (subset_closure h) (.inl (.inr (mem_iUnion.mpr
      ⟨b,mem_iUnion.mpr ⟨Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,mem_range_self s⟩⟩)))

end HomologicalSnark.SurfaceTopology.EmbeddedArcs
end

end EdgeDetector

section BoundarySupport

/-! Any graph cycle killed by a cellular embedding is supported on
the edges between faces of different local degrees. -/

open CategoryTheory Set Convexity
open scoped Simplicial unitInterval Classical
noncomputable section
namespace HomologicalSnark.Singular
open Winding Presentation
open EmbeddingFaces (Face region Plane)
open SurfaceTopology (faceDegree supportH Touches)

variable {X : TopCat.{0}} {G : Presentation m} (J : Incidence G)
    (g : realization J ⟶ X)

/-- The single-edge test also works on an arbitrary subspace containing
the drawing. Its winding on the chosen edge is one and is zero elsewhere. -/
theorem detect_edge {K : Set X} (sub : K ⊆ (range g)ᶜ) (F : X → Winding.Circle)
    (cont : ContinuousOn F Kᶜ) (u : C(X,ℝ)) (e : Fin m)
    (l : u (g (seg J.ends e 0)) = 0) (r : u (g (seg J.ends e 1)) = 1)
    (onEdge : ∀ s, F (g (seg J.ends e s)) = (u (g (seg J.ends e s)) : Winding.Circle))
    (other : ∀ b, b ≠ e → ∀ s, F (g (seg J.ends b s)) = 0)
    (x : G.Cycle) (kill : factorClass ((graphDrawing J).map (placed J g sub)) x = 0) :
    x.val.getLsbD e.val = false := by
  let P := (graphDrawing J).map (placed J g sub)
  let f : TopCat.of (Kᶜ : Set X) ⟶ circleSpace := TopCat.ofHom ⟨_,cont.restrict⟩
  let D := P.map f
  have edge (b : Fin m) (s : Simplex 1) : simplexMap (D.edge b) s =
      F (g (seg J.ends b (StdSimplex.homeomorphI s))) := by
    change F (g (emap J.ends b (ULift.up s))) = F (g (emap J.ends b
      (ULift.up (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI s)))))
    rw [Homeomorph.symm_apply_apply]
  let L : C(Simplex 1,ℝ) := u.comp (g.hom.comp ((seg J.ends e).comp
    ⟨StdSimplex.homeomorphI,StdSimplex.homeomorphI.continuous⟩))
  have one : winding (D.edge e) = 1 := by
    rw [winding_eq _ L (fun s => by rw [edge]; exact (onEdge (StdSimplex.homeomorphI s)).symm)]
    simp [L,l,r]
  have zero (b : Fin m) (ne : b ≠ e) : winding (D.edge b) = 0 := by
    rw [winding_eq _ (ContinuousMap.const _ 0) (fun s => by
      rw [edge,other b ne]; exact AddCircle.coe_zero (1:ℝ))]
    simp
  have van := (factorClass_natural P f x).symm
  rw [show factorClass P x = 0 from kill,map_zero] at van
  have h := onHomology_factor D x
  rw [show factorClass D x = 0 from van,map_zero,weightSum,Finset.sum_eq_single e] at h
  · cases he : x.val.getLsbD e.val
    · rfl
    · simp [he,one] at h
  · intro b _ ne
    simp [zero b ne]
  · simp

variable [T2Space X] [ChartedSpace Plane X] [CompactSpace X] [ConnectedSpace X]
  (inj : Function.Injective g)

def touchesEdge (e : Fin m) : Face (range g) → Prop :=
  Touches (range g) ((embeddedCells J.ends g inj (Edmonds.loopless J)).without e)

theorem touches_bound (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (e : Fin m) : Nat.card {t // touchesEdge J g inj e t} ≤ 2 := by
  have h := (embeddedCells J.ends g inj (Edmonds.loopless J)).incident_faces e
  unfold SurfaceTopology.EmbeddedArcs.IncidentFace SurfaceTopology.EmbeddedArcs.allEdges at h
  rw [embeddedCells_range] at h
  exact (h disk).2

theorem boundary_support (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    {x : G.Cycle} {z : supportH (range g)ᶜ 2} (lift : Lifts J g x z)
    (e : Fin m) (c : F₂) (same : ∀ t, touchesEdge J g inj e t → faceDegree t z = c) :
    x.val.getLsbD e.val = false := by
  have det := (embeddedCells J.ends g inj (Edmonds.loopless J)).edge_detector
  unfold SurfaceTopology.EmbeddedArcs.IncidentFace SurfaceTopology.EmbeddedArcs.allEdges at det
  rw [embeddedCells_range] at det
  obtain ⟨K,F,u,hK,sub,touch,cont,l,r,h,other⟩ := det disk e
  exact detect_edge J g sub F cont u e l r h other x
    (restrict_filling J g lift sub hK c (fun t y hy ht => same t (touch t y hy ht)))

end HomologicalSnark.Singular
end

end BoundarySupport

section FaceCoordinates

/-! Coordinates for cycles using absolute homology and relative degrees. -/

open CategoryTheory Set
open scoped Classical
noncomputable section
namespace HomologicalSnark.Singular
open Presentation
open EmbeddingFaces (Face region Plane)
open SurfaceTopology (faceDegree supportH)

variable {X : TopCat.{0}} {G : Presentation m} (J : Incidence G)
    (g : realization J ⟶ X)

theorem Lifts.sub {x y : G.Cycle} {z w : supportH (range g)ᶜ 2}
    (p : Lifts J g x z) (q : Lifts J g y w) :
    Lifts J g (cycleSum x y) (z-w) := by
  unfold Lifts at *
  rw [map_sub,p,q,factorClass_add]
  have neg (a : H₁ (TopCat.of ((range g)ᶜᶜ : Set X))) : -a = a :=
    neg_eq_of_add_eq_zero_left (add_self_mod_two a)
  erw [sub_eq_add_neg,neg]
  rfl

variable [T2Space X] [ChartedSpace Plane X] [CompactSpace X] [ConnectedSpace X]
  (inj : Function.Injective g)

/-- Fixing one face removes the constant degree. Cycles in the same
ambient class have equal edge bits whenever the difference of their
normalized degree functions is constant on all faces touching that edge. -/
theorem degree_coordinates {n : ℕ} (f : Fin (n+1) ≃ Face (range g))
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    ∃ coord : G.Cycle → Fin n → F₂, ∀ x y : G.Cycle,
      factorClass ((graphDrawing J).map g) x = factorClass ((graphDrawing J).map g) y →
      ∀ (e : Fin m) (c : F₂), (∀ i, touchesEdge J g inj e (f i) →
        Fin.cases (0:F₂) (coord x) i - Fin.cases (0:F₂) (coord y) i = c) →
        x.val.getLsbD e.val = y.val.getLsbD e.val := by
  let h := factorClass ((graphDrawing J).map g)
  let _ : Nonempty G.Cycle := ⟨⟨0,G.zero_isCycle⟩⟩
  let r := Function.invFun h
  have lift (x : G.Cycle) : ∃ z, Lifts J g (cycleSum x (r (h x))) z := by
    apply (lifts_iff J g _).mpr
    have hr : h (r (h x)) = h x := Function.invFun_eq ⟨x,rfl⟩
    rw [factorClass_add]
    exact (congrArg (h x + ·) hr).trans (add_self_mod_two _)
  choose z hz using lift
  let d (x : G.Cycle) (i : Fin (n+1)) := faceDegree (f i) (z x)
  let q (x : G.Cycle) (j : Fin n) := d x j.succ - d x 0
  have norm (x : G.Cycle) (i : Fin (n+1)) :
      Fin.cases (0:F₂) (q x) i = d x i - d x 0 := by
    cases i using Fin.cases <;> simp [q]
  refine ⟨q,fun x y he e c hc => ?_⟩
  have hx := hz x
  change h x = h y at he
  rw [he] at hx
  have pair : Lifts J g (cycleSum x y) (z x - z y) := by
    have eq : cycleSum (cycleSum x (r (h y))) (cycleSum y (r (h y))) = cycleSum x y := by
      apply Subtype.ext
      simp only [cycleSum,BitVec.xor_assoc]
      rw [BitVec.xor_comm (r (h y)).val,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
    exact eq ▸ Lifts.sub J g hx (hz y)
  have bit := boundary_support J g inj disk pair e (c + (d x 0 - d y 0)) (by
    intro t ht
    obtain ⟨i,rfl⟩ := f.surjective t
    have v := hc i ht
    rw [norm,norm] at v
    rw [map_sub,← v]
    change d x i - d y i = _
    abel)
  change (x.val ^^^ y.val).getLsbD e.val = false at bit
  rw [BitVec.getLsbD_xor] at bit
  exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by decide) _ _ bit

/-- A count on the graph's cycle space upgrades these coordinates to a
bijection. In particular every ambient singular class comes from the graph. -/
theorem cycle_bijection {n : ℕ} [Module.Finite F₂ (H₁ X)]
    (f : Fin (n+1) ≃ Face (range g))
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (count : Nat.card G.Cycle = 2^(Module.finrank F₂ (H₁ X)+n)) :
    ∃ p : G.Cycle ≃ H₁ X × (Fin n → F₂),
      (∀ x, (p x).1 = factorClass ((graphDrawing J).map g) x) ∧
      ∀ x y, (p x).1 = (p y).1 → ∀ (e : Fin m) (c : F₂),
        (∀ i, touchesEdge J g inj e (f i) →
          Fin.cases (0:F₂) (p x).2 i - Fin.cases (0:F₂) (p y).2 i = c) →
        x.val.getLsbD e.val = y.val.getLsbD e.val := by
  obtain ⟨q,hq⟩ := degree_coordinates J g inj f disk
  let p (x : G.Cycle) := (factorClass ((graphDrawing J).map g) x,q x)
  have injective : Function.Injective p := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 : q x = q y := congrArg Prod.snd h
    apply Subtype.ext
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact hq x y h1 ⟨i,hi⟩ 0 (by intro a _; rw [h2,sub_self])
  let e := (Module.finBasis F₂ (H₁ X)).equivFun.toEquiv
  let _ : Finite (H₁ X) := Finite.of_injective e e.injective
  let _ : Finite G.Cycle := Finite.of_injective p injective
  let _ := Fintype.ofFinite G.Cycle
  let _ := Fintype.ofFinite (H₁ X)
  have target : Nat.card (H₁ X) = 2^(Module.finrank F₂ (H₁ X)) := by
    simpa only [Nat.card_fun,Nat.card_fin,Nat.card_zmod] using Nat.card_congr e
  have card : Nat.card G.Cycle = Nat.card (H₁ X × (Fin n → F₂)) := by
    rw [Nat.card_prod,target,Nat.card_fun,Nat.card_zmod,Nat.card_fin,count,pow_add]
  have card' : Fintype.card G.Cycle = Fintype.card (H₁ X × (Fin n → F₂)) := by
    simpa only [Nat.card_eq_fintype_card] using card
  have onto : Function.Surjective p :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq card')).mp injective
  exact ⟨Equiv.ofBijective p ⟨injective,onto⟩,fun _ => rfl,hq⟩

end HomologicalSnark.Singular
end

end FaceCoordinates

section CycleDimension

/-! Counting graph cycles via vertex parity. Every edge contributes twice. -/

noncomputable section
namespace HomologicalSnark.Singular
open Presentation
open scoped Classical
variable {G : Presentation m}

private def parity (G : Presentation m) (x : BitVec m) (v : Fin G.stars.length) : F₂ :=
  ((starList G.stars[v.val]).map fun e => if x.getLsbD e.val then (1:F₂) else 0).sum

private theorem flat_sum (xs : List α) (p : α → List β) (f : β → F₂) :
    ((xs.flatMap p).map f).sum = (xs.map fun i => ((p i).map f).sum).sum := by
  induction xs <;> simp_all

private theorem parity_sum (J : Incidence G) (x : BitVec m) : ∑ v, parity G x v = 0 := by
  let f (p : Fin m × Fin G.stars.length) := if x.getLsbD p.1.val then (1:F₂) else 0
  have h := (J.flags.map f).sum_eq
  simp only [flat_sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    List.map_map,Function.comp_def,f,add_self_mod_two] at h
  rw [Fin.sum_univ_def]
  exact h.symm.trans (by simp)

private theorem even_at {x : BitVec m} {s : Star m}
    (dist : s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2)
    (even : (x.getLsbD s.1.val ^^ x.getLsbD s.2.1.val ^^ x.getLsbD s.2.2.val) = false) :
    x &&& s.mask ∈ 0 :: s.pairs := by
  have classify : ∀ a b c : Bool, (a ^^ b ^^ c) = false →
      (a = false ∧ b = false ∧ c = false) ∨
      (!a).toNat + (!b).toNat + (!c).toNat = 1 := by decide
  rcases classify _ _ _ even with ⟨ha,hb,hc⟩ | one
  · apply List.mem_cons.mpr
    left
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin m := ⟨j,hj⟩
    have atBit (a : Fin m) : (Star.bit a).getLsbD j = decide (a.val = j) := bitAt a i
    simp only [Star.mask,BitVec.getLsbD_and,BitVec.getLsbD_or,atBit,
      show (0 : BitVec m).getLsbD j = false by simp]
    by_cases h : s.1.val = j
    · subst j; rw [ha]; rfl
    by_cases k : s.2.1.val = j
    · subst j; rw [hb]; rfl
    by_cases l : s.2.2.val = j
    · subst j; rw [hc]; rfl
    simp [h,k,l]
  · apply List.mem_cons_of_mem
    have eq : degreeAt s (~~~x) = 1 := by
      simpa only [degreeAt,BitVec.getLsbD_not,Fin.isLt,decide_true,Bool.true_and] using one
    simpa only [BitVec.not_not] using factor_complement_of_degree_one s (~~~x) dist eq

private theorem parity_cycle (J : Incidence G) (x y : BitVec m) (h : parity G x = parity G y) :
    G.IsCycle (x ^^^ y) := by
  intro s hs
  obtain ⟨v,rfl⟩ := List.mem_iff_get.mp hs
  apply even_at (J.distinct _ hs)
  simp only [BitVec.getLsbD_xor]
  have rule : ∀ a b c d e f : Bool,
      (if a then (1:F₂) else 0) + ((if b then 1 else 0) + ((if c then 1 else 0) + 0)) =
      (if d then 1 else 0) + ((if e then 1 else 0) + ((if f then 1 else 0) + 0)) →
      ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f)) = false := by decide
  exact rule _ _ _ _ _ _ (congrFun h v)

/-- The graph cycle space has at least 2^(E-V+1) elements. We keep the
identity multiplicative to avoid natural subtraction. A spare bit at the
distinguished vertex is recovered by summing the entire parity vector. -/
theorem cycle_lower_bound (J : Incidence G) (v₀ : Fin G.stars.length) :
    2^m * 2 ≤ 2^G.stars.length * Nat.card G.Cycle := by
  let r := Function.invFun (parity G)
  have h (x : BitVec m) : parity G x = parity G (r (parity G x)) :=
    (Function.invFun_eq ⟨x,rfl⟩).symm
  let enc (x : BitVec m × F₂) : (Fin G.stars.length → F₂) × G.Cycle :=
    (fun v => parity G x.1 v + if v = v₀ then x.2 else 0,
      ⟨_,parity_cycle J x.1 (r (parity G x.1)) (h x.1)⟩)
  have sum (x : BitVec m × F₂) : ∑ v, (enc x).1 v = x.2 := by
    simp [enc,Finset.sum_add_distrib,parity_sum J]
  have inj : Function.Injective enc := by
    rintro ⟨x,a⟩ ⟨y,b⟩ eq
    have ab : a = b := (sum (x,a)).symm.trans (by rw [eq,sum])
    subst b
    have same : parity G x = parity G y := funext fun v =>
      add_right_cancel (b := if v = v₀ then a else 0) (congrFun (congrArg Prod.fst eq) v)
    have bits : x ^^^ r (parity G x) = y ^^^ r (parity G y) :=
      congrArg (fun p => p.2.val) eq
    rw [same] at bits
    exact Prod.ext ((BitVec.xor_left_inj _).mp bits) rfl
  let _ : Finite G.Cycle := Finite.of_injective (fun x : G.Cycle => x.val.toFin)
    (fun _ _ h => Subtype.ext (BitVec.eq_of_toNat_eq (congrArg Fin.val h)))
  have count := Nat.card_le_card_of_injective enc inj
  have bits : Nat.card (BitVec m) = 2^m := by
    let e : BitVec m ≃ Fin (2^m) := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
    exact (Nat.card_congr e).trans (Nat.card_fin _)
  simpa only [Nat.card_prod,Nat.card_fun,bits,Nat.card_fin,Nat.card_zmod] using count

end HomologicalSnark.Singular
end

end CycleDimension

section EmbeddedGeneration

/-! Generation of the ambient first singular group for every cellular
cubic graph drawing. -/

open CategoryTheory Set
open scoped Classical
noncomputable section
namespace HomologicalSnark.Singular
open Presentation
open EmbeddingFaces (Face region Plane)

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [CompactSpace X] [ConnectedSpace X]
  {G : Presentation m} (J : Incidence G) (g : realization J ⟶ X) (inj : Function.Injective g)

include inj

theorem embedded_cycle_count [Nonempty (Fin m)]
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    {n : ℕ} (f : Fin (n+1) ≃ Face (range g)) :
    Nat.card G.Cycle = 2^(Module.finrank F₂ (H₁ X)+n) := by
  obtain ⟨_,small,_,_,_,euler⟩ := cellular_embedding (Edmonds.loopless J) g inj disk
  have size := (Nat.card_congr f.symm).trans (Nat.card_fin _)
  rw [size,Fintype.card_fin,Fintype.card_fin] at euler
  let e := (Module.finBasis F₂ (H₁ X)).equivFun.toEquiv
  let _ : Finite (H₁ X) := Finite.of_injective e e.injective
  apply le_antisymm
  · obtain ⟨q,hq⟩ := degree_coordinates J g inj f disk
    let p (x : G.Cycle) := (factorClass ((graphDrawing J).map g) x,q x)
    have injective : Function.Injective p := by
      intro x y h
      have h2 : q x = q y := congrArg Prod.snd h
      apply Subtype.ext
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      exact hq x y (congrArg Prod.fst h) ⟨i,hi⟩ 0 (by intro a _; rw [h2,sub_self])
    have card := Nat.card_le_card_of_injective p injective
    rw [Nat.card_prod,Nat.card_congr e,Nat.card_fun,Nat.card_fun,Nat.card_zmod,
      Nat.card_fin,Nat.card_fin,← pow_add] at card
    exact card
  · obtain ⟨b⟩ := ‹Nonempty (Fin m)›
    have low := cycle_lower_bound J (J.ends b 0)
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^G.stars.length by positivity)
    rw [← pow_add,show G.stars.length + (Module.finrank F₂ (H₁ X)+n) = m+1 by omega,pow_succ]
    exact low

/-- No face map, cellular-chain comparison, connectedness of the graph
or assumed Euler identity is needed. -/
theorem cellular_generates [Nonempty (Fin m)]
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    Function.Surjective (factorClass ((graphDrawing J).map g)) := by
  obtain ⟨fin,small,_⟩ := cellular_embedding (Edmonds.loopless J) g inj disk
  have pos := cellular_faces_pos (Edmonds.loopless J) g inj disk
  let n := Nat.card (Face (range g)) - 1
  have card : Nat.card (Face (range g)) = n+1 := by unfold n; omega
  let f := (Finite.equivFinOfCardEq card).symm
  obtain ⟨p,hp,_⟩ := cycle_bijection J g inj f disk (embedded_cycle_count J g inj disk f)
  intro y
  exact ⟨p.symm (y,0),by rw [← hp,p.apply_symm_apply]⟩

end HomologicalSnark.Singular
end

end EmbeddedGeneration
