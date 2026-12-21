import HomologicalSnark.SupportEuler

/-! Singular support counts for arbitrary loopless graph embeddings in
closed surfaces, built by adjoining their actual embedded intervals.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits TauCeti Topology Set
open scoped unitInterval

noncomputable section
namespace HomologicalSnark.SurfaceTopology

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace Plane M]

private theorem arc_top_injective (f : C(I,M)) (inj : Function.Injective f) :
    Function.Injective (res (singleton_subset_iff.mpr (mem_range_self (f := f) (0:I))) 2) := by
  let R (t : I) := res (singleton_subset_iff.mpr (mem_range_self (f := f) t)) 2
  intro x y eq
  let z := x - y
  let Z : Set I := {t | R t z = 0}
  have zero : (0:I) ∈ Z := by
    change R 0 (x-y) = 0
    rw [map_sub,sub_eq_zero]
    exact eq
  have localEq (t : I) : ∃ U : Set I, IsOpen U ∧ t ∈ U ∧ ∀ u ∈ U, (u ∈ Z ↔ t ∈ Z) := by
    obtain ⟨w,hw⟩ := (point_top (f t)).2 (R t z)
    let a := res (subset_univ (range f)) 2 w
    have atPoint : R t (z - a) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact (res_trans _ _ _ _).trans hw |>.symm
    obtain ⟨U,op,mem,van⟩ := locally_zero (z-a) (mem_range_self (f := f) t) atPoint
    refine ⟨f ⁻¹' U,op.preimage f.continuous,mem,fun u hu => ?_⟩
    have e : R u (z-a) = 0 := van {f u} _ (singleton_subset_iff.mpr hu)
    rw [map_sub,sub_eq_zero] at e
    have value : R u z = res (subset_univ {f u}) 2 w := e.trans (res_trans _ _ _ _)
    change R u z = 0 ↔ R t z = 0
    have iffZero (q : M) : res (subset_univ {q}) 2 w = 0 ↔ w = 0 := by
      constructor
      · intro h
        apply (point_top q).1
        rw [map_zero]
        exact h
      · rintro rfl
        exact map_zero (res (subset_univ {q}) 2).hom
    rw [value,← hw,iffZero,iffZero]
  have whole : Z = univ := by
    apply IsClopen.eq_univ _ ⟨0,zero⟩
    constructor
    · rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
      intro t ht
      obtain ⟨U,op,mem,h⟩ := localEq t
      exact ⟨U,fun u hu h' => ht ((h u hu).mp h'),op,mem⟩
    · rw [isOpen_iff_forall_mem_open]
      intro t ht
      obtain ⟨U,op,mem,h⟩ := localEq t
      exact ⟨U,fun u hu => (h u hu).mpr ht,op,mem⟩
  exact sub_eq_zero.mp (arc_detect f inj 2 z (fun t => show t ∈ Z from whole ▸ mem_univ t))

theorem support_arc (f : C(I,M)) (inj : Function.Injective f) : SupportCount (range f) 1 := by
  let r := res (singleton_subset_iff.mpr (mem_range_self (f := f) (0:I))) 2
  haveI : IsIso r := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨arc_top_injective f inj,restrict_point_onto _ (mem_range_self _) 2⟩
  haveI := (support_singleton (f 0)).top
  have z := arc_off_top f inj 1 (by decide)
  haveI := ModuleCat.subsingleton_of_isZero z
  refine ⟨arc_off_top f inj _ (by decide),inferInstance,finite_sub r,?_⟩
  have top : dim (supportH (range f) 2) = dim (supportH {f 0} 2) :=
    (asIso r).toLinearEquiv.finrank_eq
  have z₁ : dim (supportH (range f) 1) = 0 := ModuleCat.finrank_eq_zero_of_isZero z
  have z₂ : dim (supportH {f 0} 1) = 0 := ModuleCat.finrank_eq_zero_of_isZero (point_off _ 1 (by decide))
  simpa only [top,z₁,z₂] using (support_singleton (f 0)).count

theorem support_vertices (s : Finset M) :
    SupportCount (s : Set M) s.card ∧ IsZero (supportH (s : Set M) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty,Finset.card_empty,Nat.cast_zero]
    exact ⟨support_empty,isZero_localHomology_empty coeff 1⟩
  | @insert x s out ih =>
    have empty : {x} ∩ (s : Set M) = ∅ := by simp [out]
    have c := s.finite_toSet.isClosed
    have lo : IsZero (supportH ({x} ∩ (s : Set M)) 1) := by
      rw [empty]; exact isZero_localHomology_empty _ _
    have hi : IsZero (supportH ({x} ∩ (s : Set M)) 2) := by
      rw [empty]; exact isZero_localHomology_empty _ _
    rw [Finset.coe_insert,← singleton_union,Finset.card_insert_of_notMem out]
    constructor
    · convert support_union isClosed_singleton c (support_singleton x) ih.1
        (show SupportCount ({x} ∩ (s : Set M)) 0 by rw [empty]; exact support_empty) lo using 1
      push_cast; ring
    · exact isZero_localHomology_union isClosed_singleton c (point_off x 1 (by decide)) ih.2 hi

/-- An embedded graph given by its vertices and closed edge arcs. The only
intersection requirements are that endpoints lie at vertices, no other point
of an edge is a vertex, and different edges meet only at vertices. -/
structure EmbeddedArcs (M : Type) [TopologicalSpace M] (V E : Type) where
  vertex : V → M
  vertex_inj : Function.Injective vertex
  edge : E → C(I,M)
  edge_inj : ∀ e, Function.Injective (edge e)
  endpoints : ∀ e, range vertex ∩ range (edge e) = {edge e 0,edge e 1}
  meet : ∀ e e', e ≠ e' → range (edge e) ∩ range (edge e') ⊆ range vertex

namespace EmbeddedArcs
variable {V E : Type} (D : EmbeddedArcs M V E)

def drawing (s : Finset E) : Set M := range D.vertex ∪ ⋃ e ∈ s, range (D.edge e)

variable [Fintype V]

theorem closed_drawing (s : Finset E) : IsClosed (D.drawing s) :=
  (finite_range D.vertex).isClosed.union (s.finite_toSet.isClosed_biUnion
    fun e _ => (isCompact_range (D.edge e).continuous).isClosed)

theorem graph_count (s : Finset E) : SupportCount (D.drawing s) (Fintype.card V - (s.card : ℤ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have z := (support_vertices (Finset.univ.image D.vertex)).1
    rw [Finset.card_image_of_injective _ D.vertex_inj] at z
    simpa [drawing] using z
  | @insert e s he ih =>
    have union : D.drawing (insert e s) = D.drawing s ∪ range (D.edge e) := by
      simp [drawing,union_assoc,union_comm,union_left_comm]
    let ends : Finset M := {D.edge e 0,D.edge e 1}
    have size : ends.card = 2 := Finset.card_pair ((D.edge_inj e).ne zero_ne_one)
    have eq : D.drawing s ∩ range (D.edge e) = (ends : Set M) := by
      have pair : (ends : Set M) = {D.edge e 0,D.edge e 1} := by simp [ends]
      rw [pair,← D.endpoints]
      apply Set.Subset.antisymm _ (inter_subset_inter_left _ (subset_union_left))
      rintro x ⟨h,hx⟩
      refine ⟨?_,hx⟩
      rcases h with hv|h
      · exact hv
      obtain ⟨e',h⟩ := mem_iUnion.mp h
      obtain ⟨hs,h'⟩ := mem_iUnion.mp h
      exact D.meet e e' (by rintro rfl; exact he hs) ⟨hx,h'⟩
    obtain ⟨count,off⟩ := support_vertices ends
    rw [← eq,size] at count
    rw [← eq] at off
    rw [union,Finset.card_insert_of_notMem he]
    convert support_union (D.closed_drawing s) (isCompact_range (D.edge e).continuous).isClosed
      ih (support_arc _ (D.edge_inj e)) count off using 1
    push_cast; ring

end EmbeddedArcs
end HomologicalSnark.SurfaceTopology
end
