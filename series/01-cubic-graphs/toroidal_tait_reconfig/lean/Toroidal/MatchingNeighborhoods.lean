import Toroidal.GraphHomology
import Mathlib.Topology.Separation.Hausdorff

namespace Toroidal.MatchingNeighborhoods
open Cellular Cellular.Rotation SingularCurves TopologicalGraph Set Topology Filter
open scoped Function
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] (M : Rotation V E) {S : TopCat.{0}} [T2Space S]
  (c : Tait M) (d : Dir) (p : V → S) (P : ∀ e, Path (p (Drawing.graphEnds M e false)) (p (Drawing.graphEnds M e true)))
  (embedded : IsEmbedding (realize (Drawing.graphEnds M) p P))

include embedded in
/-- The shared matching of an arbitrary topologically embedded Tait graph
has simultaneous pairwise disjoint open neighborhoods in the actual surface. -/
theorem disjoint_open_sets :
    ∃ U : {e : E // c.color e=d} → Set S, (∀ e, IsOpen (U e) ∧ range (P e.val)⊆U e) ∧
      Pairwise (fun e f => Disjoint (U e) (U f)) := by
  classical
  let N := {e : E // c.color e=d}
  let tr (e : N) := range (P e.val)
  have sep (e f : N) (different : e≠f) : Disjoint (tr e) (tr f) := by
    have distinct : e.val≠f.val := different ∘ Subtype.ext
    have separate (i j : Bool) : Drawing.graphEnds M e.val i≠Drawing.graphEnds M f.val j := by
      intro eq
      have h : (e,i)=(f,j) := c.matching_end_injective d eq
      exact different (congrArg Prod.fst h)
    have dis := disjoint_edges (Drawing.graphEnds M) distinct separate
    apply disjoint_left.mpr
    rintro x ⟨s,rfl⟩ ⟨t,h⟩
    have eq : edge (Drawing.graphEnds M) f.val t=edge (Drawing.graphEnds M) e.val s := embedded.injective h
    exact disjoint_left.mp dis (mem_range_self _) ⟨t,eq⟩
  have filters : Pairwise (fun e f : N => Disjoint (𝓝ˢ (tr e)) (𝓝ˢ (tr f))) := by
    intro e f ne
    have he := isCompact_range (P e.val).continuous
    have hf := isCompact_range (P f.val).continuous
    exact (SeparatedNhds.of_isCompact_isCompact_isClosed he hf hf.isClosed (sep e f ne)).disjoint_nhdsSet
  exact filters.exists_mem_filter_basis_of_disjoint (fun e => hasBasis_nhdsSet (tr e))
end
end Toroidal.MatchingNeighborhoods
