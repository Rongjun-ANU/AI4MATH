/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Stack
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff

/-! The quotient topology on the rectangular models and the subspace
topology on the cone give honest embeddings over the reals. -/
namespace JFlat.PL
open Topology Set JFlat.Disk.Cells
noncomputable section

instance : TopologicalSpace Arm := ⊥
instance : DiscreteTopology Arm := ⟨rfl⟩
instance : Fintype Arm := ⟨{.east,.north,.south}, by intro i; cases i <;> simp⟩
instance : TopologicalSpace Sheet := ⊥
instance : DiscreteTopology Sheet := ⟨rfl⟩
instance : Fintype Sheet :=
  ⟨{.leftTop,.leftBase,.bridge,.rightTop,.rightBase},by intro i; cases i <;> simp⟩
instance : CompactSpace (Segment ℝ) := inferInstanceAs (CompactSpace (Icc (0:ℝ) 1))

theorem closed_sew {U V : Type} [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace V] [T2Space V] {r : U → U → Prop} {f : U → V}
    (hf : Continuous f) (e : ∀ a b, f a = f b ↔ r a b) :
    IsClosedEmbedding (sew f e) := by
  apply Continuous.isClosedEmbedding _ (sew f e).injective
  exact continuous_quot_lift (fun a b h => (e a b).mpr h) hf

theorem simple_cont : Continuous (simple (K:=ℝ)) := by
  change Continuous (fun x : Rect ℝ => (x.1.val+x.1.val-1,(0:ℝ),x.2.val))
  fun_prop

theorem triod_cont : Continuous (triodPlacement (K:=ℝ)) := by
  have h : Continuous (atY (K:=ℝ)) := by
    rw [continuous_prod_of_discrete_left]
    intro a
    cases a <;> simp only [atY,theta] <;> fun_prop
  exact (closed_sew h (fun x y => theta_contact x.1 y.1) (r:=sameY)).continuous

theorem double_cont : Continuous (doublePlacement (K:=ℝ)) := by
  have h : Continuous (atH (K:=ℝ)) := by
    rw [continuous_prod_of_discrete_left]
    intro a
    cases a <;> simp only [atH,square] <;> fun_prop
  exact (closed_sew h (fun x y => square_contact x.1 y.1 x.2.1.property y.2.1.property)
    (r:=sameH)).continuous

namespace Tetra

instance : TopologicalSpace (Pages ℝ) := by unfold Pages; infer_instance

theorem page_compact : IsCompact {p : Coord ℝ | valid p ∧
    ∃ i j : Corner, i ≠ j ∧ supported {i,j} p} := by
  have bound : IsCompact {p : Coord ℝ | ∀ i, p i ∈ Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (s:=fun _ : Corner => Icc (0:ℝ) 1) fun _ => isCompact_Icc
  refine bound.of_isClosed_subset ?_ ?_
  · have hv : IsClosed {p : Coord ℝ | valid p} := by
      change IsClosed ({p : Coord ℝ | ∀ i, 0 ≤ p i} ∩ {p : Coord ℝ | ∑ i, p i ≤ 1})
      refine IsClosed.inter ?_ ?_
      · rw [ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      · exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    change IsClosed ({p : Coord ℝ | valid p} ∩
      {p : Coord ℝ | ∃ i j : Corner, i ≠ j ∧ supported {i,j} p})
    refine hv.inter ?_
    simp only [ofPred_exists]
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iUnion_of_finite
    intro j
    by_cases h : i = j
    · simp [h]
    simp only [h,ne_eq,not_false_eq_true,true_and,supported,ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply k) continuous_const
  · intro p h i
    exact ⟨h.1.1 i,(Finset.single_le_sum (f:=p) (fun k _ => h.1.1 k)
      (Finset.mem_univ i)).trans h.1.2⟩

instance : CompactSpace (Pages ℝ) := isCompact_iff_compactSpace.mp page_compact

theorem place_cont : Continuous (place (K:=ℝ)) := by
  have hc : Continuous (cone (K:=ℝ)) := by
    apply continuous_pi
    intro i
    unfold cone depth
    fun_prop
  have h : Continuous (xyz (K:=ℝ)) := by unfold xyz; fun_prop
  exact h.comp (hc.comp (show Continuous (fun p : Pages ℝ => p.val) from continuous_subtype_val))

end Tetra

instance localTopology (t : Tile) : TopologicalSpace (Local ℝ t) := by
  cases t <;> simp only [Local] <;> infer_instance

instance localCompact (t : Tile) : CompactSpace (Local ℝ t) := by
  cases t <;> simp only [Local] <;> infer_instance

theorem template_embedding (t : Tile) : IsClosedEmbedding (placement (K:=ℝ) t) := by
  apply Continuous.isClosedEmbedding _ (placement t).injective
  cases t with
  | disk => exact simple_cont
  | triod => exact triod_cont
  | double => exact double_cont
  | tetra => exact Tetra.place_cont

end
end JFlat.PL
