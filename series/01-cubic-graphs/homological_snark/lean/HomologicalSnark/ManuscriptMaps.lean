import HomologicalSnark.PetersenDescent
import HomologicalSnark.SurfaceSchema

/-! Continuous-map and genus consequences under the manuscript hypotheses.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set
noncomputable section
namespace HomologicalSnark.Singular
open Presentation BridgelessMatching CutDecomposition
open SurfaceTopology
open CellularBetti (handleWord)
open EmbeddingFaces (Face region)

/-- Theorem 3.1(b) for every continuous map, including non-injective maps.
The target may be any space with finite first mod-two Betti number at most three. -/
theorem cyclic_four_map {G : Presentation m} (J : Incidence G)
    (hb : CubicCuts.Bridgeless (edgeList J)) (conn : (supportGraph (edgeList J)).Connected)
    (cyc : CubicCuts.CyclicallyFourConnected (edgeList J)) (np : ¬ IsPetersen G)
    {Y : TopCat.{0}} (f : realization J ⟶ Y) [Module.Finite F₂ (H₁ Y)]
    (low : Module.finrank F₂ (H₁ Y) ≤ 3) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧
      factorClass ((graphDrawing J).map f) a + factorClass ((graphDrawing J).map f) b =
        factorClass ((graphDrawing J).map f) c :=
  graph_map_low_betti J (ActiveEdmonds.cyclic_four_odd_cover J hb conn cyc np) f low

variable {X : TopCat.{0}} [T2Space X] [ChartedSpace Plane X] [ConnectedSpace X] [CompactSpace X]

/-- Upper bound for every orientable cellular embedding in the handle model,
independently of sum-freeness. -/
theorem flower_genus_bound {k r : ℕ} [NeZero k] (large : 5 ≤ k)
    (D : PolygonSchema X (handleWord r))
    (g : FlowerSingular.realization k ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane) :
    2*r + Nat.card (Face (range g)) = 2*k + 2 ∧ r ≤ k := by
  obtain ⟨_,_,pos,count⟩ := flower_embedding_betti large g inj disk
  have betti : Module.finrank F₂ (H₁ X) = 2*r := D.handles.2
  omega

theorem blanusa_cover {G : Presentation 27} (which : G = blanusaOne ∨ G = blanusaTwo) :
    OddMatchingCover G := by
  by_contra h
  have rank := (rank_one_iff_no_odd_matching_cover G).mpr h
  rcases which with rfl|rfl
  · have := blanusaOne_rank.2.2 1 (by decide) rank.2.1
    omega
  · have := blanusaTwo_rank.2.2 1 (by decide) rank.2.1
    omega

/-- A genus bound for arbitrary handle surfaces and arbitrary cellular
embeddings of either labelled Blanusa graph. -/
theorem blanusa_genus_bounds {G : Presentation 27} (which : G = blanusaOne ∨ G = blanusaTwo)
    {r : ℕ} (D : PolygonSchema X (handleWord r)) (J : Incidence G)
    (g : realization J ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (sf : ∀ a b c : G.Cycle, G.Factor a.val → G.Factor b.val → G.Factor c.val →
      factorClass ((graphDrawing J).map g) a + factorClass ((graphDrawing J).map g) b ≠
        factorClass ((graphDrawing J).map g) c) :
    2*r + Nat.card (Face (range g)) = 11 ∧ 3 ≤ r ∧ r ≤ 5 := by
  have betti : Module.finrank F₂ (H₁ X) = 2*r := D.handles.2
  obtain ⟨_,fin,count⟩ := blanusa_embedding_betti which J g inj disk
  have pos := cellular_faces_pos (Edmonds.loopless J) g inj disk
  refine ⟨by omega,?_,by omega⟩
  by_contra! small
  haveI : Module.Finite F₂ (H₁ X) := fin
  by_cases two : r = 2
  · obtain ⟨a,b,c,ha,hb,hc,eq⟩ := blanusa_cellular_embedding which J g inj disk (by omega)
    exact sf a b c ha hb hc eq
  obtain ⟨a,b,c,ha,hb,hc,eq⟩ := graph_map_low_betti J (blanusa_cover which) g (by omega)
  exact sf a b c ha hb hc eq

end HomologicalSnark.Singular
end
