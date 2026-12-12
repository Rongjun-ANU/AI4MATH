import HomologicalSnark.AmbientBetti
import HomologicalSnark.SurfaceComparison

/-! Consequences of intrinsic face counts, without a facial walk as input.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set

namespace HomologicalSnark.SurfaceTopology
open HomologicalSnark.Singular.EmbeddingFaces
open HomologicalSnark.FlowerSingular HomologicalSnark.FlowerCells

variable {X : TopCat.{0}} [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]

/-- The count only uses the number of arcs and vertices. In particular, the
target of every cellular Flower embedding admits such a drawing. -/
theorem flower_betti {k : ℕ} (D : EmbeddedArcs X (Vertex k) (Edge k))
    (disk : ∀ t : Face (D.drawing Finset.univ), region (D.drawing Finset.univ) t ≃ₜ Plane) :
    Finite (Face (D.drawing Finset.univ)) ∧ Module.Finite F₂ (H₁ X) ∧
      Module.finrank F₂ (H₁ X) + Nat.card (Face (D.drawing Finset.univ)) = 2*k + 2 := by
  obtain ⟨fin,rank,_,_,e⟩ := cellular_betti D disk
  have verts : Fintype.card (Vertex k) = 4*k := by simp [Vertex]; ring
  have edges : Fintype.card (Edge k) = 6*k := by simp [Edge]; ring
  rw [verts,edges] at e
  change Module.finrank F₂ (H₁ X) + _ + _ = _ at e
  exact ⟨fin,rank,by omega⟩

/-- Theorem 4.1(b), the three-face implication. The map to the target
can be any continuous map, including the cellular embedding itself. -/
theorem flower_disk_complement {k : ℕ} [NeZero k] (large : 5 ≤ k) (odd : k%2 = 1)
    (D : EmbeddedArcs X (Vertex k) (Edge k))
    (disk : ∀ t : Face (D.drawing Finset.univ), region (D.drawing Finset.univ) t ≃ₜ Plane)
    (many : 3 ≤ Nat.card (Face (D.drawing Finset.univ))) (f : realization k ⟶ X) :
    ∃ a b c : Space k, Factor a.val ∧ Factor b.val ∧ Factor c.val ∧
      flowerClass f a + flowerClass f b = flowerClass f c := by
  obtain ⟨_,fin,eq⟩ := flower_betti D disk
  apply flower_map_low_betti f large odd
  change Module.finrank F₂ (H₁ X) < 2*k
  omega

theorem blanusa_disk_count (D : EmbeddedArcs X (Fin 18) (Fin 27))
    (disk : ∀ t : Face (D.drawing Finset.univ), region (D.drawing Finset.univ) t ≃ₜ Plane) :
    Finite (Face (D.drawing Finset.univ)) ∧ Module.Finite F₂ (H₁ X) ∧
      Module.finrank F₂ (H₁ X) + Nat.card (Face (D.drawing Finset.univ)) = 11 := by
  obtain ⟨fin,rank,_,_,e⟩ := cellular_betti D disk
  rw [Fintype.card_fin,Fintype.card_fin] at e
  change Module.finrank F₂ (H₁ X) + _ + _ = _ at e
  exact ⟨fin,rank,by omega⟩

end HomologicalSnark.SurfaceTopology
