import HomologicalSnark.KernelCensus

/-! Genus extrema on oriented polygonal surfaces. The Flower upper
bound applies even to embeddings with no polygon presentation supplied.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set Topology
open scoped Classical
noncomputable section

namespace HomologicalSnark.SurfaceSpectra
open Singular Singular.EmbeddingFaces Singular.OrientedPolygons Singular.Rotation
open FlowerSingular FlowerCells FlowerRotation PolygonGenus

variable {k r : ℕ} [NeZero k]

def FreeFlower {X : TopCat.{0}} (g : FlowerSingular.realization k ⟶ X) :=
  ∀ a b c : Space k, Factor a.val → Factor b.val → Factor c.val →
    flowerClass g a + flowerClass g b ≠ flowerClass g c

/-- The surface need only have the indicated Betti number. The embedding
itself is an injection with complementary components homeomorphic to the plane. -/
theorem flower_bound (large : 5 ≤ k) (odd : k%2 = 1)
    {X : TopCat.{0}} [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]
    (g : FlowerSingular.realization k ⟶ X) (inj : Function.Injective g)
    (disk : ∀ t : Face (range g), region (range g) t ≃ₜ Plane)
    (rank : Module.finrank F₂ (H₁ X) = 2*r) :
    r ≤ k ∧ (FreeFlower g → Nat.card (Face (range g)) = 2 ∧ r = k) := by
  obtain ⟨_,_,pos,euler⟩ := flower_embedding_betti large g inj disk
  refine ⟨by omega,fun sf => ?_⟩
  have options := flower_cellular_options large odd g inj disk sf
  omega

/-- The edge labels and directions of an oriented gluing on the Flower graph.
Each edge occurs in both directions in the polygons. -/
def OrientedFlower {X : TopCat.{0}} (g : FlowerSingular.realization k ⟶ X) :=
  ∃ (F : Type) (_ : Fintype F) (P : SideLists (FlowerSingular.Edge k) F),
    Fan.Corners (FlowerSingular.ends k) P ∧ (∀ f, 0 < P.length f) ∧
    ∃ i : Fan.surface (FlowerSingular.ends k) P ≅ X,
      g = Fan.embedGraph (FlowerSingular.ends k) P ≫ i.hom

/-- A cellular embedding of genus r. The flag requests a sum-free homology image. -/
def FlowerAt (k : ℕ) [NeZero k] (r : ℕ) (requireFree : Bool) : Prop :=
  ∃ (X : TopCat.{0}) (_ : T2Space X) (_ : CompactSpace X) (_ : ConnectedSpace X)
    (_ : ChartedSpace Plane X) (g : FlowerSingular.realization k ⟶ X),
    IsClosedEmbedding g ∧ (∀ t : Face (range g), Nonempty (region (range g) t ≃ₜ Plane)) ∧
    OrientedFlower g ∧ Module.finrank F₂ (H₁ X) = 2*r ∧ (requireFree = true → FreeFlower g)

theorem flower_attained (large : 5 ≤ k) (odd : k%2 = 1) (b : Bool) : FlowerAt k k b := by
  cases k with
  | zero => omega
  | succ n =>
    let R := two_face_embedding n
    refine ⟨Fan.surface (FlowerSingular.ends (n+1)) (polygons n),R.t2Space,R.compactSpace,
      R.connectedSpace,two_face_charts n large,_,R.embedding,R.disks,?_,
      (two_face_ambient n large).2.2,?_⟩
    · exact ⟨Bool,inferInstance,polygons n,polygon_corners n,polygon_pos n,
        CategoryTheory.Iso.refl _,by simp⟩
    · intro _
      have sf := two_face_singular_sum_free n large odd
      rw [← polygon_successor] at sf
      exact sf

/-- The orientable maximum and the entire sum-free genus spectrum. -/
theorem flower_extrema (large : 5 ≤ k) (odd : k%2 = 1) :
    IsGreatest {g : ℕ | FlowerAt k g false} k ∧ (∀ g : ℕ, FlowerAt k g true ↔ g = k) := by
  refine ⟨⟨flower_attained large odd false,?_⟩,?_⟩
  · rintro r ⟨X,haus,comp,conn,charts,g,embed,disks,_,rank,_⟩
    exact (flower_bound large odd g embed.isEmbedding.injective (fun t => (disks t).some) rank).1
  · intro r
    constructor
    · rintro ⟨X,haus,comp,conn,charts,g,embed,disks,_,rank,free⟩
      exact ((flower_bound large odd g embed.isEmbedding.injective
        (fun t => (disks t).some) rank).2 (free rfl)).2
    · rintro rfl
      exact flower_attained large odd true

/-- The corresponding minimum genera in Theorem 5.1(c). -/
theorem blanusa_minima :
    IsLeast {g : ℕ | SupportsPolygon firstIncidence g} 3 ∧
    IsLeast {g : ℕ | SupportsPolygon secondIncidence g} 4 := by
  refine ⟨⟨explicit_polygons.1,?_⟩,⟨explicit_polygons.2,?_⟩⟩
  · intro g hg
    have := (RotationMasks.first_polygonal g).mp hg
    omega
  · intro g hg
    have := (RotationMasks.second_polygonal g).mp hg
    omega

end HomologicalSnark.SurfaceSpectra
end
