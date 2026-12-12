import HomologicalSnark.FlowerPolygon
import HomologicalSnark.RotationGenus

/-! The two-face necessity for orientable Flower rotations, from dart
permutations and singular homology. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Singular.OrientedPolygons
open Equiv Equiv.Perm

/-- On a cubic rotation the vertex permutation is a product of 3-cycles.
If the edge count is even, its product with edge reversal cannot be one face. -/
theorem no_single_face [Fintype E] [DecidableEq E] [Nonempty E] (S : SideLists E (Fin 1))
    (evenEdges : Even (Fintype.card E)) (cubic : (successor S * reverseDart E)^3 = 1) : False := by
  let pos (i : Fin (S.length 0)) : Σ f : Fin 1, Fin (S.length f) := ⟨0,i⟩
  let idx := Equiv.ofBijective pos (show Function.Bijective pos from ⟨
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2,by
      rintro ⟨f,i⟩
      have zero : f = 0 := Subsingleton.elim _ _
      subst f
      exact ⟨i,rfl⟩⟩)
  let e := idx.trans S.side
  have card : S.length 0 = Fintype.card E * 2 := by simpa using Fintype.card_congr e
  have rotationSign := sign_eq_sign_of_equiv (finRotate (S.length 0)) (successor S) e (by
    intro i
    change S.side ⟨0,finRotate _ i⟩ = successor S (S.side ⟨0,i⟩)
    simp [successor])
  have oddLength : Odd (S.length 0 - 1) := by
    have := Fintype.card_pos (α := E)
    exact ⟨Fintype.card E - 1,by omega⟩
  rw [sign_finRotate,oddLength.neg_one_pow] at rotationSign
  have reverseSign : sign (reverseDart E) = 1 := by
    rw [reverseDart,sign_prodCongrRight]
    simp [sign_swap (by decide : (0 : Fin 2) ≠ 1),evenEdges.neg_one_pow]
  have vertexSign : sign (successor S * reverseDart E)^3 = 1 := by
    rw [← map_pow,cubic,map_one]
  rw [map_mul,reverseSign,mul_one,← rotationSign] at vertexSign
  exact (by decide : (-1 : ℤˣ)^3 ≠ 1) vertexSign

end HomologicalSnark.Singular.OrientedPolygons

namespace HomologicalSnark.FlowerSingular
open FlowerCells FlowerCells.Cellular Singular Singular.OrientedPolygons

/-- In every oriented Flower polygon presentation whose local turns are cubic,
sum-freeness in singular homology forces exactly two faces. -/
theorem flower_rotation_face_count {k n : Nat} [NeZero k] (S : SideLists (Edge k) (Fin n))
    (M : FaceMap k (Fin n)) (labels : ∀ s, label S s = faceLabel M s)
    (cubic : (successor S * reverseDart (Edge k))^3 = 1) (large : 5 ≤ k) (odd : k%2 = 1) :
    let g := Polygon.graphMap (interval (ends k)) (successor S) forward
    (∀ a b c : Space k, Factor a.val → Factor b.val → Factor c.val →
      flowerClass g a + flowerClass g b ≠ flowerClass g c) → n = 2 := by
  intro g sf
  have bound := flower_face_bound M large odd ((flower_sum_free_iff_polygon S M labels).mp sf)
  have pos := M.start.b.1.isLt
  have ne : n ≠ 1 := by
    rintro rfl
    apply no_single_face S _ cubic
    refine ⟨k*3,?_⟩
    simp [Edge,Fintype.card_prod]
    omega
  omega

end HomologicalSnark.FlowerSingular
