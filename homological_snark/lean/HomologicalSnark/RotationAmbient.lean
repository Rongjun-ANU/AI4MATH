import HomologicalSnark.RotationCharts
import HomologicalSnark.EmbeddingBetti

/-! Ambient singular Betti numbers of the actual compact charted rotation quotients.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory Set
noncomputable section
namespace HomologicalSnark
open Singular Singular.EmbeddingFaces Singular.OrientedPolygons

namespace FlowerRotation
open FlowerSingular

@[instance_reducible] def two_face_charts (n : ℕ) (large : 5 ≤ n+1) :
    ChartedSpace Plane (Fan.surface (ends (n+1)) (polygons n)) :=
  Fan.charted (flower_loopless large) (polygon_corners n) (polygon_pos n) (polygon_stars n)

/-- First singular Betti number of the ambient two-face Flower realization. -/
theorem two_face_ambient (n : ℕ) (large : 5 ≤ n+1) :
    let X := Fan.surface (ends (n+1)) (polygons n)
    let g := Fan.embedGraph (ends (n+1)) (polygons n)
    Module.Finite F₂ (H₁ X) ∧ Nat.card (EmbeddingFaces.Face (range g)) = 2 ∧
      Module.finrank F₂ (H₁ X) = 2 * (n+1) := by
  let R := two_face_embedding n
  let := R.compactSpace
  let := R.connectedSpace
  let := R.t2Space
  let := two_face_charts n large
  let g := Fan.embedGraph (ends (n+1)) (polygons n)
  have count : Nat.card (EmbeddingFaces.Face (range g)) = 2 :=
    (Nat.card_congr R.faces.some.symm).trans (by simp)
  obtain ⟨_,fin,_,h⟩ := flower_embedding_betti large g R.embedding.isEmbedding.injective
    (fun t => (R.disks t).some)
  rw [count] at h
  exact ⟨fin,count,Nat.add_right_cancel h⟩

end FlowerRotation

namespace Singular.Rotation
open Rotations

@[instance_reducible] def first_charts (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 7 9)) :
    ChartedSpace Plane (Fan.surface firstIncidence.ends (scheme w rfl h)) :=
  Fan.charted (Edmonds.loopless firstIncidence) (first_corners w h)
    (scheme_pos w rfl h) (first_stars w h)

@[instance_reducible] def second_charts (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 2 3)) :
    ChartedSpace Plane (Fan.surface secondIncidence.ends (scheme w rfl h)) :=
  Fan.charted (Edmonds.loopless secondIncidence) (second_corners w h)
    (scheme_pos w rfl h) (second_stars w h)

def Ambient {G : Presentation 27} (J : EdgeIncidence G) (w : Rotations.Rotation)
    {es} (len : es.length = 27) (h : w.Traces es) : Prop :=
  let X := Fan.surface J.ends (scheme w len h)
  let g := Fan.embedGraph J.ends (scheme w len h)
  Module.Finite F₂ (H₁ X) ∧ Nat.card (EmbeddingFaces.Face (range g)) = w.faces.length ∧
    Module.finrank F₂ (H₁ X) + w.faces.length = 11

private theorem ambient {G : Presentation 27} (which : G = blanusaOne ∨ G = blanusaTwo)
    (J : EdgeIncidence G) (w : Rotations.Rotation) {es} (len : es.length = 27) (h : w.Traces es)
    (R : Fan.Realization J.ends (scheme w len h))
    (charts : ChartedSpace Plane (Fan.surface J.ends (scheme w len h))) :
    Ambient J w len h := by
  let := R.compactSpace
  let := R.connectedSpace
  let := R.t2Space
  let := charts
  let g := Fan.embedGraph J.ends (scheme w len h)
  have count : Nat.card (EmbeddingFaces.Face (range g)) = w.faces.length :=
    (Nat.card_congr R.faces.some.symm).trans (Nat.card_fin _)
  obtain ⟨_,fin,eq⟩ := blanusa_embedding_betti which J g R.embedding.isEmbedding.injective
    (fun t => (R.disks t).some)
  rw [count] at eq
  exact ⟨fin,count,eq⟩

theorem first_ambient (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 7 9)) :
    Ambient firstIncidence w rfl h :=
  ambient (.inl rfl) firstIncidence w rfl h (first_embedding w h) (first_charts w h)

theorem second_ambient (w : Rotations.Rotation) (h : w.Traces (blanusaEdges 2 3)) :
    Ambient secondIncidence w rfl h :=
  ambient (.inr rfl) secondIncidence w rfl h (second_embedding w h) (second_charts w h)

theorem explicit_ambient_ranks :
    Module.finrank F₂ (H₁ (Fan.surface firstIncidence.ends (scheme first rfl first_rotation.1))) = 6 ∧
    Module.finrank F₂ (H₁ (Fan.surface secondIncidence.ends (scheme second rfl second_rotation.1))) = 8 := by
  have a := (first_ambient first first_rotation.1).2.2
  have b := (second_ambient second second_rotation.1).2.2
  have ca := first_rotation.2.1
  have cb := second_rotation.2.1
  omega

end Singular.Rotation
end HomologicalSnark
