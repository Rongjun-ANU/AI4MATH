import HomologicalSnark.FlowerRotation
import HomologicalSnark.FlowerHomology

/-! The two facial walks of the explicit Flower rotation and their edge boundary.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerRotation
open FlowerCells FlowerCells.Cellular Port

/-- The Boolean face labels distinguish exactly the two orbits of the face step. -/
theorem same_face_iff_onB (x y : Face n) : x = y ↔ onB x = onB y := by
  constructor
  · exact congrArg onB
  · rcases (two_faces n).2 x with rfl|rfl <;> rcases (two_faces n).2 y with rfl|rfl <;>
      intro eq <;> first | rfl | contradiction

def dartSides (i : Petal n) (t : Port) : Side Bool :=
  (onB (face i t),onB (face (mate (i,t)).1 (mate (i,t)).2))

private def pattern : Cellular.Petal Bool :=
  ⟨⟨(true,false),(false,false),(false,false)⟩,
   ⟨(false,false),(false,false),(false,false)⟩⟩

def twoFaceMap (n : Nat) : FaceMap (n+1) Bool where
  petals := List.replicate (n+1) pattern
  count := List.length_replicate
  start := pattern.link
  vertices := by
    have allSame : Triangle (false,false) (false,false) (false,false) :=
      ⟨false,false,false,.inl rfl,.inl rfl,.inl rfl⟩
    have atB : Triangle (true,false) (true,false) (false,false) :=
      ⟨false,true,false,.inr rfl,.inl rfl,.inl rfl⟩
    have corners : Corners pattern.link pattern := ⟨allSame,atB,allSame,allSame⟩
    have path (k : Nat) : Glued pattern.link (List.replicate k pattern) pattern.link := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ]; exact ⟨corners,ih⟩
    exact path (n+1)
  covers f := by
    refine ⟨pattern,by simp,?_⟩
    cases f <;> simp [pattern,Cellular.Petal.labels]

/-- All six edge-side pairs are read from the darts of the rotation, including
the exchanged c,d links across the last-to-first seam. -/
theorem twoFaceMap_incidence (i : Petal n) :
    (twoFaceMap n).petals[i.val]'(by rw [(twoFaceMap n).count]; exact i.isLt) =
      (⟨⟨dartSides i oB,dartSides i oC,dartSides i oD⟩,⟨dartSides i sB,dartSides i sC,dartSides i sD⟩⟩ :
        Cellular.Petal Bool) := by
  simp only [twoFaceMap,List.getElem_replicate]
  by_cases last : i.val = n <;> simp [dartSides,mate,last,pattern,onB,face]

theorem b_face_boundary (n : Nat) :
    (twoFaceMap n).boundary (fun f => decide (f = true)) = List.replicate (n+1) (⟨4,0⟩ : Cell) := by
  simp only [FaceMap.boundary,twoFaceMap,List.map_replicate]
  rfl

private theorem b_parity (k : Nat) :
    totalParity (List.replicate k (⟨4,0⟩ : Cell)) = decide (k%2 = 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,totalParity,ih]
    change ((true ^^ false) ^^ decide (k%2 = 1)) = decide ((k+1)%2 = 1)
    by_cases h : k%2 = 1
    · simp [h,show (k+1)%2 ≠ 1 by omega]
    · simp [h,show (k+1)%2 = 1 by omega]

theorem two_face_sum_free (n : Nat) (large : 5 ≤ n+1) (odd : (n+1)%2 = 1) :
    HasSumFreeImage (twoFaceMap n) := by
  apply (two_faces_sum_free_iff _ large odd true false (by decide) (by intro f; cases f <;> simp)).mpr
  rw [b_face_boundary,b_parity,decide_eq_true odd]

end HomologicalSnark.FlowerRotation
