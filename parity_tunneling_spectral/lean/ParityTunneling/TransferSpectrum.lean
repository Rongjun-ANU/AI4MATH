import ParityTunneling.FiveFold
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.NormCharpoly
import Mathlib.Tactic.Ring

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The first character of the actual two-belt transfer is conjugate by a
diagonal matrix of phases to an integral symmetric matrix. -/

namespace ParityTunneling.FiveFold
open Matrix Polynomial

/-- The entry is evaluated on the coordinate input to the signed belt transfer. -/
def characterMatrix : Matrix Index Index ℂ := fun i j =>
  ⟨(characterEntry i j).1, (characterEntry i j).2⟩

private def imaginaryPhase (i : Index) : Bool :=
  #[false,true,true,false,false,true,false,true,false,true,false,true,true,false,true,false,
    false,true,false,true][i.val]!

private def integralMatrix : Matrix Index Index ℤ := fun i j =>
  let z := characterEntry i j
  if imaginaryPhase i = imaginaryPhase j then z.1 else if imaginaryPhase i then z.2 else -z.2

private def printedMatrix : Matrix Index Index ℤ :=
  !![-4, 2, 2, -1, -2, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0, -1, 2, 2, 0;
     2, -4, -2, 0, 2, -1, 0, 0, 0, 0, 0, 0, -1, 2, 2, 0, 0, -2, -2, 0;
     2, -2, -6, 2, 4, -2, -2, -1, 0, 2, 0, 0, 0, 0, 2, -2, 0, -1, -2, 2;
     -1, 0, 2, -4, -2, 2, 2, 2, -1, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     -2, 2, 4, -2, -6, 2, 2, 0, 0, -2, -1, 0, 0, -1, -2, 2, 0, 0, 2, -2;
     0, -1, -2, 2, 2, -4, -2, -2, 0, 2, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, -2, 2, 2, -2, -6, -2, 0, 4, 2, 0, 2, -1, 0, -2, -2, 0, -1, 2;
     0, 0, -1, 2, 0, -2, -2, -6, 2, 2, 4, -2, 2, -2, -1, 0, -2, 2, 0, 0;
     0, 0, 0, -1, 0, 0, 0, 2, -4, 0, -2, 2, 0, 2, 2, -1, 0, -2, -2, 0;
     0, 0, 2, -2, -2, 2, 4, 2, 0, -6, -2, 0, -2, 0, -1, 2, 2, -1, 0, -2;
     0, 0, 0, -2, -1, 2, 2, 4, -2, -2, -6, 2, -2, 2, 0, 0, 2, -2, -1, 0;
     0, 0, 0, 0, 0, -1, 0, -2, 2, 0, 2, -4, 0, -2, -2, 0, 0, 2, 2, -1;
     0, -1, 0, 0, 0, 0, 2, 2, 0, -2, -2, 0, -4, 2, 0, 0, 2, -2, 0, -1;
     -2, 2, 0, 0, -1, 0, -1, -2, 2, 0, 2, -2, 2, -6, -2, 0, -2, 4, 2, 0;
     -2, 2, 2, 0, -2, 0, 0, -1, 2, -1, 0, -2, 0, -2, -6, 2, 0, 2, 4, -2;
     0, 0, -2, 0, 2, 0, -2, 0, -1, 2, 0, 0, 0, 0, 2, -4, -1, 0, -2, 2;
     -1, 0, 0, 0, 0, 0, -2, -2, 0, 2, 2, 0, 2, -2, 0, -1, -4, 2, 0, 0;
     2, -2, -1, 0, 0, 0, 0, 2, -2, -1, -2, 2, -2, 4, 2, 0, 2, -6, -2, 0;
     2, -2, -2, 0, 2, 0, -1, 0, -2, 0, -1, 2, 0, 2, 4, -2, 0, -2, -6, 2;
     0, 0, 2, 0, -2, 0, 2, 0, 0, -2, 0, -1, -1, 0, -2, 2, 0, 0, 2, -4]

/-- This comparison checks all entries against the two successive belt enumerations. -/
private theorem entries_agree : integralMatrix = printedMatrix := by
  have h : (List.finRange 20).all (fun i => (List.finRange 20).all
      (fun j => integralMatrix i j == printedMatrix i j)) = true := by native_decide
  funext i j
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp))

private noncomputable def factors {R : Type*} [CommRing R] : Polynomial R :=
  (X+4)^2 * (X^2+3*X+1)^4 * (X^2+7*X+1)^2 * (X^2+12*X+16) * (X^2+27*X+81)^2

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem integral_charpoly : integralMatrix.charpoly = factors := by
  rw [entries_agree]
  unfold printedMatrix factors
  eval_charpoly

theorem character_hermitian : characterMatrix.IsHermitian := by
  have transpose : ∀ i j : Index, (characterEntry j i).1 = (characterEntry i j).1 ∧
      -(characterEntry j i).2 = (characterEntry i j).2 := by native_decide
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · change ((characterEntry j i).1 : ℝ) = ((characterEntry i j).1 : ℝ)
    exact_mod_cast (transpose i j).1
  · change -((characterEntry j i).2 : ℝ) = ((characterEntry i j).2 : ℝ)
    exact_mod_cast (transpose i j).2

/-- The characteristic polynomial over the complex numbers, with the
integer factors of Theorem 4.2 and their algebraic multiplicities. -/
theorem character_charpoly :
    characterMatrix.charpoly = (X+4)^2 * (X^2+3*X+1)^4 *
      (X^2+7*X+1)^2 * (X^2+12*X+16) * (X^2+27*X+81)^2 := by
  let phase : Index → ℂ := fun i => if imaginaryPhase i then Complex.I else 1
  have rows : ∀ i j : Index, characterEntry i j =
      (if imaginaryPhase i = imaginaryPhase j then (integralMatrix i j, 0)
       else if imaginaryPhase i then (0,integralMatrix i j) else (0,-integralMatrix i j)) := by
    native_decide
  have det : (Matrix.diagonal phase).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp [phase,apply_ite (· ≠ (0:ℂ))]
  have similar : characterMatrix * Matrix.diagonal phase =
      Matrix.diagonal phase * integralMatrix.map (Int.castRingHom ℂ) := by
    ext i j : 1
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    rcases Bool.eq_false_or_eq_true (imaginaryPhase i) with hi|hi <;>
      rcases Bool.eq_false_or_eq_true (imaginaryPhase j) with hj|hj <;>
      apply Complex.ext <;>
      simp [phase,characterMatrix,rows i j,hi,hj,Matrix.map_apply]
  rw [Matrix.charpoly_eq_of_mul_eq_mul det similar,Matrix.charpoly_map,integral_charpoly]
  simp [factors]

end ParityTunneling.FiveFold
