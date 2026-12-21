/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.K33
import JFlat.Linear

/-! A six-column factorization and a left inverse to a six-row
minor certify the rank of the actual 81 by 12 characteristic-101
matrix, independently of the executable elimination routine. -/
namespace JFlat.KCert

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

abbrev ArrayMat (m n : ℕ) := Matrix (Fin m) (Fin n) (ZMod 101)
def rows : Fin 6 → Fin 81 := ![0,1,2,9,10,11]
def cols : Fin 6 → Fin 12 := ![1,2,5,6,9,10]
def matrix : ArrayMat 81 12 :=
  Matrix.of fun i j => (((kVectors.getD i.val default).2.getD j.val 0 : ℕ) : ZMod 101)
def basisCols : ArrayMat 81 6 := matrix.submatrix id cols
def pad : ArrayMat 6 12 := Matrix.of fun i j => if cols i = j then 1 else 0
def inverse : ArrayMat 6 6 :=
  !![89,10,93,38,24,53; 99,95,77,53,39,53; 85,67,89,60,2,9;
     6,2,24,53,96,9; 34,16,12,60,32,39; 91,12,8,38,10,39]

def same {m n : ℕ} (a b : ArrayMat m n) :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (a i j = b i j)

theorem equal {m n : ℕ} {a b : ArrayMat m n} (h : same a b = true) : a = b := by
  ext i j
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i
    (List.mem_finRange i)) j (List.mem_finRange j))

def check := kVectors.length == 81 && kVectors.all (fun x => x.2.size == 12) &&
  same (basisCols * pad) matrix && same (inverse * matrix.submatrix rows cols) 1

theorem rank_replay : check = true := by native_decide

theorem rank_of_certificate (h : check = true) : matrix.rank = 6 := by
  have f := equal (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have g := equal (Bool.and_eq_true_iff.mp h).2
  apply Nat.le_antisymm
  · rw [← f]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · have u := Matrix.rank_mul_le_right inverse (matrix.submatrix rows cols)
    rw [g,Matrix.rank_one,Fintype.card_fin] at u
    exact u.trans (matrix.rank_submatrix_le rows cols)

theorem rank : matrix.rank = 6 := rank_of_certificate rank_replay

end JFlat.KCert
