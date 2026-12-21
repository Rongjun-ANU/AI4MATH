/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Bits
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod

namespace JFlat
open Module

abbrev F := ZMod 2
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) F

def digit (v i : ℕ) : F := if v.testBit i then 1 else 0
def decode (m n : ℕ) (a : Bits) : Mat m n := fun i j => digit (bitsAt a j.val) i.val

lemma digit_xor (x y i : ℕ) : digit (x ^^^ y) i = digit x i + digit y i := by
  unfold digit
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

lemma digit_sum (a : Bits) (v i : ℕ) (l : List (Fin n)) :
    digit (combine a v l) i =
    (l.map fun k => digit (bitsAt a k.val) i * digit v k.val).sum := by
  induction l with
  | nil => simp [combine, digit]
  | cons k l ih =>
    rw [combine, digit_xor, ih, List.map_cons, List.sum_cons]
    by_cases h : v.testBit k.val <;> simp [digit, h, bitsAt]

theorem product_sound {n p : ℕ} {a b : Bits} {e : ℕ → ℕ}
    (h : checkProduct n p a b e = true) (m : ℕ) :
    decode m n a * decode n p b = (fun i j => digit (e j.val) i.val : Mat m p) := by
  ext i j
  have t := (List.all_eq_true.mp h) j (List.mem_finRange j)
  have he : combine a (bitsAt b j.val) (List.finRange n) = e j.val := eq_of_beq t
  rw [Matrix.mul_apply, ← he, digit_sum, ← List.sum_toFinset _ (List.nodup_finRange n),
    List.toFinset_finRange]
  rfl

theorem product_matrix {n p : ℕ} {a b c : Bits}
    (h : checkProduct n p a b (bitsAt c) = true) (m : ℕ) :
    decode m n a * decode n p b = decode m p c := product_sound h m

theorem zero_sound {n p : ℕ} {a b : Bits} (h : prodZero n p a b = true) (m : ℕ) :
    decode m n a * decode n p b = 0 := by
  unfold prodZero at h
  rw [product_sound h m]
  ext i j
  simp [digit]

theorem rank_sound {m n k : ℕ} {a : Bits} (h : rankOK m n k a = true) :
    (decode m n a).rank = k := by
  unfold rankOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_,_⟩, ap⟩, ql⟩, lb⟩ := h
  have ap' := product_matrix ap m
  have lb' := product_matrix lb m
  have eqI : decode k m ((Array.range m).map fun i => (reduceCols m a).coords (unitBit i)) *
      decode m k (reduceCols m a).basis = (1 : Mat k k) := by
    refine (product_sound ql k).trans ?_
    ext i j
    simp [digit, unitBit, Nat.testBit_two_pow, Matrix.one_apply, Fin.ext_iff, eq_comm]
  apply Nat.le_antisymm
  · rw [← lb']
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · have h₁ := Matrix.rank_mul_le_right (decode k m
        ((Array.range m).map fun i => (reduceCols m a).coords (unitBit i)))
        (decode m k (reduceCols m a).basis)
    rw [eqI, Matrix.rank_one, Fintype.card_fin, ← ap'] at h₁
    exact h₁.trans (Matrix.rank_mul_le_left _ _)

variable {a b c : ℕ}

/-- The actual quotient of cycles by boundaries in a based four-periodic complex. -/
noncomputable def homDim (A : Mat b a) (B : Mat c b) : ℕ :=
  finrank F (LinearMap.ker B.mulVecLin ⧸
    (LinearMap.range A.mulVecLin).comap (LinearMap.ker B.mulVecLin).subtype)

theorem homDim_eq (A : Mat b a) (B : Mat c b) (h : B * A = 0) :
    homDim A B = b - A.rank - B.rank := by
  have sub : LinearMap.range A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero]
  have r := ((LinearMap.range A.mulVecLin).comap
    (LinearMap.ker B.mulVecLin).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe sub).finrank_eq] at r
  have s := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at s
  unfold homDim Matrix.rank
  omega

end JFlat
