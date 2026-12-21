import HomologicalSnark.BlanusaCensus
import Mathlib.Data.Fintype.EquivFin

/-! Exterior square coordinates for alternating pairings on the ten-dimensional
cycle space. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.AlternatingPairs
open BinarySubspaces BlanusaCensus Presentation
abbrev W := BitVec 10
abbrev X := BitVec 27

structure Pairing where
  eval : W → W → Bool
  swap : ∀ x y, eval x y = eval y x
  diag : ∀ x, eval x x = false
  add : ∀ x y z, eval x (y ^^^ z) = (eval x y ^^ eval x z)

theorem Pairing.zero (B : Pairing) (x : W) : B.eval x 0#10 = false := by
  simpa only [BitVec.xor_self,Bool.xor_self] using B.add x x x

theorem Pairing.left (B : Pairing) (x y z : W) :
    B.eval (x ^^^ y) z = (B.eval x z ^^ B.eval y z) := by
  rw [B.swap,B.add,B.swap z x,B.swap z y]

def trunc (n : Nat) (x : W) := x &&& (BitVec.ofNat 10 (2^n-1))

def entry (n : Nat) (x y : W) : W :=
  (if x.getLsbD n then trunc n y else 0) ^^^
    (if y.getLsbD n then trunc n x else 0)

def wedge (x y : W) : Nat → Nat
  | 0 => 0
  | n+1 => (wedge x y n <<< 10) ^^^ (entry n x y).toNat

def evaluate (B : Pairing) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, t => evaluate B n (t >>> 10) ^^ B.eval (BitVec.twoPow 10 n) (BitVec.ofNat 10 t)

theorem trunc_succ (n : Nat) (h : n < 10) (x : W) :
    trunc (n+1) x = trunc n x ^^^ (if x.getLsbD n then BitVec.twoPow 10 n else 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases he : n = i
  · subst i
    simp only [trunc,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    cases hx : x.getLsbD n <;> simp [h]
  have cmp : (i < n+1) = (i < n) := by apply propext; omega
  simp only [trunc,BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one,cmp]
  cases hx : x.getLsbD n <;> simp [hi,he,Ne.symm he]

theorem trunc_full (x : W) : trunc 10 x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [trunc,BitVec.getLsbD_and,BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.and_true]

private theorem shift (x y : Nat) : (x ^^^ y) >>> 10 = (x >>> 10) ^^^ (y >>> 10) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight,Nat.testBit_xor]

theorem evaluate_add (B : Pairing) (n x y : Nat) :
    evaluate B n (x ^^^ y) = (evaluate B n x ^^ evaluate B n y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [evaluate,shift,ih,BitVec.ofNat_xor,B.add]
    simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem evaluate_zero (B : Pairing) (n : Nat) : evaluate B n 0 = false := by
  simpa using evaluate_add B n 0 0

theorem evaluate_wedge (B : Pairing) (x y : W) (n : Nat) (h : n ≤ 10) :
    evaluate B n (wedge x y n) = B.eval (trunc n x) (trunc n y) := by
  induction n with
  | zero => simp [trunc,evaluate,B.diag]
  | succ n ih =>
    have bound : n < 10 := h
    have small (w : W) : w.toNat >>> 10 = 0 := by
      rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt w.isLt]
    have large (a : Nat) : BitVec.ofNat 10 (a <<< 10) = 0#10 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat,Nat.shiftLeft_eq]
    rw [wedge,evaluate,shift,Nat.shiftLeft_shiftRight,small,Nat.xor_zero,
        BitVec.ofNat_xor,large,BitVec.zero_xor,BitVec.ofNat_toNat,BitVec.setWidth_eq,
        ih (by omega),trunc_succ n bound,trunc_succ n bound]
    have T := B.swap (trunc n x) (BitVec.twoPow 10 n)
    cases a : x.getLsbD n <;> cases b : y.getLsbD n <;>
      simp [entry,a,b,B.add,B.left,B.diag,B.zero,T,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem evaluate_exact (B : Pairing) (x y : W) :
    evaluate B 10 (wedge x y 10) = B.eval x y := by
  rw [evaluate_wedge _ _ _ _ le_rfl,trunc_full,trunc_full]

theorem eval_zero_basis (B : Pairing) (x : W)
    (h : ∀ j < 10, B.eval x (BitVec.twoPow 10 j) = false) (y : W) :
    B.eval x y = false := by
  have aux (n) (hn : n ≤ 10) : B.eval x (trunc n y) = false := by
    induction n with
    | zero => simp [trunc,B.zero]
    | succ n ih =>
      rw [trunc_succ n hn,B.add,ih (by omega)]
      split <;> simp [B.zero,h n hn]
  simpa only [trunc_full] using aux 10 le_rfl

end HomologicalSnark.AlternatingPairs
