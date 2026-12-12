-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Std
namespace SnarkCovers.Transfer

-- Counts of paths ending in the accepting class, indexed by start class.
structure V where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving Repr, DecidableEq

def terminal : V := ⟨1,0,0,0,0⟩

def step4 (v : V) : V :=
  ⟨2*v.a+4*v.b, v.a+3*v.b+v.c+v.d, 2*v.b+2*v.c+2*v.d,
   v.b+v.c+3*v.d+v.e, 4*v.d+2*v.e⟩

-- The parameter t is 0 for a mixed step, 2 to sum over all three letters.
def step6 (t : Nat) (v : V) : V :=
  ⟨8*v.b+t*v.a, v.a+v.b+3*v.c+3*v.d+t*v.b,
   3*v.b+v.c+3*v.d+v.e+t*v.c, 2*v.b+2*v.c+4*v.d+t*v.d, 8*v.c+t*v.e⟩

def paths (step : V → V) : Nat → V
  | 0 => terminal
  | k+1 => step (paths step k)

def fourSpec (k : Nat) (v : V) : Prop :=
  let x := (6:Int)^k
  let y := (4:Int)^k
  let z := (2:Int)^k
  24*(v.a:Int) = 2*x+6*y+6*z ∧ 24*(v.b:Int) = 2*x+3*y ∧
  24*(v.c:Int) = 2*x-6*z ∧ 24*(v.d:Int) = 2*x-3*y ∧
  24*(v.e:Int) = 2*x-6*y+6*z

theorem four_spec (k : Nat) : fourSpec (k+1) (paths step4 (k+1)) := by
  induction k with
  | zero => simp [fourSpec, paths, step4, terminal]
  | succ n ih =>
    unfold fourSpec at *
    rw [paths]
    simp only [step4, Int.pow_succ, Int.natCast_add, Int.natCast_mul] at *
    omega

theorem four_count (k : Nat) (hk : k ≥ 1) :
    12*((paths step4 k).e:Int) = 6^k-3*4^k+3*2^k := by
  cases k with
  | zero => omega
  | succ n =>
    have h := four_spec n
    unfold fourSpec at h
    omega

def sixSpec (x y z w : Int) (v : V) : Prop :=
  120*(v.a:Int) = 4*x+20*y+60*z+36*w ∧
  120*(v.b:Int) = 4*x-10*y+15*z-9*w ∧
  120*(v.c:Int) = 4*x+10*y-5*z-9*w ∧
  120*(v.d:Int) = 4*x-10*z+6*w ∧
  120*(v.e:Int) = 4*x-20*y-20*z+36*w

theorem mixed_spec (k : Nat) :
    sixSpec (8^k) ((-4)^k) (2^k) ((-2)^k) (paths (step6 0) k) := by
  induction k with
  | zero => simp [sixSpec, paths, terminal]
  | succ n ih =>
    rw [paths]
    simp only [sixSpec, step6, Int.pow_succ, Int.natCast_add,
      Int.natCast_mul, Nat.zero_mul, Nat.add_zero] at *
    omega

theorem all_spec (k : Nat) :
    sixSpec (10^k) ((-2)^k) (4^k) (0^k) (paths (step6 2) k) := by
  induction k with
  | zero => simp [sixSpec, paths, terminal]
  | succ n ih =>
    rw [paths]
    simp only [sixSpec, step6, Int.pow_succ, Int.natCast_add, Int.natCast_mul] at *
    omega

theorem mixed_count (k : Nat) :
    30*((paths (step6 0) k).e:Int) = 8^k-5*(-4)^k-5*2^k+9*(-2)^k := by
  have h := mixed_spec k
  unfold sixSpec at h
  omega

theorem six_count (k : Nat) (hk : k ≥ 1) :
    30*((paths (step6 2) k).e:Int) = 10^k-5*(-2)^k-5*4^k := by
  have h := all_spec k
  have hz : (0:Int)^k = 0 := by
    cases k with
    | zero => omega
    | succ n => rw [Int.pow_succ, Int.mul_zero]
  rw [hz] at h
  unfold sixSpec at h
  omega

private theorem stays (n : Nat) : 0 < (paths (step6 0) (n+2)).c := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [paths]
    simp only [step6]
    omega

theorem mixed_criterion (r : Nat) :
    0 < (paths (step6 0) r).e ↔ 3 ≤ r := by
  match r with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have h := stays n
    rw [paths]
    simp only [step6]
    omega

end SnarkCovers.Transfer
