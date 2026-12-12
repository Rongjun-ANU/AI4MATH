-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Count
namespace Fullerene.Count

/-- A_n+B_n X = (5+X)^n in the ring with X^2=5.
    This formulation avoids real arithmetic and square-root approximations. -/
def power : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 => let t := power n; (5*t.1+5*t.2,t.1+5*t.2)

theorem conjugate (n : Nat) :
    (power n).1 = 2^n * (five.iter n).a + (power n).2 ∧
    2*(power n).2 = 2^n * (five.iter n).b := by
  induction n with
  | zero => decide
  | succ n ih =>
    have a : (five.iter (n+1)).a = 2*(five.iter n).a + (five.iter n).b := by
      rw [System.iter]
      change 2*_ + 1*_ + 0*_ = _
      simp
    have b : (five.iter (n+1)).b = (five.iter n).a + 3*(five.iter n).b := by
      rw [System.iter]
      change 1*_ + 3*_ + 0*_ = _
      simp
    rw [a,b,power,Nat.pow_succ]
    have r (x y a b : Nat) :
        x*y*(a+b) = y*(x*a)+y*(x*b) := by
      rw [Nat.mul_add,Nat.mul_comm x y,Nat.mul_assoc,Nat.mul_assoc]
    simp only [r, Nat.mul_left_comm (2^n) 2,Nat.mul_left_comm (2^n) 3]
    omega

theorem closed_count (n : Nat) :
    2^n * (words 5 2 n).length = 5*((power n).1 - (power n).2) := by
  rw [five2]
  have h : dot five.top (five.iter n) = 5*(five.iter n).a := by
    change 5*_ + 0*_ + 0*_ = _
    simp
  rw [h,Nat.mul_left_comm]
  have t := (conjugate n).1
  omega

end Fullerene.Count
