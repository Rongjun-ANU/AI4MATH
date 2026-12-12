-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Deficit
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SnarkCovers.Deficit

/-- The golden ratio. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private theorem phi_step (n : ℕ) : phi^(n+2) = phi^n + phi^(n+1) := by
  have sq : phi^2 = 1 + phi := by
    unfold phi
    nlinarith [Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)]
  rw [pow_add, sq, mul_add, mul_one, pow_succ]

theorem fib_bounds (n : ℕ) :
    (fib (n+1) : ℝ) ≤ phi^n ∧ phi^n ≤ 2 * (fib (n+1) : ℝ) := by
  match n with
  | 0 => norm_num [fib]
  | 1 =>
    have s := Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num)
    have t := Real.sqrt_nonneg (5:ℝ)
    norm_num [fib, phi]
    constructor <;> nlinarith
  | m+2 =>
    obtain ⟨a,b⟩ := fib_bounds m
    obtain ⟨c,d⟩ := fib_bounds (m+1)
    have e : fib (m+2+1) = fib (m+1) + fib (m+1+1) := by
      change fib (m+1+2) = _
      rw [fib]
    rw [e, Nat.cast_add, phi_step m, mul_add]
    exact ⟨add_le_add a c, add_le_add b d⟩

/-- A uniform upper bound over all fixed words. -/
theorem upper_phi (w : List Bool) (hw : 1 ≤ w.length) :
    ((2^w.length - Four.count .ab w : ℕ) : ℝ) ≤
      26 * (w.length : ℝ) * phi^w.length := by
  have u : ((2^w.length - Four.count .ab w : ℕ) : ℝ) ≤
      13 * ((w.length : ℝ)+1) * (fib (w.length+1) : ℝ) := by
    exact_mod_cast upper_fib w
  have k : (1:ℝ) ≤ w.length := by exact_mod_cast hw
  exact u.trans (mul_le_mul (by linarith) (fib_bounds w.length).1
    (Nat.cast_nonneg _) (by linarith))

/-- Alternating signs attain the same order for every admissible length. -/
theorem lower_phi (n : ℕ) (hn : n % 2 = 1) (hk : 5 ≤ n) :
    (n : ℝ) * phi^n ≤ 36 * ((2^n - Four.count .ab (alt n) : ℕ) : ℝ) := by
  have l : (n : ℝ) * (fib (n+1) : ℝ) ≤
      18 * ((2^n - Four.count .ab (alt n) : ℕ) : ℝ) := by
    exact_mod_cast lower n hn hk
  have h := mul_le_mul_of_nonneg_left (fib_bounds n).2 (Nat.cast_nonneg (α := ℝ) n)
  linarith

end SnarkCovers.Deficit
