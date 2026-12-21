/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Theorem 6.3, single-row construction. All bounds are unbounded
integer statements. Intervals are half-open at the strict upper end. -/
namespace JFlat.Heawood
variable {p t : ℤ}

def Window (p t b : ℤ) := b % 2 = 1 ∧ p ≤ (t-1)*b ∧ t*b < 2*p

theorem wide (ht : 3 ≤ t)
    (h : 2*t*(t-1) ≤ p*(t-2)) : ∃ b, Window p t b := by
  let m := (p-1)/(t-1)
  let b := m+1+m%2
  have eq : (p-1)%(t-1) + (t-1)*m = p-1 := Int.emod_add_mul_ediv _ _
  have a := Int.emod_nonneg (p-1) (show t-1 ≠ 0 by omega)
  have d := Int.emod_lt_of_pos (p-1) (show 0 < t-1 by omega)
  have l : m+1 ≤ b := by unfold b; omega
  have u : b ≤ m+2 := by unfold b; omega
  refine ⟨b,by unfold b; omega,?_,?_⟩
  · have e := mul_le_mul_of_nonneg_left l (show 0 ≤ t-1 by omega)
    nlinarith
  · have e : (t-1)*b ≤ p-1+2*(t-1) := by
      nlinarith [mul_le_mul_of_nonneg_left u (show 0 ≤ t-1 by omega)]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ t-1 by omega)
    nlinarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ t by omega),h,ht]

theorem odd_window (hp : p % 2 = 1) (ht : t % 2 = 1)
    (lo : 3 ≤ t) (hi : 2*t ≤ p+1) (ex : ¬(p = 7 ∧ t = 3)) :
    ∃ b, Window p t b := by
  by_cases h : p ≤ 3*(t-1)
  · exact ⟨3,by decide,by linarith,by linarith⟩
  by_cases h' : 2*t*(t-1) ≤ p*(t-2)
  · exact wide lo h'
  have sm : t < 7 := by
    by_contra! k
    have e := mul_nonneg (show 0 ≤ p-3*t+2 by omega) (show 0 ≤ t-2 by omega)
    nlinarith [mul_nonneg (show 0 ≤ t-7 by omega) (show 0 ≤ t+1 by omega)]
  have : t = 3 ∨ t = 5 := by omega
  rcases this with rfl|rfl
  · by_cases q : p = 9
    · exact ⟨5,by decide,by omega,by omega⟩
    · exact ⟨7,by decide,by omega,by omega⟩
  · exact ⟨5,by decide,by omega,by omega⟩

theorem counts (hp : p % 2 = 1) (ht : t % 2 = 1)
    (lo : 3 ≤ t) (hi : 2*t ≤ p+1) (ex : ¬(p = 7 ∧ t = 3)) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a%2 = 1 ∧ b%2 = 1 ∧ a+t*b = 2*p ∧ a+b ≤ p := by
  obtain ⟨b,odd,l,u⟩ := odd_window hp ht lo hi ex
  have pos : 0 < b := by
    by_contra! v
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t-1 by omega) v]
  have m : (t*b)%2 = 1 := by rw [Int.mul_emod,ht,odd]; decide
  exact ⟨2*p-t*b,b,by omega,pos,by omega,odd,by ring,by linarith⟩

theorem exception {r s t : ℤ} (ht : t = 3 ∨ t = 5)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (u : r+s ≤ 7) (closed : (r+t*s)%7 = 0) :
    ¬(r%2 = 1 ∧ s%2 = 1) := by
  rintro ⟨a,b⟩
  have k : s = 1 ∨ s = 3 ∨ s = 5 := by omega
  rcases ht with rfl|rfl <;> rcases k with rfl|rfl|rfl <;> omega

end JFlat.Heawood
