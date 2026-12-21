/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Balanced

/-! Theorem 6.3, Step 2. Work directly with the integer height
on each diagonal of a lifted walk. No asymptotic argument is needed. -/
namespace JFlat.Heawood

structure Lift (L s : ℤ) where
  y : ℤ → ℤ
  step : ∀ i, 0 ≤ y (i+1) - y i ∧ y (i+1) - y i ≤ 1
  period : ∀ i, y (i+L) = y i+s

variable {L M s t : ℤ}

theorem same_sign (f : ℤ → ℤ) (jump : ∀ i, -1 ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ 1)
    (avoid : ∀ i, f i ≠ 0) (j : ℤ) : (0 < f j ↔ 0 < f 0) := by
  induction j using Int.induction_on with
  | zero => rfl
  | succ i ih =>
    have := jump i
    have a := avoid i
    have b := avoid (i+1)
    omega
  | pred i ih =>
    have k := jump (-(i:ℤ)-1)
    rw [sub_add_cancel] at k
    have a := avoid (-(i:ℤ))
    have b := avoid (-(i:ℤ)-1)
    omega

theorem half_window (x : Lift (2*L) (2*s)) :
    ∃ i : ℤ, x.y (i+L) - x.y i = s := by
  let f := fun i => x.y (i+L) - x.y i - s
  by_contra! h
  have k (i : ℤ) : f i ≠ 0 := sub_ne_zero.mpr (h i)
  have j (i : ℤ) : -1 ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ 1 := by
    unfold f
    rw [show i+1+L = i+L+1 by ring]
    have := x.step i
    have v := x.step (i+L)
    omega
  have u := same_sign f j k L
  have v : f L = - f 0 := by
    have p := x.period 0
    rw [zero_add] at p
    unfold f
    rw [zero_add,← two_mul,p]
    ring
  have := k 0
  omega

theorem multiple (x : Lift L s) (j k : ℤ) : x.y (j+k*L) = x.y j + k*s := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_mul,one_mul,← add_assoc,x.period,ih]
    ring
  | pred i ih =>
    have g := x.period (j+(-(i:ℤ)-1)*L)
    rw [show j+(-(i:ℤ)-1)*L+L = j+(-(i:ℤ))*L by ring,ih] at g
    linarith

theorem parallel (x : Lift L s) (z : Lift M t) (disjoint : ∀ j, x.y j ≠ z.y j) :
    M*s = L*t := by
  let f := fun i => x.y i - z.y i
  have k (i : ℤ) : f i ≠ 0 := sub_ne_zero.mpr (disjoint i)
  have j (i : ℤ) : -1 ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ 1 := by
    unfold f
    have := x.step i
    have v := z.step i
    omega
  let d := M*s - L*t
  have e (a : ℤ) : f (a*M*L) = f 0 + a*d := by
    have r := multiple x 0 (a*M)
    have u := multiple z 0 (a*L)
    rw [zero_add] at r u
    rw [show a*L*M = a*M*L by ring] at u
    unfold f d
    rw [r,u]; ring
  by_contra h
  have u : d ≠ 0 := sub_ne_zero.mpr h
  have q := k 0
  by_cases b : 0 < f 0
  · have v := (same_sign f j k (f 0*M*L)).mpr b
    have w := (same_sign f j k ((-f 0)*M*L)).mpr b
    rw [e] at v w
    rcases lt_or_gt_of_ne u with l|l
    · nlinarith [mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) b.le]
    · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) b.le]
  · have neg (i : ℤ) : f i < 0 := by
      have := same_sign f j k i
      have c := k i
      omega
    have v := neg (f 0*M*L)
    have w := neg ((-f 0)*M*L)
    rw [e] at v w
    rcases lt_or_gt_of_ne u with l|l
    · nlinarith [mul_le_mul_of_nonpos_left (show d ≤ -1 by omega) (le_of_not_gt b)]
    · nlinarith [mul_le_mul_of_nonpos_left (show 1 ≤ d by omega) (le_of_not_gt b)]

end JFlat.Heawood
