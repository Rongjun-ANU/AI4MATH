/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.OddInterval

/-! A single-row simple cycle as a prefix displacement. The increase
in the long-step counter is zero or one at each step. -/
namespace JFlat.Heawood
variable {p t a b L i j : ℤ}

def tally (L b j : ℤ) := j*b / L
def pos (t : ℤ) (y : ℤ → ℤ) (j : ℤ) := j+(t-1)*y j

structure Walk (p t a b : ℤ) (y : ℤ → ℤ) : Prop where
  start : y 0 = 0
  finish : y (a+b) = b
  steps : ∀ j, 0 ≤ j → j < a+b → y (j+1) - y j = 0 ∨ y (j+1) - y j = 1
  closes : pos t y (a+b) % p = 0
  simple : ∀ i j, 0 ≤ i → i < j → j < a+b → pos t y i % p ≠ pos t y j % p

theorem deviation (h : 0 < L) (b i j : ℤ) :
    -L < (j-i)*b - (tally L b j - tally L b i)*L ∧
    (j-i)*b - (tally L b j - tally L b i)*L < L := by
  have eq : (j-i)*b - (tally L b j - tally L b i)*L = (j*b)%L - (i*b)%L := by
    unfold tally
    linarith [Int.emod_add_mul_ediv (j*b) L,Int.emod_add_mul_ediv (i*b) L]
  rw [eq]
  have u := Int.emod_nonneg (j*b) h.ne'
  have v := Int.emod_nonneg (i*b) h.ne'
  have l := Int.emod_lt_of_pos (j*b) h
  have k := Int.emod_lt_of_pos (i*b) h
  omega

theorem tally_step (hb : 0 < b) (u : b < L) (i : ℤ) :
    tally L b (i+1) - tally L b i = 0 ∨ tally L b (i+1) - tally L b i = 1 := by
  let z := tally L b (i+1) - tally L b i
  have d := deviation (hb.trans u) b i (i+1)
  rw [add_sub_cancel_left,one_mul] at d
  change -L < b-z*L ∧ b-z*L < L at d
  by_cases e : z ≤ -1
  · nlinarith [mul_le_mul_of_nonneg_right e (hb.trans u).le]
  by_cases e' : 2 ≤ z
  · nlinarith [mul_le_mul_of_nonneg_right e' (hb.trans u).le]
  change z = 0 ∨ z = 1
  omega

theorem middle (hp : 0 < p) {v : ℤ} (l : 0 < v) (u : v < 2*p)
    (h : v % p = 0) : v = p := by
  obtain ⟨k,rfl⟩ := Int.dvd_of_emod_eq_zero h
  by_cases e : k ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le e]
  by_cases e' : 2 ≤ k
  · nlinarith [mul_le_mul_of_nonneg_left e' hp.le]
  simp [show k = 1 by omega]

theorem no_return (hp : 0 < p) (odd : b%2 = 1) (len : L ≤ p)
    (total : L+(t-1)*b = 2*p) (y u : ℤ)
    (tight : -L < u*b-y*L ∧ u*b-y*L < L) (hit : u+(t-1)*y = p) : False := by
  have e : u*b-y*L = p*(b-2*y) := by
    linarith only [congrArg (· * b) hit,congrArg (· * y) total]
  rw [e] at tight
  by_cases k : b-2*y ≤ -1
  · nlinarith [mul_le_mul_of_nonneg_left k hp.le]
  have z : 1 ≤ b-2*y := by omega
  nlinarith [mul_le_mul_of_nonneg_left z hp.le]

theorem balanced (ha : 0 < a) (hb : 0 < b) (ht : 2 ≤ t) (odd : b%2 = 1)
    (eq : a+t*b = 2*p) (len : a+b ≤ p) :
    Walk p t a b (tally (a+b) b) := by
  have h : 0 < a+b := by omega
  have hp : 0 < p := by omega
  have first : tally (a+b) b 0 = 0 := by simp [tally]
  have last : tally (a+b) b (a+b) = b := by
    unfold tally
    exact Int.mul_ediv_cancel_left _ h.ne'
  have total : pos t (tally (a+b) b) (a+b) = 2*p := by rw [pos,last]; linarith
  have mono (i j : ℤ) (e : i < j) : pos t (tally (a+b) b) i < pos t (tally (a+b) b) j := by
    have m : tally (a+b) b i ≤ tally (a+b) b j :=
      Int.ediv_le_ediv h (mul_le_mul_of_nonneg_right e.le hb.le)
    exact add_lt_add_of_lt_of_le e (mul_le_mul_of_nonneg_left m (by omega))
  refine ⟨first,last,fun i _ _ => tally_step hb (by omega) i,by rw [total]; simp,?_⟩
  intro i j li ij uj k
  have low : 0 ≤ pos t (tally (a+b) b) i := by
    rcases li.eq_or_lt with rfl|l
    · simp [pos,first]
    · have m := mono 0 i l
      rw [pos,first] at m
      simpa using m.le
  have top := mono j _ uj
  rw [total] at top
  have mid := middle hp (sub_pos.mpr (mono i j ij)) (by linarith)
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp k.symm)
  apply no_return hp odd len (t:=t) (by linarith) _ _ (deviation h b i j)
  unfold pos at mid
  linarith

end JFlat.Heawood
