import HomologicalSnark.LowRank

/-! Translation and triple sums of finite subsets of a binary vector space.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.PackedXor

/-- A bit at position i represents the vector whose unsigned value is i.
This mask selects the lower halves of blocks of size 2^(j+1). -/
def stripe (j : Nat) : Nat → Nat
  | 0 => (1 <<< (2^j)) - 1
  | k+1 =>
    let s := stripe j k
    s ||| (s <<< (2^(j+1+k)))

private theorem stripe_bit (j k i : Nat) : (stripe j k).testBit i =
    (decide (i < 2^(j+1+k)) && !i.testBit j) := by
  induction k generalizing i with
  | zero =>
    simp only [stripe,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,Nat.add_zero]
    by_cases lt : i < 2^j
    · have h := Nat.lt_trans lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self j))
      simp [lt,h,Nat.testBit_lt_two_pow lt]
    by_cases h : i < 2^(j+1)
    · simp [lt,h,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt lt) h]
    simp [lt,h]
  | succ k ih =>
    rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih,
      ← Nat.add_assoc (j+1) k 1,Nat.pow_succ]
    have pos : 0 < 2^(j+1+k) := Nat.pow_pos (by decide)
    by_cases lt : i < 2^(j+1+k)
    · simp [lt,show ¬i ≥ 2^(j+1+k) by omega,show i < 2^(j+1+k) * 2 by omega]
    have ge : i ≥ 2^(j+1+k) := Nat.le_of_not_gt lt
    have h : i.testBit j = (i - 2^(j+1+k)).testBit j := by
      have e := Nat.testBit_two_pow_add_gt (show j < j+1+k by omega) (i - 2^(j+1+k))
      rwa [Nat.add_sub_of_le ge] at e
    simp only [lt,ge,decide_false,decide_true,Bool.false_and,Bool.true_and,Bool.false_or,h]
    rw [decide_eq_decide.mpr (show i - 2^(j+1+k) < 2^(j+1+k) ↔ i < 2^(j+1+k)*2 by omega)]

private theorem xor_low (i j : Nat) (low : i.testBit j = false) :
    i ^^^ (2^j) = 2^j + i := by
  induction j generalizing i with
  | zero =>
    rw [Nat.pow_zero]
    have div := Nat.xor_div_two (a := i) (b := 1)
    rw [show 1 / 2 = 0 from rfl,Nat.xor_zero] at div
    have bit := Nat.mod_two_eq_zero_iff_testBit_zero.mpr low
    have md : (i ^^^ 1) % 2 = 1 := Nat.xor_mod_two_eq_one.mpr (by omega)
    omega
  | succ j ih =>
    rw [Nat.testBit_succ] at low
    have div := Nat.xor_div_two (a := i) (b := 2^(j+1))
    have md := Nat.xor_mod_two_eq_one (a := i) (b := 2^(j+1))
    rw [Nat.pow_succ] at div md ⊢
    rw [show 2^j * 2 / 2 = 2^j by omega,ih _ low] at div
    omega

private theorem xor_high (i j : Nat) (high : i.testBit j = true) :
    (i - 2^j).testBit j = false ∧ i ^^^ (2^j) = i - 2^j := by
  have ge := Nat.ge_two_pow_of_testBit high
  have h := Nat.testBit_two_pow_add_eq (i - 2^j) j
  rw [Nat.add_sub_of_le ge,high] at h
  have lo : (i - 2^j).testBit j = false := by simpa using h.symm
  have e := xor_low _ _ lo
  rw [Nat.add_sub_of_le ge] at e
  have q := congrArg (· ^^^ (2^j)) e
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at q
  exact ⟨lo,q.symm⟩

def swap (d j s : Nat) :=
  let mask := stripe j (d-(j+1))
  ((s >>> (2^j)) &&& mask) ||| ((s &&& mask) <<< (2^j))

private theorem swap_bit {d j i : Nat} (s : Nat) (hj : j < d) (hi : i < 2^d) :
    (swap d j s).testBit i = s.testBit (i ^^^ 2^j) := by
  simp only [swap,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    stripe_bit,Nat.add_sub_of_le hj,hi,decide_true,Bool.true_and]
  have h : i - 2^j < 2^d := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
  cases bit : i.testBit j with
  | false =>
    rw [xor_low i j bit]
    by_cases ge : i ≥ 2^j
    · have e := Nat.testBit_two_pow_add_eq (i - 2^j) j
      rw [Nat.add_sub_of_le ge,bit] at e
      have low : (i - 2^j).testBit j = true := by simpa using e.symm
      simp [low]
    simp [ge]
  | true =>
    obtain ⟨low,e⟩ := xor_high i j bit
    have ge := Nat.ge_two_pow_of_testBit bit
    simp [ge,h,low,e]

def slide (d x s : Nat) : Nat → Nat
  | 0 => s
  | j+1 => let t := slide d x s j; if x.testBit j then swap d j t else t

private theorem slide_bit {d i : Nat} (x s : Nat) (n : Nat) (hn : n ≤ d) (hi : i < 2^d) :
    (slide d x s n).testBit i = s.testBit (i ^^^ (x % (2^n))) := by
  induction n generalizing i with
  | zero => simp [slide,Nat.mod_one]
  | succ j ih =>
    have small := Nat.pow_lt_pow_right (by decide : 1 < 2) (show j < d by omega)
    have lower : x % 2^j < 2^j := Nat.mod_lt _ (Nat.pow_pos (by decide))
    rw [slide,Nat.mod_pow_succ]
    cases bit : x.testBit j with
    | false =>
      rw [Nat.testBit_eq_decide_div_mod_eq] at bit
      have e : x / 2^j % 2 = 0 := by simp at bit; omega
      simp [e,ih (by omega) hi]
    | true =>
      rw [Nat.testBit_eq_decide_div_mod_eq] at bit
      have e := of_decide_eq_true bit
      simp only [ite_true,e,Nat.mul_one]
      rw [swap_bit _ (show j < d by omega) hi,ih (by omega) (Nat.xor_lt_two_pow hi small),
        Nat.xor_assoc,Nat.xor_comm (2^j),xor_low _ _ (Nat.testBit_lt_two_pow lower),
        Nat.add_comm (2^j)]

def spread (xs : List (BitVec d)) (s : Nat) :=
  xs.foldr (fun x t => slide d x.toNat s d ||| t) 0

theorem spread_bit (xs : List (BitVec d)) (s : Nat) (i : BitVec d) :
    (spread xs s).testBit i.toNat = true ↔ ∃ x ∈ xs, s.testBit (i ^^^ x).toNat = true := by
  induction xs with
  | nil => simp [spread]
  | cons x xs ih =>
    change ((slide d x.toNat s d ||| spread xs s).testBit i.toNat = true) ↔ _
    rw [Nat.testBit_or,slide_bit x.toNat s d (Nat.le_refl _) i.isLt,Nat.mod_eq_of_lt x.isLt,
      Bool.or_eq_true,ih]
    simp [BitVec.toNat_xor]

def packed (xs : List (BitVec d)) := spread xs (spread xs (spread xs 1))

theorem packed_bit (xs : List (BitVec d)) (i : BitVec d) :
    (packed xs).testBit i.toNat = true ↔
    ∃ x ∈ xs, ∃ y ∈ xs, ∃ z ∈ xs, x ^^^ y ^^^ z = i := by
  simp only [packed,spread_bit,Nat.testBit_one_eq_true_iff_self_eq_zero]
  have test (x y z : BitVec d) : (i ^^^ x ^^^ y ^^^ z).toNat = 0 ↔ x ^^^ y ^^^ z = i := by
    rw [BitVec.xor_assoc,BitVec.xor_assoc]
    exact ⟨fun e => by rw [BitVec.xor_assoc]; exact
      (BitVec.xor_eq_zero_iff.mp (BitVec.eq_of_toNat_eq e)).symm,
      fun e => by rw [← BitVec.xor_assoc x,e,BitVec.xor_self]; rfl⟩
  simp only [test]

def points (d s : Nat) := (vectors d).filter (fun i => s.testBit i.toNat)

theorem mem_points (s : Nat) (i : BitVec d) : i ∈ points d s ↔ s.testBit i.toNat = true := by
  simp [points,mem_vectors]

theorem vectors_nodup (n : Nat) : (vectors n).Nodup := by
  have enum : vectors n = (List.finRange (2^n)).map BitVec.ofFin := by
    simp [vectors,List.finRange,List.map_ofFn,Function.comp_def]
  rw [enum]
  exact List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne eq => ne (congrArg BitVec.toFin eq))

theorem nodup_points (d s : Nat) : (points d s).Nodup := (vectors_nodup d).filter _

end HomologicalSnark.PackedXor
