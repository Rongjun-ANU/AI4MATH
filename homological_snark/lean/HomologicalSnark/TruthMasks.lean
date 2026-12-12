import Std

/-! Kernel computation of Boolean functions on all 17 sign choices at once.
Bit i records the truth value at assignment i.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.TruthMasks

def ones (k : Nat) := ((1 : Nat) <<< k) - 1
def full := ones (2^17)

theorem ones_bit (k i : Nat) : (ones k).testBit i = decide (i < k) := by
  simp [ones,Nat.shiftLeft_eq]

def column : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, j =>
    if n = j then ones (2^n) <<< (2^n)
    else if j < n then
      let w := column n j
      w ||| (w <<< (2^n))
    else 0

theorem column_bit (n j i : Nat) :
    (column n j).testBit i = (decide (i < 2^n) && i.testBit j) := by
  induction n generalizing i with
  | zero =>
    by_cases h : i < 1
    · have : i = 0 := by omega
      simp [column,this]
    · simp [column,h]
  | succ n ih =>
    have power : 2^(n+1) = 2^n * 2 := Nat.pow_succ ..
    rw [column]
    split
    next e =>
      subst j
      rw [Nat.testBit_shiftLeft,ones_bit]
      by_cases l : i < 2^n
      · simp [l,Nat.testBit_lt_two_pow l, Nat.not_le.mpr l]
      by_cases r : i < 2^(n+1)
      · simp [r,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt l) r,
          Nat.le_of_not_lt l,show i-2^n < 2^n by omega]
      simp [r,show ¬ i-2^n < 2^n by omega]
    next e =>
      split
      next lt =>
        rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih]
        by_cases l : i < 2^n
        · simp [l,Nat.not_le.mpr l,show i < 2^(n+1) by omega]
        have h := Nat.testBit_two_pow_add_gt lt (i-2^n)
        rw [Nat.add_sub_of_le (Nat.le_of_not_lt l)] at h
        simp [l,Nat.le_of_not_lt l,← h,show i-2^n < 2^n ↔ i < 2^(n+1) by omega]
      next nlt =>
        by_cases l : i < 2^(n+1)
        · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ j by omega)
          simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l h)]
        simp [l]

/-- Vertex 0 fixes the global orientation. -/
def sign (v : Nat) := if v = 0 then 0 else column 17 (v-1)

def counts (xs : List Nat) (i : Nat) := xs.countP fun x => x.testBit i

def push (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a::as => if x = 0 then a::as else (a ^^^ x) :: push (a &&& x) as

def digits : List Nat → List Nat
  | [] => []
  | x::xs => push x (digits xs)

def read (i : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (x.testBit i).toNat + 2 * read i xs

theorem read_push (x i : Nat) (xs : List Nat) :
    read i (push x xs) = read i xs + (x.testBit i).toNat := by
  induction xs generalizing x with
  | nil => simp [push,read]
  | cons a xs ih =>
    rw [push]
    split
    next e => simp [e]
    next =>
      rw [read,read,ih,Nat.testBit_xor,Nat.testBit_and]
      cases a.testBit i <;> cases x.testBit i <;> simp <;> omega

theorem read_digits (xs : List Nat) (i) : read i (digits xs) = counts xs i := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [digits,read_push,ih]
    simp only [counts,List.countP_cons]
    cases a.testBit i <;> simp

def select (k : Nat) : List Nat → Nat
  | [] => if k = 0 then full else 0
  | x::xs => (if k % 2 = 1 then x else x ^^^ full) &&& select (k/2) xs

theorem select_bit (k i : Nat) (hi : i < 2^17) (xs : List Nat) :
    (select k xs).testBit i = true ↔ read i xs = k := by
  have all : full.testBit i = true := by simp only [full,ones_bit]; simp only [hi]; decide
  induction xs generalizing k with
  | nil => by_cases h : k = 0 <;> simp [select,read,h,all,Ne.symm]
  | cons x xs ih =>
    rw [select,Nat.testBit_and,Bool.and_eq_true,propext (ih _),read]
    split <;> cases h : x.testBit i <;> simp [h,all] <;> omega

def weight : Nat → Nat → Nat
  | 0, x => (x.testBit 0).toNat
  | n+1, x => if x = 0 then 0 else
      weight n (x &&& ones (2^n)) + weight n (x >>> (2^n))

theorem weight_count (n x : Nat) :
    weight n x = (List.range (2^n)).countP x.testBit := by
  induction n generalizing x with
  | zero =>
    rw [weight]
    change _ = [0].countP x.testBit
    cases h : x.testBit 0 <;> simp [List.countP_cons,h]
  | succ n ih =>
    rw [weight]
    split
    next e => symm; apply List.countP_eq_zero.mpr; simp [e]
    next =>
      rw [ih,ih,show 2^(n+1) = 2^n + 2^n from by rw [Nat.pow_succ,Nat.mul_two],
        List.range_add,List.countP_append,List.countP_map]
      congr 1
      · apply List.countP_congr
        intro i hi
        simp [ones_bit,List.mem_range.mp hi]
      · apply List.countP_congr
        intro i _
        simp

def anyMask : List Nat → Nat
  | [] => 0
  | a::as => a ||| anyMask as

theorem any_bit (xs : List Nat) (i : Nat) :
    (anyMask xs).testBit i = true ↔ ∃ x ∈ xs, x.testBit i = true := by
  induction xs with
  | nil => simp [anyMask]
  | cons x xs ih => simp [anyMask,ih]

def mark : List Nat → Nat
  | [] => 0
  | i :: is => (1 <<< i) ||| mark is

theorem mark_bit (xs : List Nat) (i : Nat) : (mark xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [mark]
  | cons j xs ih =>
    rw [mark,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
    simp only [Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    rw [eq_comm (a := j)]

/-- Add the bits in groups of 32. Reduction modulo 2^32-1 sums the
group totals, since the answer is strictly smaller than the modulus. -/
def stripe (n : Nat) := ones (n*32) / 4294967295

private def lanes : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 4294967296 * lanes n

private theorem stripe_lanes (n : Nat) : stripe n = lanes n := by
  have eq : (1:Nat) <<< (n*32) = 1 + 4294967295 * lanes n := by
    rw [Nat.shiftLeft_eq,Nat.one_mul]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.add_mul,Nat.one_mul,Nat.pow_add,ih,lanes]
      change (1 + 4294967295 * lanes n) * 4294967296 = _
      omega
  unfold stripe ones
  rw [eq]
  omega

private theorem stripe_shift (n x : Nat) :
    x &&& stripe (n+1) = x%2 + 4294967296 * ((x >>> 32) &&& stripe n) := by
  have lo : stripe (n+1) % (2^32) = 1 := by rw [stripe_lanes,lanes]; omega
  have hi : stripe (n+1) / (2^32) = stripe n := by rw [stripe_lanes,lanes,stripe_lanes]; omega
  have eq := Nat.mod_add_div (x &&& stripe (n+1)) (2^32)
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,lo,hi,Nat.and_one_is_mod] at eq
  rw [Nat.shiftRight_eq_div_pow]
  omega

def sumLanes (x n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => sumLanes x n j + ((x >>> j) &&& stripe n)

private theorem lanes_step (n x j : Nat) :
    sumLanes x (n+1) j = (List.range j).countP x.testBit +
      4294967296 * sumLanes (x >>> 32) n j := by
  induction j with
  | zero => simp [sumLanes]
  | succ j ih =>
    have sh : x >>> j >>> 32 = x >>> 32 >>> j := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_shiftRight]
      rw [show j+(32+i) = 32+(j+i) by omega]
    rw [sumLanes,stripe_shift,sh,ih,List.range_succ,List.countP_append,
      List.countP_cons,List.countP_nil,sumLanes]
    have hv : (x >>> j) % 2 = if x.testBit j then 1 else 0 := by
      have h := Nat.testBit_zero (x >>> j)
      rw [Nat.testBit_shiftRight,Nat.add_zero] at h
      rw [h]
      by_cases e : (x >>> j) % 2 = 1
      · rw [decide_eq_true e]; exact e
      rw [decide_eq_false e]
      exact (show (x >>> j) % 2 = 0 by omega)
    rw [hv]
    split <;> omega

private theorem sum_count (n x) :
    sumLanes x n 32 % 4294967295 = (List.range (n*32)).countP x.testBit % 4294967295 := by
  induction n generalizing x with
  | zero =>
    have empty (j) : sumLanes x 0 j = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [sumLanes,ih,show stripe 0 = 0 by rfl]; simp
    rw [empty]
    rfl
  | succ n ih =>
    rw [lanes_step,show (n+1)*32 = 32+n*32 by omega,List.range_add,List.countP_append,
      List.countP_map]
    have h : x.testBit ∘ (fun y => 32 + y) = (x >>> 32).testBit := by
      funext i
      exact (Nat.testBit_shiftRight x).symm
    rw [h]
    have hyp := ih (x >>> 32)
    omega

def population (x : Nat) := sumLanes x 4096 32 % 4294967295

theorem population_count (x : Nat) :
    population x = (List.range (2^17)).countP x.testBit := by
  have small : (List.range (2^17)).countP x.testBit < 4294967295 :=
    Nat.lt_of_le_of_lt List.countP_le_length (by rw [List.length_range]; decide)
  exact (sum_count 4096 x).trans (Nat.mod_eq_of_lt small)

end HomologicalSnark.TruthMasks
