-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Population
import FiveCDC.Local
namespace FiveCDC.Parallel

-- Tile a block with offsets 0,w,2w,... . Each replica has a fresh digit.
def tile (w : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (f k &&& ones w) <<< (w*k) ||| tile w f k
theorem tile_out (w : Nat) (f : Nat → Nat) (k r : Nat) (h : w*k ≤ r) :
    (tile w f k).testBit r = false := by
  induction k with
  | zero => exact Nat.zero_testBit _
  | succ k ih =>
    rw [Nat.mul_succ] at h
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,bit_ones,
      decide_eq_false (show ¬r-w*k < w by omega),ih (by omega)]
    simp
theorem tile_bit (w : Nat) (f : Nat → Nat) {k j r : Nat} (h : j < k) (t : r < w) :
    (tile w f k).testBit (w*j+r) = (f j).testBit r := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases e : j = k
    · subst j
      rw [tile_out _ _ _ _ (by omega),Nat.add_sub_cancel_left,Nat.testBit_and,bit_ones]
      simp [t]
    · have u : w*(j+1) ≤ w*k := Nat.mul_le_mul_left w (by omega)
      rw [Nat.mul_succ] at u
      rw [decide_eq_false (show ¬w*j+r ≥ w*k by omega),ih (by omega)]
      rfl

abbrev Die := Fin 6
def field (p : Nat → Bool) : (k : Nat) → Fin k → Nat
  | 0,i => Fin.elim0 i
  | k+1,i =>
    if t : i.val < k then tile (6^k) (fun _ => field p k ⟨i.val,t⟩) 6
    else tile (6^k) (fun j => if p j then ones (6^k) else 0) 6

theorem rows (k : Nat) (f : Fin k → Die) :
    ∃ r < 6^k, ∀ p i, (field p k i).testBit r = p (f i).val := by
  induction k with
  | zero => exact ⟨0,by decide,fun _ i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨r,t,a⟩ := ih (fun i => f i.castSucc)
    let j := f (Fin.last k)
    refine ⟨6^k*j.val+r,?_,fun p i => ?_⟩
    · have h := Nat.mul_le_mul_left (6^k) j.isLt
      rw [Nat.pow_succ]
      exact lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) h
    rw [field]
    split
    · rw [tile_bit _ _ j.isLt t,a]; rfl
    · next u =>
      have q : i = Fin.last k := Fin.ext (by simp; omega)
      rw [q,tile_bit _ _ j.isLt t]
      change (if p j.val then ones (6^k) else 0).testBit r = p j.val
      cases p j.val <;> simp [bit_ones,t]

-- The two choices of an old colour and three choices of a new one.
def left (d : Nat) := decide (d < 3)
def first (d : Nat) := decide (d % 3 = 0)
def last (d : Nat) := decide (d % 3 = 2)
def pickBool (x : Bits Col) (d : Die) (i : Col) : Bool :=
  let before := (List.finRange 5).filter (· < i)
  let after := (List.finRange 5).filter (i < ·)
  if x i then
    if left d.val then !(before.any x) else !(after.any x)
  else
    if first d.val then before.all x
    else if last d.val then after.all x
    else !(before.all x || after.all x)

def wk (a b c d e : Bool) : Bits Col := fun i =>
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

set_option maxHeartbeats 4000000 in
theorem choose_gate (x y : Bits Col) (a : Two x) (b : Two y) (c : Two (addB x y)) :
    ∃ d, pickBool x d = y := by
  have q : ∀ a b c d e f g h i j : Bool,
      let u := wk a b c d e
      let v := wk f g h i j
      weight5 u = 2 → weight5 v = 2 → weight5 (addB u v) = 2 →
        ∃ r, ∀ l, pickBool u r l = v l := by decide +kernel
  have w (u : Bits Col) : wk (u 0) (u 1) (u 2) (u 3) (u 4) = u := by
    funext i; fin_cases i <;> rfl
  have z := q (x 0) (x 1) (x 2) (x 3) (x 4) (y 0) (y 1) (y 2) (y 3) (y 4)
  dsimp only at z
  rw [w,w] at z
  obtain ⟨r,g⟩ := z (two_eq.mp a) (two_eq.mp b) (two_eq.mp c)
  exact ⟨r,funext g⟩

def someBits (x : Col → Nat) (l : List Col) := l.foldr (fun i a => x i ||| a) 0
theorem someBits_spec (x : Col → Nat) (r : Nat) (l : List Col) :
    (someBits x l).testBit r = l.any (fun i => (x i).testBit r) := by
  induction l with
  | nil => exact Nat.zero_testBit _
  | cons i l ih => rw [show someBits x (i::l) = x i ||| someBits x l from rfl,
      Nat.testBit_or,ih,List.any_cons]

def select (w p a b : Nat) := (p &&& a) ||| ((w ^^^ p) &&& b)
def pick (k : Nat) (j : Fin k) (x : Col → Nat) (i : Col) :=
  let w := ones (6^k)
  let no := fun a => w ^^^ a
  let mux := select w
  let bef := (List.finRange 5).filter (· < i)
  let aft := (List.finRange 5).filter (i < ·)
  let inv := fun i => no (x i)
  let a := no (someBits inv bef)
  let b := no (someBits inv aft)
  mux (x i) (mux (field left k j) (no (someBits x bef)) (no (someBits x aft)))
    (mux (field first k j) a (mux (field last k j) b (no (a ||| b))))

theorem pick_spec {k r : Nat} (t : r < 6^k) (j : Fin k) (x : Col → Nat) (d : Die)
    (q : ∀ p, (field p k j).testBit r = p d.val) (i : Col) :
    (pick k j x i).testBit r = pickBool (fun l => (x l).testBit r) d i := by
  have mux (p a b) : (select (ones (6^k)) p a b).testBit r =
      if p.testBit r then a.testBit r else b.testBit r := by
    simp only [select,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,bit_ones,decide_eq_true t]
    cases p.testBit r <;> simp
  have inv (l : List Col) : (!(l.any (fun i => !((x i).testBit r)))) = l.all (fun i => (x i).testBit r) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.any_cons,List.all_cons,Bool.not_or,Bool.not_not,ih]
  simp only [pick,pickBool,mux,someBits_spec,Nat.testBit_xor,Nat.testBit_or,
    bit_ones,decide_eq_true t,Bool.true_xor,inv,q]
end FiveCDC.Parallel
