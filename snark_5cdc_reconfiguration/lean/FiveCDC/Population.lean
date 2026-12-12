-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Parallel
namespace FiveCDC.Parallel
-- Binary digits, least significant first. Each natural is a column of bits.
def value (r : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (x.testBit r).toNat + 2 * value r xs

-- Add two rows separated by w positions, for all starting positions at once.
def merge (w : Nat) : List Nat → Nat → List Nat
  | [],carry => [carry]
  | x::xs,carry =>
    let y := x >>> w
    (x ^^^ y ^^^ carry)::merge w xs ((x &&& y) ||| ((x ^^^ y) &&& carry))

theorem merge_spec (r w c : Nat) (l : List Nat) :
    value r (merge w l c) = value r l + value (w+r) l + (c.testBit r).toNat := by
  induction l generalizing c with
  | nil => simp [value,merge]
  | cons x xs ih =>
    simp only [value,merge,ih,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
    have a := (show ∀ a b d : Bool, (a ^^ b ^^ d).toNat +
        2 * ((a && b) || ((a ^^ b) && d)).toNat = a.toNat + b.toNat + d.toNat by decide)
      (x.testBit r) (x.testBit (w+r)) (c.testBit r)
    omega

-- The lower half suffices after a merge. Discard high bits to keep memory linear.
def crop (w : Nat) (l : List Nat) := l.map (· &&& ones w)
theorem crop_spec {r w : Nat} (h : r < w) (l : List Nat) :
    value r (crop w l) = value r l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [crop,List.map_cons,value,Nat.testBit_and,bit_ones,decide_eq_true h,Bool.and_true]
    rw [show value r (xs.map (· &&& ones w)) = _ from ih]

def pop : Nat → List Nat → Nat
  | 0,l => value 0 l
  | d+1,l => pop d (crop (2^d) (merge (2^d) l 0))

theorem pop_spec (d : Nat) (l : List Nat) :
    pop d l = ∑ r ∈ Finset.range (2^d), value r l := by
  induction d generalizing l with
  | zero => simp [pop]
  | succ d ih =>
    rw [pop,ih,Nat.pow_succ,Nat.mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r h
    rw [crop_spec (Finset.mem_range.mp h),merge_spec,Nat.zero_testBit,Bool.toNat_false,Nat.add_zero]

def count (d w x : Nat) := pop d [x &&& ones w]
theorem count_card {d w : Nat} (h : w ≤ 2^d) (x : Nat) :
    count d w x = (Finset.univ.filter (fun r : Fin w => x.testBit r.val = true)).card := by
  have e : (Finset.range (2^d)).filter (fun r => (x &&& ones w).testBit r = true) =
      (Finset.univ.filter fun r : Fin w => x.testBit r.val = true).image Fin.val := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_range,Nat.testBit_and,bit_ones,Bool.and_eq_true,
      decide_eq_true_eq,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,q,t⟩; exact ⟨⟨r,t⟩,q,rfl⟩
    · rintro ⟨i,q,rfl⟩; exact ⟨i.isLt.trans_le h,q,i.isLt⟩
  have v := congrArg Finset.card e
  rw [Finset.card_image_of_injective _ Fin.val_injective,Finset.card_filter] at v
  rw [count,pop_spec,← v]
  apply Finset.sum_congr rfl
  intro r _
  rw [value,value]
  cases (x &&& ones w).testBit r <;> rfl
end FiveCDC.Parallel
