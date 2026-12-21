import SnarkRank.WeightWord
/-! Kernel evaluation of the binary census.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Packed
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {i j d s n x y z b t r : Nat}


/-- A branch changes coordinates on the current quotient. The backward map
chooses representatives. Both maps are linear on binary coordinates. -/
structure Step where
  p : Nat → Nat
  q : Nat → Nat
  push : Nat → Nat

structure Covers (v : Step) (d e s : Nat) : Prop where
  lin : Linear v.p
  lin' : Linear v.q
  small : ∀ x, x < 2^d → v.p x < 2^e
  back : ∀ y, y < 2^e → v.q y < 2^d
  right : ∀ y, y < 2^e → v.p (v.q y) = y
  fixes : ∀ x, x < 2^s → v.p x = x
  bits : ∀ z y, y < 2^e → ((v.push z).testBit y = true ↔
      ∃ x < 2^d, z.testBit x = true ∧ v.p x = y)

def exchange (i s x : Nat) :=
  if x.testBit i ^^ x.testBit s then (2^i ^^^ 2^s) ^^^ x else x

def swap (i s z : Nat) :=
  let m := stripe i (i+1) ^^^ stripe s (i+1)
  z ^^^ ((z ^^^ flip (i+1) i (flip (i+1) s z)) &&& m)

def pivot (i s : Nat) : Step := ⟨exchange i s,exchange i s,swap i s⟩

theorem transvection {f : Nat → Bool} (a : Nat) (add : ∀ x y, f (x ^^^ y) = (f x ^^ f y)) :
    Linear (fun x => if f x then a ^^^ x else x) := by
  intro x y
  simp only [add]
  cases f x <;> cases f y <;> simp <;> first | ac_rfl | exact (cancel ..).symm

theorem exLin (i s) : Linear (exchange i s) := by
  apply transvection (f:=fun x => x.testBit i ^^ x.testBit s)
  intro x y
  simp only [Nat.testBit_xor,Bool.xor_assoc,Bool.xor_left_comm]

theorem exSmall (hs : s ≤ i) (hx : x < 2^(i+1)) : exchange i s x < 2^(i+1) := by
  unfold exchange
  split
  · exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (nextPower i)
      (Nat.pow_lt_pow_right (by decide) (show s < i+1 by omega))) hx
  · exact hx

theorem exTwice (i s x) : exchange i s (exchange i s x) = x := by
  by_cases e : i = s
  · subst s; simp [exchange]
  unfold exchange
  cases h : x.testBit i <;> cases k : x.testBit s <;>
    simp [Nat.testBit_two_pow_self,Nat.testBit_two_pow_of_ne e,
      Nat.testBit_two_pow_of_ne (Ne.symm e),h,k,← Nat.xor_assoc] <;>
    rw [Nat.xor_assoc (2^i) (2^s),Nat.xor_comm (2^s) (2^i)] <;>
    simp [← Nat.xor_assoc]

theorem exFix (hs : s ≤ i) (hx : x < 2^s) : exchange i s x = x := by
  have h := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hs)
  simp [exchange,Nat.testBit_lt_two_pow h,Nat.testBit_lt_two_pow hx]

theorem exPower (i s) : exchange i s (2^i) = 2^s := by
  by_cases e : i = s
  · subst s; simp [exchange]
  simp [exchange,Nat.testBit_two_pow_self,Nat.testBit_two_pow_of_ne e]
  rw [Nat.xor_comm (2^i) (2^s),Nat.xor_assoc]
  simp

theorem exBit (hs : s ≤ i) (hx : x < 2^(i+1)) (z) :
    (swap i s z).testBit x = z.testBit (exchange i s x) := by
  have lt : s < i+1 := by omega
  have ht := Nat.xor_lt_two_pow (nextPower i) hx
  simp only [swap,Nat.testBit_xor,Nat.testBit_and,flipBit (Nat.lt_succ_self _) hx,
    flipBit lt ht,stripeBit (Nat.lt_succ_self _) x,stripeBit lt x,hx,decide_true,
    Bool.true_and,exchange,Nat.xor_comm (2^i) (2^s),Nat.xor_assoc]
  cases x.testBit i <;> cases x.testBit s <;> simp

theorem pivotOK (hs : s ≤ i) : Covers (pivot i s) (i+1) (i+1) s := by
  refine ⟨exLin i s,exLin i s,fun _ => exSmall hs,fun _ => exSmall hs,fun y _ => exTwice i s y,
    fun _ => exFix hs,?_⟩
  intro z y hy
  simp only [pivot,exBit hs hy]
  constructor
  · exact fun p => ⟨_,exSmall hs hy,p,exTwice ..⟩
  · rintro ⟨x,_,p,rfl⟩; rwa [exTwice]

def projectDown (i t x : Nat) :=
  if x.testBit i then (2^i ^^^ t) ^^^ x else x

def collapse (i s t z : Nat) :=
  (z &&& full i) ||| shift i s t (z >>> (2^i))

def dep (i s t : Nat) : Step := ⟨projectDown i t,id,collapse i s t⟩

theorem pdLow (hx : x < 2^i) (t) : projectDown i t x = x := by
  simp [projectDown,Nat.testBit_lt_two_pow hx]

theorem pdHigh (hx : x < 2^i) (t) : projectDown i t (2^i ^^^ x) = t ^^^ x := by
  simp [projectDown,Nat.testBit_lt_two_pow hx,Nat.testBit_two_pow_self,cancel]

theorem depOK (hs : s ≤ i) (ht : t < 2^s) : Covers (dep i s t) (i+1) i s := by
  have st := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hi := Nat.lt_of_lt_of_le ht st
  refine ⟨transvection (f:=fun x => x.testBit i) _ (fun _ _ => Nat.testBit_xor ..),
    fun _ _ => rfl,?_,fun _ h => low_succ h,fun _ h => pdLow h _,
    fun _ h => pdLow (Nat.lt_of_lt_of_le h st) _,?_⟩
  · intro x hx
    change projectDown i t x < _
    rcases splitBit hx with l|⟨y,hy,rfl⟩
    · rwa [pdLow l]
    · rw [pdHigh hy]; exact Nat.xor_lt_two_pow hi hy
  · intro z y hy
    have h := Nat.xor_lt_two_pow hi hy
    simp only [dep,collapse,Nat.testBit_or,Nat.testBit_and,fullBit,hy,decide_true,
      Bool.and_true,shiftBit hs ht hy,Nat.testBit_shiftRight,← high h,Bool.or_eq_true]
    constructor
    · rintro (p|p)
      · exact ⟨_,low_succ hy,p,pdLow hy t⟩
      · exact ⟨_,Nat.xor_lt_two_pow (nextPower i) (low_succ h),p,by
          rw [pdHigh h,← Nat.xor_assoc]; simp⟩
    · rintro ⟨x,hx,p,rfl⟩
      rcases splitBit hx with l|⟨u,hu,rfl⟩
      · left; rwa [pdLow l]
      · right; rw [pdHigh hu,← Nat.xor_assoc t]; simpa

end SnarkRank.Search.Packed
