import SnarkRank.Word
/-! Kernel evaluation of the binary census.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Packed
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {i j d s n x y z b t r : Nat}

/-- Increasing indices of the set bits, bounded by the dimension. -/
def ones : Nat → Nat → List Nat
  | 0,z => if z.testBit 0 then [0] else []
  | n+1,z => if z == 0 then [] else
    ones n (z &&& full n) ++ (ones n (z >>> (2^n))).map (2^n + ·)

theorem memOnes (x z n : Nat) : x ∈ ones n z ↔ x < 2^n ∧ z.testBit x = true := by
  induction n generalizing z x with
  | zero =>
    cases h : z.testBit 0 <;> simp [ones,h,Nat.lt_one_iff] <;> grind
  | succ n ih =>
    by_cases e : z = 0
    · simp [ones,e]
    simp only [ones,beq_iff_eq,e,ite_false,List.mem_append,List.mem_map,ih,
      Nat.testBit_and,fullBit,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight,Nat.pow_succ]
    constructor
    · rintro (⟨l,h,_⟩|⟨y,⟨l,h⟩,rfl⟩) <;> exact ⟨by omega,h⟩
    · rintro ⟨l,h⟩
      by_cases t : x < 2^n
      · exact .inl ⟨t,h,t⟩
      exact .inr ⟨x-2^n,⟨by omega,by rwa [show 2^n+(x-2^n)=x by omega]⟩,by omega⟩

theorem uniqueOnes (n z : Nat) : (ones n z).Nodup := by
  induction n generalizing z with
  | zero => cases h : z.testBit 0 <;> simp [ones,h]
  | succ n ih =>
    rw [ones]
    split
    · simp
    apply List.pairwise_append.mpr
    refine ⟨ih _,List.pairwise_map.mpr ((ih _).imp (by intro a b h e; exact h (Nat.add_left_cancel e))),?_⟩
    intro a ha b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    have := ((memOnes ..).mp ha).1
    omega

/-- The two halves of a word are independent until the last addition. -/
def cat (d a b : Nat) := 2^(2^d) * b + a
def Fits (d z : Nat) := z < 2^(2^d)
theorem half (d z : Nat) :
    Fits d (z &&& full d) ∧ z = cat d (z &&& full d) (z >>> (2^d)) := by
  simp only [Fits,cat,full,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _),(Nat.div_add_mod _ _).symm⟩

theorem highFits (h : Fits (d+1) z) : Fits d (z >>> (2^d)) := by
  unfold Fits at *
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add]
  rwa [Nat.pow_succ,Nat.mul_two] at h

theorem catBits (h : Fits d x) (y i : Nat) :
    (cat d x y).testBit i =
      if i < 2^d then x.testBit i else y.testBit (i-2^d) :=
  Nat.testBit_two_pow_mul_add y h i

theorem catFits (a : Fits d x) (b : Fits d y) : Fits (d+1) (cat d x y) := by
  unfold Fits cat at *
  rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add]
  have h := Nat.mul_le_mul_left (2^(2^d)) b
  rw [Nat.mul_succ] at h
  omega

def lane (d i z : Nat) :=
  (z &&& stripe i d) + ((z >>> (2^i)) &&& stripe i d)

theorem laneLast (h : Fits d x) (k : Fits d y) : lane (d+1) d (cat d x y) = x+y := by
  simp only [lane,stripe,beq_self_eq_true,ite_true,full,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.and_two_pow_sub_one_eq_mod,cat,Nat.shiftRight_eq_div_pow]
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt h,Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt h,Nat.add_zero,Nat.mod_eq_of_lt k]

theorem noCross (hi : i < d) (hx : x < 2^d) (p : x.testBit i = false) :
    2^i + x < 2^d := by
  rw [← bump hi hx p]
  exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) hi) hx

def select (d i off z : Nat) := (z >>> off) &&& stripe i d

theorem selectFits (hi : i < d) (off z : Nat) : Fits d (select d i off z) := by
  have e : select d i off z &&& full d = select d i off z := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : j < 2^d <;> simp [select,stripeBit hi,h]
  exact e ▸ (half d (select d i off z)).1

theorem selectCat (hi : i < d) (ht : t ≤ 2^i) (a : Fits d x) (y : Nat) :
    select (d+1) i t (cat d x y) = cat d (select d i t x) (select d i t y) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [catBits (selectFits hi t x)]
  simp only [select,Nat.testBit_and,stripeBit hi,stripeBit (show i < d+1 by omega),
    Nat.testBit_shiftRight,catBits a]
  by_cases hj : j < 2^d
  · have lt := low_succ hj
    cases e : j.testBit i with
    | true => simp [hj]
    | false =>
      have k := noCross hi hj e
      simp [hj,lt,show t+j < 2^d by omega]
  · have e : j.testBit i = (j-2^d).testBit i := by
      exact (congrArg (fun v : Nat => v.testBit i) (show j = 2^d+(j-2^d) by omega)).trans
        (Nat.testBit_two_pow_add_gt hi _)
    simp [hj,show ¬t+j < 2^d by omega,show t+j-2^d=t+(j-2^d) by omega,e,
      show j < 2^(d+1) ↔ j-2^d < 2^d by rw [Nat.pow_succ]; omega]

theorem laneCat (hi : i < d) (a : Fits d x) (y : Nat) :
    lane (d+1) i (cat d x y) = cat d (lane d i x) (lane d i y) := by
  have e := selectCat hi (Nat.zero_le _) a y
  have f := selectCat hi (Nat.le_refl _) a y
  simp only [select,Nat.shiftRight_zero] at e f
  rw [lane,e,f]
  unfold cat lane
  rw [Nat.mul_add]
  omega

theorem laneFits (hi : i < d) (hz : Fits d z) : Fits d (lane d i z) := by
  induction d generalizing z with
  | zero => omega
  | succ d ih =>
    obtain ⟨a,e⟩ := half d z
    have b := highFits hz
    rw [e]
    by_cases eq : i = d
    · subst d
      rw [laneLast a b]
      have k : 2 ≤ 2^(2^i) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2^i from Nat.two_pow_pos _)
      unfold Fits at *
      rw [Nat.pow_succ,Nat.mul_two,Nat.pow_add]
      have h := Nat.mul_le_mul_left (2^(2^i)) k
      omega
    have t : i < d := by omega
    rw [laneCat t a]
    exact catFits (ih t a) (ih t b)

def stages (d : Nat) : Nat → Nat → Nat
| 0, z => z
| i+1,z => lane d i (stages d i z)

theorem stageFits (hi : i ≤ d) (hz : Fits d z) : Fits d (stages d i z) := by
  induction i with
  | zero => exact hz
  | succ i ih => exact laneFits hi (ih (by omega))

theorem stageCat (hi : i ≤ d) (a : Fits d x) (y : Nat) :
    stages (d+1) i (cat d x y) = cat d (stages d i x) (stages d i y) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stages,ih (by omega),laneCat hi (stageFits (by omega) a)]
    rfl

def weight (d z : Nat) := stages d d (z &&& full d)

theorem stagesCount (h : Fits d z) : stages d d z = (ones d z).length := by
  induction d generalizing z with
  | zero =>
    change z < 2 at h
    have : z = 0 ∨ z = 1 := by omega
    rcases this with rfl|rfl <;> decide
  | succ d ih =>
    obtain ⟨a,e⟩ := half d z
    have b := highFits h
    rw [stages]
    conv => lhs; rw [e,stageCat (Nat.le_refl _) a,laneLast
      (stageFits (Nat.le_refl _) a) (stageFits (Nat.le_refl _) b),ih a,ih b]
    by_cases ez : z = 0
    · have nz : ones d 0 = [] := by cases d <;> simp [ones]
      simp [ez,nz,ones]
    simp [ones,ez]

theorem count (d z : Nat) : weight d z = (ones d z).length := by
  rw [weight,stagesCount (half d z).1]
  apply List.Perm.length_eq
  apply List.perm_ext_iff_of_nodup (uniqueOnes _ _) (uniqueOnes _ _) |>.mpr
  intro x
  simp [memOnes,and_left_comm,and_comm]

end SnarkRank.Search.Packed
