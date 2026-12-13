import SnarkRank.Binary
/-! Kernel evaluation of the binary census.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search.Packed
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {i j d s n x y z b t r : Nat}

def full (i : Nat) := (1 <<< (2^i)) - 1
def stripe (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if i == n then full n else
    let a := stripe i n
    a ||| (a <<< (2^n))

def flip (d i z : Nat) :=
  let m := stripe i d
  ((z &&& m) <<< (2^i)) ||| ((z >>> (2^i)) &&& m)

theorem high (hx : x < 2^i) : 2^i ^^^ x = 2^i + x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases e : i = j
  · subst j
    simp [Nat.testBit_two_pow_add_eq]
  by_cases l : j < i
  · simp [e,Nat.testBit_two_pow_add_gt l]
  have a := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n:=2) (by decide) (show i ≤ j by omega))
  have b : 2^i + x < 2^j := by
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (n:=2) (by decide) (show i+1 ≤ j by omega))
    rw [Nat.pow_succ]; omega
  simp [e,Nat.testBit_lt_two_pow a,Nat.testBit_lt_two_pow b]

theorem bump (hi : i < d) (hx : x < 2^d) (h : x.testBit i = false) :
    2^i ^^^ x = 2^i + x := by
  induction d generalizing x with
  | zero => omega
  | succ d ih =>
    rcases splitBit hx with l|⟨y,hy,rfl⟩
    · by_cases e : i = d
      · subst d; exact high l
      exact ih (by omega) l h
    have ne : d ≠ i := by
      rintro rfl
      simp [Nat.testBit_two_pow_self,Nat.testBit_lt_two_pow hy] at h
    simp [Nat.testBit_two_pow_of_ne ne] at h
    have lt : i < d := by omega
    rw [show 2^i ^^^ (2^d ^^^ y) = 2^d ^^^ (2^i ^^^ y) by ac_rfl,
      high (Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) lt) hy),high hy,ih lt hy h]
    omega

@[simp] theorem fullBit (n x) : (full n).testBit x = decide (x < 2^n) := by
  simp [full,Nat.shiftLeft_eq]

theorem stripeBit (hi : i < d) (x : Nat) :
    (stripe i d).testBit x = (decide (x < 2^d) && !(x.testBit i)) := by
  induction d generalizing x with
  | zero => omega
  | succ d ih =>
    rw [stripe]
    by_cases e : i = d
    · subst d
      simp only [beq_self_eq_true,ite_true,fullBit]
      by_cases l : x < 2^i
      · simp [l,low_succ l,Nat.testBit_lt_two_pow l]
      by_cases lt : x < 2^(i+1)
      · simp [l,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_gt l) lt]
      simp [l,lt]
    have lt : i < d := by omega
    simp only [beq_iff_eq,e,ite_false,Nat.testBit_or,Nat.testBit_shiftLeft,ih lt]
    by_cases l : x < 2^d
    · simp [l,low_succ l,show ¬ x ≥ 2^d by omega]
    have eq : x.testBit i = (x - 2^d).testBit i := by
      exact (congrArg (fun a : Nat => a.testBit i)
        (show x = 2^d + (x - 2^d) by omega)).trans (Nat.testBit_two_pow_add_gt lt _)
    simp [l,show x ≥ 2^d by omega,eq,show x - 2^d < 2^d ↔ x < 2^(d+1) by rw [Nat.pow_succ]; omega]

theorem flipBit (hi : i < d) (hx : x < 2^d) (z) :
    (flip d i z).testBit x = z.testBit (2^i ^^^ x) := by
  simp only [flip,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
    Nat.testBit_and,stripeBit hi,hx,decide_true,Bool.true_and]
  have l := Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) hi) hx
  cases e : x.testBit i with
  | false =>
    rw [bump hi hx e]
    by_cases t : x ≥ 2^i
    · have k : (x-2^i).testBit i = true := by
        have q := Nat.testBit_two_pow_add_eq (x-2^i) i
        rw [show 2^i+(x-2^i)=x by omega,e] at q
        simpa using q.symm
      simp [k]
    · simp [t]
  | true =>
    have k : (2^i ^^^ x).testBit i = false := by simp [Nat.testBit_two_pow_self,e]
    have q := bump hi l k
    rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at q
    have eq : x-2^i = 2^i ^^^ x := by omega
    simp [eq,k,l,show x ≥ 2^i by omega]

def shift (d : Nat) : Nat → Nat → Nat → Nat
 | 0, _, z => z
 | n+1, x, z =>
   if x == 0 then z else
   let w := shift d n (x &&& (2^n-1)) z
   if x.testBit n then flip d n w else w

theorem shiftBit (hn : n ≤ d) (ht : t < 2^n) (hx : x < 2^d) (z) :
    (shift d n t z).testBit x = z.testBit (t ^^^ x) := by
  induction n generalizing x t with
  | zero =>
    have : t = 0 := by simp at ht; omega
    simp [this,shift]
  | succ n ih =>
    rw [shift]
    by_cases h : t = 0
    · simp [h]
    rw [ite_eq_right (by simpa using h : ¬(t == 0) = true)]
    rcases splitBit ht with l|⟨u,hu,rfl⟩
    · rw [Nat.testBit_lt_two_pow l,ite_eq_right (by decide),
        Nat.and_two_pow_sub_one_of_lt_two_pow l,ih (by omega) l hx]
    have hi : n < d := hn
    have a := Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) hi) hx
    have e : (2^n ^^^ u) &&& (2^n-1) = u := by
      rw [Nat.and_two_pow_sub_one_eq_mod, high hu,Nat.add_mod_left,Nat.mod_eq_of_lt hu]
    simp only [e,Nat.testBit_xor,Nat.testBit_two_pow_self,Nat.testBit_lt_two_pow hu,
      Bool.true_xor,Bool.not_false,ite_true,flipBit hi hx,ih (by omega) hu a]
    rw [Nat.xor_comm (2^n) u,Nat.xor_assoc]

def join (d i l h : Nat) := if h == 0 then l else l ||| flip d i h

def conv (d : Nat) : Nat → Nat → Nat → Nat
| 0,x,z => if x.testBit 0 then z else 0
| n+1,x,z =>
  if x == 0 then 0 else
  join d n (conv d n (x &&& full n) z) (conv d n (x >>> (2^n)) z)

theorem joinBit (hn : n < d) (hx : x < 2^d) (l h) :
    (join d n l h).testBit x = (l.testBit x || h.testBit (2^n ^^^ x)) := by
  by_cases e : h = 0 <;> simp [join,e,flipBit hn hx]

theorem convBit (hn : n ≤ d) (hx : x < 2^d) (a b : Nat) :
    (conv d n a b).testBit x = true ↔
      ∃ y < 2^n, a.testBit y = true ∧ b.testBit (y ^^^ x) = true := by
  induction n generalizing a x with
  | zero =>
    simp [conv,Nat.lt_one_iff]
    split <;> simp_all
  | succ n ih =>
    rw [conv]
    by_cases e : a = 0
    · simp [e]
    have lo : n < d := hn
    have h := Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) lo) hx
    rw [ite_eq_right (by simpa using e : ¬(a == 0) = true),joinBit lo hx,Bool.or_eq_true,
      ih (by omega) hx,ih (by omega) h]
    simp only [Nat.testBit_and,fullBit,Bool.and_eq_true,decide_eq_true_eq,
      Nat.testBit_shiftRight]
    constructor
    · rintro (⟨y,hy,⟨p,_⟩,q⟩|⟨y,hy,p,q⟩)
      · exact ⟨y,low_succ hy,p,q⟩
      · refine ⟨_,Nat.xor_lt_two_pow (nextPower n) (low_succ hy),by rwa [high hy],?_⟩
        rwa [Nat.xor_comm (2^n) y,Nat.xor_assoc]
    · rintro ⟨y,hy,p,q⟩
      rcases splitBit hy with l|⟨u,hu,rfl⟩
      · exact .inl ⟨_,l,⟨p,l⟩,q⟩
      · exact .inr ⟨u,hu,by rwa [← high hu],by rwa [Nat.xor_comm (2^n) u,Nat.xor_assoc] at q⟩

def scatter : List Nat → Nat
  | [] => 0
  | x::xs => (1 <<< x) ||| scatter xs

theorem scatterBit (xs : List Nat) (x : Nat) :
    (scatter xs).testBit x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [scatter]
  | cons y ys ih =>
    rw [scatter,Nat.testBit_or,Bool.or_eq_true,ih,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons,eq_comm (a:=x)]

def triples (d w : Nat) := conv d d w (conv d d w w)

theorem triplesBit (xs : List Nat) (sm : ∀ x ∈ xs, x < 2^d) (hx : x < 2^d) :
    (triples d (scatter xs)).testBit x = true ↔
      ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, a ^^^ b ^^^ c = x := by
  rw [triples,convBit (Nat.le_refl _) hx]
  simp only [scatterBit]
  have eq (a b : Nat) : a ^^^ b ^^^ (b ^^^ (a ^^^ x)) = x := by
    rw [Nat.xor_assoc,← Nat.xor_assoc b,Nat.xor_self,Nat.zero_xor,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  constructor
  · rintro ⟨a,ha,ma,p⟩
    obtain ⟨b,_,mb,mc⟩ := (convBit (Nat.le_refl _) (Nat.xor_lt_two_pow ha hx) _ _).mp p
    exact ⟨_,ma,_,(scatterBit _ _).mp mb,_,(scatterBit _ _).mp mc,eq a b⟩
  · rintro ⟨a,ma,b,mb,c,mc,rfl⟩
    refine ⟨a,sm a ma,ma,(convBit (Nat.le_refl _) (Nat.xor_lt_two_pow (sm a ma) hx) _ _).mpr
      ⟨b,sm b mb,(scatterBit _ _).mpr mb,?_⟩⟩
    simpa [← Nat.xor_assoc,Nat.xor_comm b a,cancel] using
      (show (scatter xs).testBit c = true from (scatterBit _ _).mpr mc)

end SnarkRank.Search.Packed
