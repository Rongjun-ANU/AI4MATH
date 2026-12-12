-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Bound
namespace FiveCDC.Parallel
variable {w r : Nat}
-- A carry enters at the low end. The initial bit chooses < or ≤.
def compareCols (w : Nat) : List Nat → List Nat → Nat → Nat
  | a::x,b::y,c => compareCols w x y (select w (a ^^^ b) b c)
  | _,_,c => c

theorem compare_spec (h : r < w) (x y : List Nat) (e : x.length = y.length) (c : Nat) :
    (compareCols (ones w) x y c).testBit r = true ↔
    value r x < value r y ∨ (value r x = value r y ∧ c.testBit r = true) := by
  induction x generalizing y c with
  | nil => cases y <;> simp_all [value,compareCols]
  | cons a x ih =>
    cases y with
    | nil => simp at e
    | cons b y =>
      rw [compareCols,ih y (by simpa using e),value,value]
      simp only [select,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,bit_ones,decide_eq_true h]
      cases a.testBit r <;> cases b.testBit r <;> cases c.testBit r <;> simp <;> omega

def dropRows (x : List Nat) (d : Nat) := x.map (· >>> d)
theorem dropRows_spec (x : List Nat) (d : Nat) :
    value r (dropRows x d) = value (r+d) x := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [show dropRows (a::x) d = (a >>> d)::dropRows x d from rfl,
      value,value,Nat.testBit_shiftRight,ih]; simp [Nat.add_comm]

def allOn (w x : Nat) := (x &&& ones w) = ones w
instance (w x : Nat) : Decidable (allOn w x) := by unfold allOn; infer_instance
theorem allOn.bit {x : Nat} (q : allOn w x) (h : r < w) : x.testBit r = true := by
  have t := congrArg (fun a : Nat => a.testBit r) q
  simpa only [Nat.testBit_and,bit_ones,decide_eq_true h,Bool.and_true] using t

def rising (w : Nat) (x : List Nat) :=
  allOn (w-1) (compareCols (ones w) x (dropRows x 1) 0)
instance (w : Nat) (x : List Nat) : Decidable (rising w x) := by unfold rising; infer_instance
theorem rising.mono {x : List Nat} (q : rising w x) : StrictMono (fun i : Fin w => value i.val x) := by
  cases w with
  | zero => intro i; exact Fin.elim0 i
  | succ w =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have u := (compare_spec i.castSucc.isLt x (dropRows x 1) (by simp [dropRows]) 0).mp
      (allOn.bit q (show i.castSucc.val < w+1-1 from i.isLt))
    simp only [dropRows_spec,Nat.zero_testBit,Bool.false_eq_true,and_false,or_false] at u
    exact u

def serial {α : Type} (l : List α) (f : α → Bool) :=
  value 0 (l.map (fun i => (f i).toNat))
theorem serial_map {α : Type} (l : List α) (x : α → Nat) :
    value r (l.map x) = serial l (fun i => (x i).testBit r) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold serial at *
    simp only [List.map_cons,value,ih]
    cases (x a).testBit r <;> rfl

theorem serial_inj {α : Type} {l : List α} {x y : α → Bool} (h : serial l x = serial l y) :
    ∀ i ∈ l, x i = y i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change ((x a).toNat.testBit 0).toNat + 2*serial l x =
      ((y a).toNat.testBit 0).toNat + 2*serial l y at h
    have p : x a = y a ∧ serial l x = serial l y := by
      cases e : x a <;> cases f : y a <;> rw [e,f] at h <;> simp [Nat.testBit_zero] at h ⊢ <;> omega
    intro i u
    rcases List.mem_cons.mp u with rfl|u
    · exact p.1
    · exact ih p.2 i u

theorem value_congr {x y : List Nat} {s : Nat} (h : x.map (·.testBit r) = y.map (·.testBit s)) :
    value r x = value s y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [value]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [value,value,h.1,ih h.2]

theorem ordered_perm {x y : Col → Nat} (a : Monotone x) (b : Monotone y)
    (s : Equiv.Perm Col) (p : ∀ i, y i = x (s i)) : x = y := by
  have side (u v : Col → Nat) (f : Monotone u) (g : Monotone v)
      (t : Equiv.Perm Col) (z : ∀ i, v i = u (t i)) (i : Col) : u i ≤ v i := by
    by_contra! h
    let emb : Fin (i.val+1) → Col := fun j => ⟨j.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) i.isLt⟩
    have k (j : Fin (i.val+1)) : (t (emb j)).val < i.val := by
      by_contra! w
      have p := g (show emb j ≤ i from Nat.le_of_lt_succ j.isLt)
      rw [z] at p
      exact h.not_ge ((f (show i ≤ t _ from w)).trans p)
    let l : Fin (i.val+1) → Fin i.val := fun j => ⟨_,k j⟩
    have inj : Function.Injective l := by
      intro j k e
      have q := congrArg Fin.val e
      have p : t (emb j) = t (emb k) := Fin.ext q
      have u := congrArg Fin.val (t.injective p)
      exact Fin.ext u
    have t' := Fintype.card_le_of_injective l inj
    simp at t'; omega
  exact funext fun i => Nat.le_antisymm (side _ _ a b s p i)
    (side _ _ b a s.symm (fun j => by simp [p]) i)
end FiveCDC.Parallel
