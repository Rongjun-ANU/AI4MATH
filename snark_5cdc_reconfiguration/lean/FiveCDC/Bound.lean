-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Search
namespace FiveCDC.Parallel
open Graph
variable {n m k : Nat} {E : Type} {L : Stars (Fin n) (Fin m)}

def ord (x y : Bits E) : List E → Bool
  | [] => true
  | i::l => if x i == y i then ord x y l else y i

theorem totalOrd (x y : Bits E) (l : List E) : ord x y l = true ∨ ord y x l = true := by
  induction l with
  | nil => exact .inl rfl
  | cons i l ih =>
    simp only [ord]; cases x i <;> cases y i <;> simp [ih]

def ordered (w : Nat) (x y : E → Nat) : List E → Nat
  | [] => ones w
  | i::l => select (ones w) (x i ^^^ y i) (y i) (ordered w x y l)

theorem ordered_bit {w r : Nat} (h : r < w) (x y : E → Nat) (l : List E) :
    (ordered w x y l).testBit r = ord (fun i => (x i).testBit r) (fun i => (y i).testBit r) l := by
  induction l with
  | nil => simp [ordered,bit_ones,h,ord]
  | cons i l ih =>
    rw [ordered,ord]
    simp only [select,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,bit_ones,decide_eq_true h,ih]
    cases (x i).testBit r <;> cases (y i).testBit r <;> simp

-- Reject weights 0, 4 and 5. This necessary test suffices on forced columns.
def accept (w : Nat) (x : Col → Nat) :=
  let a := x 0 &&& x 1
  let b := x 2 &&& x 3
  let c := x 0 ||| x 1
  let d := x 2 ||| x 3
  (c ||| d ||| x 4) &&& (w ^^^ ((a &&& b) ||| (x 4 &&& ((a &&& d) ||| (b &&& c)))))
theorem accept_bit {w r : Nat} (t : r < w) (x : Col → Nat)
    (v : Two (fun i => (x i).testBit r)) : (accept (ones w) x).testBit r = true := by
  have a := two_eq.mp v
  unfold weight5 at a
  simp only [accept,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,bit_ones,decide_eq_true t]
  exact (show ∀ a b c d e : Bool, a.toNat+b.toNat+c.toNat+d.toNat+e.toNat = 2 →
    ((a || b || (c || d) || e) &&
      (true ^^ ((a && b && (c && d)) || (e && ((a && b && (c || d)) ||
      (c && d && (a || b))))))) = true by decide) _ _ _ _ _ a

def prodBits (w : Nat) (x : E → Nat) (l : List E) :=
  l.foldr (fun i a => x i &&& a) (ones w)
theorem prod_spec {w r : Nat} (h : r < w) (x : E → Nat) (l : List E) :
    (prodBits w x l).testBit r = true ↔ ∀ i ∈ l, (x i).testBit r = true := by
  induction l with
  | nil => simp [prodBits,bit_ones,h]
  | cons a l ih =>
    rw [show prodBits w x (a::l) = x a &&& prodBits w x l from rfl,Nat.testBit_and,
      Bool.and_eq_true,ih]
    simp

def screen (P : Plan n m k) (check compare : List (Fin m)) :=
  let w := 6^k
  ordered w (fun e => P.plane e 3) (fun e => P.plane e 4) compare &&&
    prodBits w (fun e => accept (ones w) (P.plane e)) check

theorem upper {P : Plan n m k} (h : P.ok L) (check compare : List (Fin m))
    (d : Nat) (q : 6^k ≤ 2^d) : total (code L) ≤ count d (6^k) (screen P check compare) := by
  let T := {r : Fin (6^k) // (screen P check compare).testBit r.val = true}
  have f (x : State (code L)) : ∃ r : T, Same x.out.val (read P.plane r.val.val) := by
    obtain ⟨s,g⟩ := frame_exists (Graph.star L P.root) x.out.property
    let A := fun i => x.out.val (s i)
    have ha : Same x.out.val A := ⟨s,fun _ => rfl⟩
    have b : ∃ B, Same x.out.val B ∧ (∀ i a, B i (L P.root a) = patternB i a) ∧
        ord (B 3) (B 4) compare = true := by
      rcases totalOrd (A 3) (A 4) compare with u|u
      · exact ⟨A,ha,g,u⟩
      refine ⟨fun i => A (Equiv.swap 3 4 i), ha.trans ⟨Equiv.swap 3 4, fun _ => rfl⟩,?_,?_⟩
      · intro i a
        exact (g _ _).trans ((show ∀ i a, patternB (Equiv.swap 3 4 i) a = patternB i a
          by decide +kernel) i a)
      · simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right] using u
    obtain ⟨B,v,w,o⟩ := b
    have z := v.valid x.out.property
    obtain ⟨r,t,p⟩ := coverRows h z w
    refine ⟨⟨⟨r,t⟩,?_⟩,p.symm ▸ v⟩
    change (screen P check compare).testBit r = true
    rw [screen,Nat.testBit_and,Bool.and_eq_true,ordered_bit t,prod_spec t]
    subst B
    exact ⟨o,fun i _ => accept_bit t _ (z.2 i)⟩
  have inj : Function.Injective (fun x => (f x).choose) := by
    intro x y e
    have a := (f x).choose_spec
    change (f x).choose = (f y).choose at e
    rw [e] at a
    exact x.out_eq.symm.trans ((state_eq.mpr (a.trans (f y).choose_spec.symm)).trans y.out_eq)
  rw [count_card q,← Fintype.card_subtype]
  exact Fintype.card_le_of_injective _ inj
end FiveCDC.Parallel
