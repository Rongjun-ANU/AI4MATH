-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Std
import SnarkCovers.Transfer
import SnarkCovers.Rails
import SnarkCovers.Six
namespace SnarkCovers

/- At a claw, x,y,z count positive turns from 0,1,2 and a,b,c
count negative turns from 0,1,2. The last three margins count spokes. -/
structure Turns where
  x : Nat
  y : Nat
  z : Nat
  a : Nat
  b : Nat
  c : Nat

namespace Turns
variable (t u : Turns)
def pos := t.x + t.y + t.z
def four := t.pos + t.a + t.b + t.c = 4 ∧
  1 ≤ t.x+t.a ∧ 1 ≤ t.y+t.b ∧ 1 ≤ t.z+t.c ∧
  1 ≤ t.z+t.b ∧ 1 ≤ t.x+t.c ∧ 1 ≤ t.y+t.a ∧
  1 ≤ t.y+t.c ∧ 1 ≤ t.z+t.a ∧ 1 ≤ t.x+t.b
def six := t.x+t.a = 2 ∧ t.y+t.b = 2 ∧ t.z+t.c = 2 ∧
  t.z+t.b = 2 ∧ t.x+t.c = 2 ∧ t.y+t.a = 2
def sameMargins :=
  t.x+t.a = u.x+u.a ∧ t.y+t.b = u.y+u.b ∧ t.z+t.c = u.z+u.c ∧
  t.z+t.b = u.z+u.b ∧ t.x+t.c = u.x+u.c ∧ t.y+t.a = u.y+u.a
def near (r : Nat) := t.pos ≤ u.pos+r ∧ u.pos ≤ t.pos+r

theorem four_form (h : t.four) :
    (1 ≤ t.x ∧ 1 ≤ t.y ∧ 1 ≤ t.z) ∨ (1 ≤ t.a ∧ 1 ≤ t.b ∧ 1 ≤ t.c) := by
  have h' := h.2
  clear h
  omega

theorem six_form (h : t.six) :
    t.x = t.y ∧ t.y = t.z ∧ t.a = t.b ∧ t.b = t.c ∧ t.pos = 3*t.x := by
  unfold six at h
  unfold pos
  omega

theorem pair_invariant (h : t.sameMargins u) (g : t.near u 2) : t = u := by
  cases t
  cases u
  simp [sameMargins, near, pos] at *
  omega

theorem gap (h : t.four) : 3 ≤ t.pos ∨ t.pos ≤ 1 := by
  have p := t.four_form h
  have n := h.1
  clear h
  unfold pos at *
  omega

theorem flip_invariant (h : t.four) (j : u.four) (g : t.near u 1) :
    (3 ≤ t.pos ↔ 3 ≤ u.pos) := by
  have p := t.gap h
  have q := u.gap j
  clear h j
  unfold near at g
  omega
end Turns

namespace Four
-- Relative to the initial ordered pair AB, C denotes either remaining label.
inductive Q where
  | ab | ba | ac | ca | bc | cb | cc
  deriving DecidableEq, Repr
open Q

def branch : Q → Bool → Q × Q
  | ab, true => (ca,ca)
  | ab, false => (bc,bc)
  | ba, true => (cb,cb)
  | ba, false => (ac,ac)
  | ac, true => (ba,ca)
  | ac, false => (cb,cc)
  | ca, true => (bc,cc)
  | ca, false => (ab,ac)
  | bc, true => (ab,cb)
  | bc, false => (ca,cc)
  | cb, true => (ac,cc)
  | cb, false => (ba,bc)
  | cc, true => (ac,bc)
  | cc, false => (ca,cb)

def cls (p n : Fin 4) : Q :=
  if p = 0 then if n = 1 then ab else ac
  else if p = 1 then if n = 0 then ba else bc
  else if n = 0 then ca else if n = 1 then cb else cc

def next (p n z : Fin 4) (d : Bool) := if d then cls z p else cls n z

theorem branch_check : ∀ p n a b : Fin 4, ∀ d : Bool,
    p ≠ n → a ≠ b → a ≠ p → a ≠ n → b ≠ p → b ≠ n →
    let e := branch (cls p n) d
    (next p n a d, next p n b d) = e ∨ (next p n b d, next p n a d) = e := by
  decide +kernel

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

theorem masks_nodup (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    have inj (b : Bool) : ((masks n).map (b :: ·)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      simpa [List.Nodup] using ih
    rw [masks, List.nodup_append]
    refine ⟨inj _, inj _, ?_⟩
    simp

def accepts : Q → List Bool → List Bool → Bool
  | q, [], [] => decide (q = ba)
  | q, d :: ds, m :: ms =>
      if m then accepts (branch q d).1 ds ms || accepts (branch q d).2 ds ms
      else accepts q ds ms
  | _, _, _ => false

def count (q : Q) (w : List Bool) := (masks w.length).countP (accepts q w)

private theorem either_ge (l : List (List Bool)) (p r : List Bool → Bool) :
    l.countP p ≤ l.countP (fun x => p x || r x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a <;> cases hr : r a <;> simp <;> omega

theorem extend (q : Q) (d : Bool) (w : List Bool) :
    count q w + count (branch q d).1 w ≤ count q (d :: w) := by
  simp only [count, List.length_cons, masks, List.countP_append,
    List.countP_map, Function.comp_def, accepts, Bool.false_eq_true, ↓reduceIte]
  exact Nat.add_le_add_left (either_ge _ _ _) _

set_option maxHeartbeats 4000000 in
theorem base : ∀ a b c d e : Bool,
    let w := [a,b,c,d,e]
    5 ≤ count ab w ∧ 5 ≤ count ba w ∧ 5 ≤ count ac w ∧ 5 ≤ count ca w ∧
    5 ≤ count bc w ∧ 5 ≤ count cb w ∧ 5 ≤ count cc w := by
  decide +kernel

theorem lower (w : List Bool) (h : 5 ≤ w.length) (q : Q) :
    5 * 2^(w.length-5) ≤ count q w := by
  induction w generalizing q with
  | nil => simp at h
  | cons a w ih =>
    by_cases hw : 5 ≤ w.length
    · have x := extend q a w
      have u := ih hw q
      have v := ih hw (branch q a).1
      rw [List.length_cons, show w.length.succ - 5 = (w.length-5)+1 by omega,
          Nat.pow_succ, ← Nat.mul_assoc]
      omega
    · match w with
      | [b,c,d,e] =>
        have hh := base a b c d e
        change 5 ≤ count q [a,b,c,d,e]
        cases q <;> omega
      | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ =>
        simp only [List.length_cons, List.length_nil] at h hw
        omega
open Transfer
def value (v : V) : Q → Nat
  | ba => v.a
  | ac | cb => v.b
  | cc => v.c
  | bc | ca => v.d
  | ab => v.e

theorem collapse (q : Q) (v : V) :
    value (step4 v) q = 2 * value v q +
    value v (branch q true).1 + value v (branch q true).2 +
    value v (branch q false).1 + value v (branch q false).2 := by
  cases q <;> simp only [value, step4, branch] <;> omega
end Four
end SnarkCovers
