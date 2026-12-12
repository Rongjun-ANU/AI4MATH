-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Flow
import Z4.Rows
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Tube
open Cyclic
abbrev Lane := Fin 5
abbrev Pos (n : Nat) := Fin (n+2) × Bool × Lane
abbrev Dart (n : Nat) := Pos n × P

def next (i : Lane) : Lane := ⟨(i.val+1)%5,by omega⟩
def prev (i : Lane) : Lane := ⟨(i.val+4)%5,by omega⟩
def turn (t : Bool) (i : Lane) : Lane := if t then next (next (next i)) else i
def back (t : Bool) (i : Lane) : Lane := if t then next (next i) else i
def forward (t : Bool) (i : Lane) (p : P) := turn t (if p = 1 then i else next i)
def reverse (t : Bool) (i : Lane) (p : P) := if p = 1 then back t i else prev (back t i)
def rim (i : Lane) (p : P) := if p = 1 then next i else prev i
def other (p : P) : P := if p = 1 then 2 else 1
def skew (n j : Nat) := decide (j = 0 ∧ n%4 = 1)

theorem laneFacts : (∀ i : Lane, ∀ p : P, p ≠ 0 → other p ≠ 0 ∧ other (other p) = p ∧
    rim (rim i p) (other p) = i ∧ rim i p ≠ i) ∧
    ∀ t : Bool, ∀ i : Lane, ∀ p : P, reverse t (forward t i p) p = i ∧
      forward t (reverse t i p) p = i := by decide

def pair (n : Nat) (d : Dart n) : Dart n :=
  let ((j,s,i),p) := d
  if p = 0 then ((j,!s,i),0)
  else if s then
    if h : j.val ≤ n then ((⟨j.val+1,by omega⟩,false,forward (skew n j.val) i p),p)
    else ((j,true,rim i p),other p)
  else if h : 0 < j.val then ((⟨j.val-1,by omega⟩,true,reverse (skew n (j.val-1)) i p),p)
    else ((j,false,rim i p),other p)

theorem twice (n : Nat) : Function.Involutive (pair n) := by
  rintro ⟨⟨⟨j,hj⟩,s,i⟩,p⟩
  by_cases hp : p = 0
  · subst p; simp [pair]
  have r := laneFacts.1 i p hp
  cases s
  · by_cases h : 0 < j
    · have a : j-1 ≤ n := by omega
      simp [pair,hp,h,a,(laneFacts.2 _ i p).2, Nat.sub_add_cancel h]
    · simp [pair,hp,h,r.1,r.2.1,r.2.2.1]
  · by_cases h : j ≤ n
    · simp [pair,hp,h,(laneFacts.2 _ i p).1]
    · simp [pair,hp,h,r.1,r.2.1,r.2.2.1]

def graph (n : Nat) : Net (Pos n) where
  link := pair n
  inv := twice n
  free := by
    rintro ⟨⟨⟨j,hj⟩,s,i⟩,p⟩
    by_cases h : p = 0
    · subst p; cases s <;> simp [pair]
    have r := (laneFacts.1 i p h).2.2.2
    cases s <;> simp only [pair,ite_eq_right h,Bool.false_eq_true,ite_false,ite_true] <;> split <;> simp [r]

def point (z : Z) : Point := ⟨z.2,decide (z.1 = 1),decide (z.1 = 2)⟩
def toZ (u : Point) : Z := (if u.l then 1 else if u.r then 2 else 0,u.s)
def get (x : Row) (i : Lane) : Point :=
  if i = 0 then x.a else if i = 1 then x.b else if i = 2 then x.c else if i = 3 then x.d else x.e
def pack (f : Lane → Z) : Row := ⟨point (f 0),point (f 1),point (f 2),point (f 3),point (f 4)⟩
theorem getPack (f : Lane → Z) (i : Lane) : get (pack f) i = point (f i) := by
  fin_cases i <;> rfl
theorem packOK (f : Lane → Z) : OK (pack f) := by
  have h : ∀ z, (point z).l = false ∨ (point z).r = false := by decide
  exact ⟨h _,h _,h _,h _,h _⟩
theorem packed (x : Row) (h : OK x) : pack (fun i => toZ (get x i)) = x := by
  have t (u : Point) (hu : u.l = false ∨ u.r = false) : point (toZ u) = u := by
    rcases u with ⟨s,l,r⟩
    cases l <;> cases r <;> first | rfl | simp at hu
  rcases x with ⟨a,b,c,d,e⟩
  change Row.mk (point (toZ a)) (point (toZ b)) (point (toZ c))
    (point (toZ d)) (point (toZ e)) = _
  rw [t _ h.1,t _ h.2.1,t _ h.2.2.1,t _ h.2.2.2.1,t _ h.2.2.2.2]

def E (x : Z) (p : P) (y : Z) (q : P) := zv y q = zr (zv x p)
theorem edgeFacts (x y : Z) :
    (E x 0 y 0 ↔ ((Vt (point x) ↔ Vt (point y)) ∧
      (Vt (point x) ∨ ¬((point x).s = true ↔ (point y).s = true)))) ∧
    (E x 1 y 2 ↔ ((point x).l = (point y).r ∧
      ((point x).l = true ∨ ¬((point x).s = true ↔ (point y).s = true)))) ∧
    (E x 1 y 1 ↔ ((point x).l = (point y).l ∧
      ((point x).l = true ∨ ¬((point x).s = true ↔ (point y).s = true)))) ∧
    (E x 2 y 2 ↔ ((point x).r = (point y).r ∧
      ((point x).r = true ∨ ¬((point x).s = true ↔ (point y).s = true)))) := by
  revert x y
  unfold E Vt
  decide

theorem symmetry : ∀ x y : Z, ∀ p q : P, zv y q = zr (zv x p) → zv x p = zr (zv y q) := by decide

theorem vertical (f g : Lane → Z) : Vert (pack f) (pack g) ↔ ∀ i, E (f i) 0 (g i) 0 := by
  constructor
  · intro h i
    fin_cases i <;> apply (edgeFacts _ _).1.mpr
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  · intro h
    have a i := (edgeFacts _ _).1.mp (h i)
    exact ⟨a 0,a 1,a 2,a 3,a 4⟩

theorem pent (f : Lane → Z) : Cap (pack f) ↔ ∀ i, E (f i) 1 (f (next i)) 2 := by
  constructor
  · intro h i
    fin_cases i <;> apply (edgeFacts _ _).2.1.mpr
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2
  · intro h
    have a i := (edgeFacts _ _).2.1.mp (h i)
    exact ⟨packOK f,a 0,a 1,a 2,a 3,a 4⟩

theorem belt (f g : Lane → Z) : Band (pack f) (pack g) ↔
    ∀ i, E (f i) 1 (g i) 1 ∧ E (f i) 2 (g (next i)) 2 := by
  constructor
  · intro h i
    obtain ⟨_,_,a,b,c,d,e,k,l,m,p,q⟩ := h
    refine ⟨(edgeFacts _ _).2.2.1.mpr ?_,(edgeFacts _ _).2.2.2.mpr ?_⟩
    · fin_cases i <;> [exact a;exact c;exact e;exact l;exact p]
    · fin_cases i <;> [exact b;exact d;exact k;exact m;exact q]
  · intro h
    have a i := (edgeFacts _ _).2.2.1.mp (h i).1
    have b i := (edgeFacts _ _).2.2.2.mp (h i).2
    exact ⟨packOK f,packOK g,a 0,b 0,a 1,b 1,a 2,b 2,a 3,b 3,a 4,b 4⟩
end Tube
