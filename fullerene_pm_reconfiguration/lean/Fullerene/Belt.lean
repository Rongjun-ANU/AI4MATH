-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Init
namespace Fullerene.Belt

/-- Edge endpoints are local indices in the two indicated vertex classes.
    Colour false or true selects one of two arbitrary matchings. -/
structure Edge where
  fst : Nat
  snd : Nat
  used : Bool → Bool

abbrev Block := List Edge
abbrev Rows := List (Block × Block)

def selected (s : Bool) (x : Block) := x.filter (fun e => e.used s)
def count (s : Bool) (x : Block) := (selected s x).length
def changed (x : Block) := (x.filter (fun e => e.used false != e.used true)).length
def ends (s : Bool) (x : Block) :=
  (selected s x).map Edge.fst ++ (selected s x).map Edge.snd

def Top (U : Nat) (s : Bool) (cap cut : Block) :=
  (ends s cap ++ (selected s cut).map Edge.fst).Perm (List.range U)
def Bottom (Z : Nat) (s : Bool) (cap cut : Block) :=
  (ends s cap ++ (selected s cut).map Edge.snd).Perm (List.range Z)

inductive Covered (p : Nat) (s : Bool) : Block → Rows → Block → Prop where
  | done (x) : Covered p s x [] x
  | ring {a h b rows z} :
    ((selected s a).map Edge.snd ++ (selected s h).map Edge.fst).Perm (List.range p) →
    ((selected s h).map Edge.snd ++ (selected s b).map Edge.fst).Perm (List.range p) →
    Covered p s b rows z → Covered p s a ((h,b)::rows) z

def PerfectPair (p U Z : Nat) (t a : Block) (rows : Rows) (b z : Block) :=
  ∀ s, Top U s t a ∧ Covered p s a rows z ∧ Bottom Z s b z

def remainder : Rows → Nat
  | [] => 0
  | (h,b)::xs => changed h + changed b + remainder xs

variable {p U Z : Nat} {s : Bool} {a b z t h : Block} {rows : Rows}

theorem tally (x : Block) :
    count false x ≤ changed x + count true x ∧ count true x ≤ changed x + count false x := by
  induction x with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons e xs ih =>
    simp only [changed,count,selected,List.filter_cons] at *
    cases e.used false <;> cases e.used true <;> simp <;> omega

theorem balance (f : Covered p s a rows z) :
    count s a = count s z ∧ ∀ r ∈ rows, count s r.2 = count s a ∧
      count s r.1 + count s a = p := by
  induction f with
  | done => simp
  | @ring c g d l w black white _ ih =>
    have x := black.length_eq
    have y := white.length_eq
    simp only [List.length_append,List.length_map,List.length_range] at x y
    unfold count at *
    refine ⟨by omega,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · dsimp; omega
    · have e := ih.2 _ hr; omega

theorem cap_parity (f : Top U s t a) (g : Covered p s a rows z) (j : Bottom Z s b z) :
    2*count s t + count s a = U ∧ 2*count s b + count s a = Z ∧
    count s a % 2 = U % 2 ∧ count s a % 2 = Z % 2 := by
  have x := f.length_eq
  have y := j.length_eq
  have h := (balance g).1
  simp only [ends,List.length_append,List.length_map,List.length_range] at x y
  unfold count at *
  omega

theorem row_cost {f g : Nat} (sep : f+2 ≤ g ∨ g+2 ≤ f)
    (hx : ∀ r ∈ rows, count false r.2 = f ∧ count false r.1 + f = p)
    (hy : ∀ r ∈ rows, count true r.2 = g ∧ count true r.1 + g = p) :
    4*rows.length ≤ remainder rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r l ih =>
    have x := hx r (by simp)
    have y := hy r (by simp)
    have a := tally r.1
    have b := tally r.2
    specialize ih (fun s hs => hx s (List.mem_cons_of_mem _ hs))
      (fun s hs => hy s (List.mem_cons_of_mem _ hs))
    rw [List.length_cons,remainder]; omega

/-- A stronger barrier for arbitrary caps. This bounds every pair in
    distinct sectors, without a restriction on the number of components. -/
theorem barrier (f : PerfectPair p U Z t a rows b z)
    (ne : count false a ≠ count true a) :
    1 ≤ changed t ∧ 1 ≤ changed b ∧
    4*(rows.length+1) ≤ changed t + changed a + remainder rows + changed b := by
  obtain ⟨x,g,u⟩ := f false
  obtain ⟨y,j,v⟩ := f true
  have q := cap_parity x g u
  have r := cap_parity y j v
  have e := tally t
  have d := tally a
  have l := tally b
  have diff : count false a + 2 ≤ count true a ∨ count true a + 2 ≤ count false a := by omega
  have cost := row_cost diff (balance g).2 (balance j).2
  omega

/-- For an arbitrary layered graph each edge changes axial height by at most
    one. A column gives a route taking one unit step at each level. -/
inductive Route {α : Type} (E : α → α → Prop) : α → α → Nat → Prop where
  | stop (x) : Route E x x 0
  | step {x y z n} : E x y → Route E y z n → Route E x z (n+1)

theorem height_bound {α : Type} {E : α → α → Prop} (f : α → Nat)
    (edge : ∀ x y, E x y → f y ≤ f x + 1) {x y n} (r : Route E x y n) :
    f y ≤ f x + n := by
  induction r with
  | stop => exact Nat.le_refl _
  | step g _ ih => have h := edge _ _ g; omega

theorem column_route {α : Type} {E : α → α → Prop} (v : Nat → α) (d : Nat)
    (f : ∀ i, i < d → E (v i) (v (i+1))) : Route E (v 0) (v d) d := by
  induction d generalizing v with
  | zero => exact .stop _
  | succ d ih =>
    exact .step (f 0 (by omega)) (ih (fun i => v (i+1)) (fun i h => f _ (by omega)))

end Fullerene.Belt
