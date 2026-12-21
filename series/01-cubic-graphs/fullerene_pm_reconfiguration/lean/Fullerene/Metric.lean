-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Init

namespace Fullerene

/-- All masks use at most 12 bits. The leftover term makes the count
    positive on every nonzero natural, including malformed inputs. -/
def ones : Nat → Nat → Nat
  | 0, x => if x = 0 then 0 else 1
  | n+1, x => x % 2 + ones n (x/2)

abbrev pc := ones 12

theorem ones_zero (n x : Nat) : ones n x = 0 ↔ x = 0 := by
  induction n generalizing x with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, Nat.add_eq_zero_iff, ih]
    omega

theorem ones_le (n x y : Nat) : ones n x ≤ ones n (x ^^^ y) + ones n y := by
  induction n generalizing x y with
  | zero =>
    simp only [ones]
    by_cases h : y = 0
    · simp [h]
    · split <;> split <;> omega
  | succ n ih =>
    simp only [ones, Nat.xor_div_two]
    have h := ih (x/2) (y/2)
    have t : ((x ^^^ y) % 2 = 1) ↔ ¬ (x % 2 = 1 ↔ y % 2 = 1) :=
      Nat.xor_mod_two_eq_one
    omega

/-- d is the absent-vertical mask, h the selected horizontal edges.
    The bottom token carries d = 0. Ring h has disjoint banks for the
    straight and left edges. Complementing both vertical masks preserves XOR. -/
structure Tile where
  d : Nat
  h : Nat
deriving Repr, DecidableEq, BEq

abbrev Word := List Tile

def cost (x y : Tile) := pc (x.d ^^^ y.d) + pc (x.h ^^^ y.h)

def dist : Word → Word → Nat
  | [], [] => 0
  | [], _::_ => 1
  | _::_, [] => 1
  | a::u, b::v => cost a b + dist u v

theorem cost_symm (x y) : cost x y = cost y x := by
  simp only [cost, Nat.xor_comm]

theorem cost_zero {x y} : cost x y = 0 ↔ x = y := by
  have aux (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
    constructor
    · intro h
      have t := congrArg (· ^^^ b) h
      simpa [Nat.xor_assoc] using t
    · rintro rfl
      simp
  cases x; cases y
  simp [cost, pc, ones_zero, aux]

@[simp] theorem cost_self (a : Tile) : cost a a = 0 := cost_zero.mpr rfl

theorem dist_symm (u v) : dist u v = dist v u := by
  induction u generalizing v <;> cases v <;> simp_all [dist, cost_symm]

@[simp] theorem dist_zero {u v} : dist u v = 0 ↔ u = v := by
  induction u generalizing v <;> cases v <;> simp_all [dist, cost_zero]

@[simp] theorem dist_self (u : Word) : dist u u = 0 := dist_zero.mpr rfl

/-- In a union of two perfect matchings a closed part of the difference
    is exactly the support of a partial flip giving another perfect matching.
    Require a nonempty difference with no proper nonempty closed part.
    Use the full space P even when making a move inside a sector. -/
def Single (P : Word → Prop) (u v : Word) : Prop :=
  u ≠ v ∧ ∀ w, P w → dist u w + dist w v = dist u v → w = u ∨ w = v

inductive Walk (P S : Word → Prop) (L : Nat) : Word → Word → Prop where
  | stay {u} : S u → Walk P S L u u
  | flip {u v} : S u → S v → Single P u v → dist u v ≤ L → Walk P S L u v
  | join {u v w} : Walk P S L u v → Walk P S L v w → Walk P S L u w

def Connected (P S : Word → Prop) (L : Nat) :=
  ∀ ⦃u v⦄, S u → S v → Walk P S L u v

/-- Even thresholds use minimum 4, except singleton sectors with convention 0. -/
def Exact (P S : Word → Prop) (L : Nat) :=
  (∃ x, S x) ∧ Connected P S L ∧ (L = 0 ∨ (4 ≤ L ∧ L % 2 = 0)) ∧
    ∀ m, Connected P S m → L ≤ m

/-- Auxiliary chains use total Hamming cost, with the same bound on each step. -/
inductive Chain (S : Word → Prop) (L : Nat) : Word → Word → Prop where
  | hop {u v} : S u → S v → dist u v ≤ L → Chain S L u v
  | trans {u v w} : Chain S L u v → Chain S L v w → Chain S L u w

variable {P S T : Word → Prop} {L K : Nat} {u v : Word}

theorem Chain.refl (hu : S u) : Chain S L u u :=
  .hop hu hu (by simp)

theorem Chain.symm (h : Chain S L u v) : Chain S L v u := by
  induction h with
  | hop x y d => exact .hop y x (by rwa [dist_symm])
  | trans _ _ a b => exact .trans b a

theorem Chain.map (f : Word → Word) (hs : ∀ x, S x → T (f x))
    (hd : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (h : Chain S L u v) : Chain T L (f u) (f v) := by
  induction h with
  | hop x y d => exact .hop (hs _ x) (hs _ y) (Nat.le_trans (hd _ _) d)
  | trans _ _ a b => exact .trans a b

theorem Chain.mono (hs : ∀ x, S x → T x) (hl : L ≤ K)
    (h : Chain S L u v) : Chain T K u v := by
  induction h with
  | hop x y d => exact .hop (hs _ x) (hs _ y) (Nat.le_trans d hl)
  | trans _ _ a b => exact .trans a b

theorem decompose {u v : Word}
    (closed : ∀ a b c, S a → S b → P c → dist a c + dist c b ≤ L → S c)
    (hu : S u) (hv : S v) (d : dist u v ≤ L) : Walk P S L u v := by
  by_cases eq : u = v
  · subst v; exact .stay hu
  by_cases simple : Single P u v
  · exact .flip hu hv simple d
  have mid : ∃ w, P w ∧ dist u w + dist w v = dist u v ∧ w ≠ u ∧ w ≠ v := by
    apply Classical.byContradiction
    intro h
    apply simple
    refine ⟨eq, fun w hw he => ?_⟩
    by_cases a : w = u
    · exact .inl a
    · exact .inr (Classical.byContradiction fun b => h ⟨w,hw,he,a,b⟩)
  obtain ⟨w,hw,he,ha,hb⟩ := mid
  have sw := closed u v w hu hv hw (by omega)
  have h₁ : dist u w ≠ 0 := fun h => ha (dist_zero.mp h).symm
  have h₂ : dist w v ≠ 0 := fun h => hb (dist_zero.mp h)
  exact .join (decompose closed hu sw (by omega)) (decompose closed sw hv (by omega))
termination_by dist u v
decreasing_by all_goals omega

theorem Chain.walk
    (closed : ∀ a b c, S a → S b → P c → dist a c + dist c b ≤ L → S c)
    (h : Chain S L u v) : Walk P S L u v := by
  induction h with
  | hop x y d => exact decompose closed x y d
  | trans _ _ a b => exact .join a b

theorem Walk.invariant {α : Type} (f : Word → α)
    (step : ∀ a b, S a → S b → dist a b ≤ L → f a = f b)
    (h : Walk P S L u v) : f u = f v := by
  induction h with
  | stay _ => rfl
  | flip x y _ d => exact step _ _ x y d
  | join _ _ a b => exact a.trans b

end Fullerene
