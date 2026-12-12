-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false
namespace Cyclic
open Finset
open scoped Classical
noncomputable section
abbrev P := Fin 3

structure Net (V : Type) where
  link : V × P → V × P
  inv : Function.Involutive link
  free : ∀ a, link a ≠ a

structure Rule (X : Type) where
  val : X → P → Int
  rev : Int → Int

variable {V X : Type} (G : Net V) (R : Rule X)
def Valid (f : V → X) : Prop :=
  ∀ v i, let d := G.link (v,i)
         R.val (f d.1) d.2 = R.rev (R.val (f v) i)

def Diff (f g : V → X) (v : V) (i : P) : Prop := R.val (f v) i ≠ R.val (g v) i

def Single (f g : V → X) : Prop :=
  ∀ S : V → Prop, (∀ v i, Diff R f g v i → (S v ↔ S (G.link (v,i)).1)) →
    ∀ v i w j, Diff R f g v i → Diff R f g w j → (S v ↔ S w)

def weight (x y : X) : Nat := if ∀ i, R.val x i ≠ R.val y i then 1 else 0

variable [Fintype V]
def cost (f g : V → X) : Nat := (univ.filter fun v => ∀ i, Diff R f g v i).card

inductive Path (b : Nat) : (V → X) → (V → X) → Prop where
  | stay {f} : Valid G R f → Path b f f
  | step {f g} : Valid G R f → Valid G R g → cost R f g ≤ b → Single G R f g → Path b f g
  | join {f g h} : Path b f g → Path b g h → Path b f h

def Connected (b : Nat) := ∀ f g, Valid G R f → Valid G R g → Path G R b f g

def Exact (b : Nat) := ∀ d, Connected G R d ↔ b ≤ d

theorem cost_mono {Y : Type} {R₁ : Rule X} {R₂ : Rule Y}
    {f g : V → X} {u v : V → Y}
    (h : ∀ w i, Diff R₁ f g w i → Diff R₂ u v w i) :
    cost R₁ f g ≤ cost R₂ u v := by
  apply card_le_card
  simp only [subset_iff, mem_filter, mem_univ, true_and]
  exact fun v hv i => h v i (hv i)

theorem cost_zero {f g : V → X} :
    cost R f g = 0 ↔ ∀ v, ∃ i, R.val (f v) i = R.val (g v) i := by
  classical
  rw [cost, card_eq_zero]
  constructor
  · intro h v
    by_contra he
    have hm : v ∈ univ.filter (fun w => ∀ i, Diff R f g w i) :=
      mem_filter.mpr ⟨mem_univ _,fun i e => he ⟨i,e⟩⟩
    rw [h] at hm
    exact notMem_empty _ hm
  · intro h
    apply eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨i,e⟩ := h v
    exact (mem_filter.mp hv).2 i e

theorem path_of_cost {b : Nat} {f g : V → X}
    (hf : Valid G R f) (hg : Valid G R g) (h : cost R f g ≤ b) :
    Path G R b f g := by
  classical
  let supp := fun (x y : V → X) => univ.filter (fun v => ∃ i, Diff R x y v i)
  suffices ∀ n, ∀ x y : V → X, Valid G R x → Valid G R y → cost R x y ≤ b →
      (supp x y).card ≤ n → Path G R b x y from this _ f g hf hg h (le_refl _)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hx hy hb hn
    by_cases hc : Single G R x y
    · exact .step hx hy hb hc
    unfold Single at hc
    simp only [not_forall] at hc
    push Not at hc
    obtain ⟨S,cut,v,i,w,j,hv,hw,sep⟩ := hc
    let z := fun a => if S a then y a else x a
    have hz : Valid G R z := by
      intro a p
      have l := hx a p
      have r := hy a p
      dsimp [z] at *
      by_cases e : R.val (x a) p = R.val (y a) p
      · split <;> split <;> first | assumption | exact l.trans (congrArg R.rev e) | exact r.trans (congrArg R.rev e.symm)
      · rw [← propext (cut a p e)]
        split <;> assumption
    have left : ∀ a p, Diff R x z a p → Diff R x y a p ∧ S a := by
      intro a p
      by_cases e : S a <;> simp [Diff,z,e]
    have right : ∀ a p, Diff R z y a p → Diff R x y a p ∧ ¬ S a := by
      intro a p
      by_cases e : S a <;> simp [Diff,z,e]
    have smaller (u t : V → X) (sub : ∀ a p, Diff R u t a p → Diff R x y a p)
        (same : ∀ a p c q, Diff R u t a p → Diff R u t c q → (S a ↔ S c))
        (hu : Valid G R u) (ht : Valid G R t) : Path G R b u t := by
      have lt : supp u t ⊂ supp x y := by
        simp only [Finset.ssubset_def, Finset.subset_iff, supp, mem_filter, mem_univ, true_and]
        refine ⟨fun a ⟨p,hp⟩ => ⟨p, sub a p hp⟩, fun hh => ?_⟩
        obtain ⟨p,hp⟩ := hh (x := v) ⟨i,hv⟩
        obtain ⟨q,hq⟩ := hh (x := w) ⟨j,hw⟩
        rcases sep with ⟨l,r⟩ | ⟨l,r⟩
        · exact r ((same v p w q hp hq).mp l)
        · exact l ((same v p w q hp hq).mpr r)
      exact ih _ (lt_of_lt_of_le (card_lt_card lt) hn) u t hu ht ((cost_mono sub).trans hb) (le_refl _)
    exact .join (smaller x z (fun a p e => (left a p e).1)
      (fun a p c q e d => iff_of_true (left a p e).2 (left c q d).2) hx hz)
      (smaller z y (fun a p e => (right a p e).1)
      (fun a p c q e d => iff_of_false (right a p e).2 (right c q d).2) hz hy)

theorem Path.ends {G : Net V} {R : Rule X} {b : Nat} {f g : V → X}
    (h : Path G R b f g) : Valid G R f ∧ Valid G R g := by
  induction h with
  | stay a => exact ⟨a,a⟩
  | step a b _ _ => exact ⟨a,b⟩
  | join _ _ a b => exact ⟨a.1,b.2⟩

theorem Path.preserve {G : Net V} {R : Rule X} {b : Nat} {f g : V → X}
    (h : Path G R b f g) (Q : (V → X) → Prop)
    (step : ∀ u v, Valid G R u → Valid G R v → cost R u v ≤ b → Q u → Q v)
    (q : Q f) : Q g := by
  induction h with
  | stay _ => assumption
  | step a c d _ => exact step _ _ a c d q
  | join _ _ a c => exact c (a q)
end
end Cyclic
