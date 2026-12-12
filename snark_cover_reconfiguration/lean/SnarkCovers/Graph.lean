-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import SnarkCovers.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.VecNotation

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}

abbrev C := Fin 3
abbrev Row (n : Nat) := Fin n → C
abbrev Walk (k n : Nat) := Fin (k+1) → Row n
abbrev Word (k : Nat) := Fin k → Bool
abbrev Line (k : Nat) := Fin (k+1) → C
def third (a b : C) : C := -a-b
def turn (x : C) (b : Bool) : C := if b then x+1 else x+2
def plus (x y : C) := decide (y = x+1)
def mirror (x : Row n) : Row n := fun j => -x j

-- Edge incidence coordinates. The two boundary copies of each cut link
-- are identified with opposite indices. A spoke joins a leaf to its centre.
abbrev Mask := C → Bool
structure Selection (k : Nat) where
  link : Fin (k+1) → Mask
  spoke : Fin k → Mask

def weight (m : Mask) := (m 0).toNat + (m 1).toNat + (m 2).toNat
def tile (a b c : Mask) := weight c = 1 ∧
    ∀ u : C, (a u).toNat + (b u).toNat + (c u).toNat = 1

def Perfect (m : Selection k) :=
  (∀ u, m.link (Fin.last k) u = m.link 0 (-u)) ∧
    ∀ i : Fin k, tile (m.link i.castSucc) (m.link i.succ) (m.spoke i)

def pulse (a : C) : Mask := fun b => decide (b = a)
def readPort (a : Mask) : C := if a 0 then 0 else if a 1 then 1 else 2
def edges (l : Line k) : Selection k :=
  ⟨fun i => pulse (l i), fun i => pulse (third (l i.castSucc) (l i.succ))⟩
def ports (m : Selection k) : Line k := fun i => readPort (m.link i)
def legal (l : Line k) :=
  l (Fin.last k) = -l 0 ∧ ∀ i : Fin k, l i.castSucc ≠ l i.succ

theorem pulse_read (x : C) : readPort (pulse x) = x := by
  revert x; decide +kernel
theorem ports_edges (l : Line k) : ports (edges l) = l := by
  funext i; exact pulse_read _
theorem one_pulse (a : Mask) (h : weight a = 1) : pulse (readPort a) = a := by
  funext u
  have q : ∀ x y z : Bool, ∀ i : C,
      weight ![x,y,z] = 1 → pulse (readPort ![x,y,z]) i = (![x,y,z] : Mask) i := by
    decide +kernel
  have e : (![a 0,a 1,a 2] : Mask) = a := by funext i; fin_cases i <;> rfl
  rw [← e] at *
  exact q _ _ _ _ h

theorem sum_two {a b c : Mask} (h : tile a b c) : weight a + weight b = 2 := by
  have p := h.2 0
  have q := h.2 1
  have r := h.2 2
  have t := h.1
  unfold weight at *
  omega

theorem all_links (m : Selection k) (hk : k % 2 = 1) (h : Perfect m)
    (i : Fin (k+1)) : weight (m.link i) = 1 := by
  have alt (j : Fin (k+1)) :
      if j.val % 2 = 0 then weight (m.link j) = weight (m.link 0)
      else weight (m.link j) + weight (m.link 0) = 2 := by
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have g := sum_two (h.2 j)
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      split at ih <;> split <;> omega
  have seam : weight (m.link (Fin.last k)) = weight (m.link 0) := by
    simp only [weight,h.1,show -(0:C) = 0 from rfl,show -(1:C) = 2 from rfl,
      show -(2:C) = 1 from rfl]
    omega
  have p := alt (Fin.last k)
  simp [hk, seam] at p
  have q := alt i
  split at q <;> omega

theorem local_ports {a b : C} {s : Mask} (h : tile (pulse a) (pulse b) s) :
    a ≠ b ∧ s = pulse (third a b) := by
  have e := one_pulse s h.1
  have lemma' : ∀ x y z : C, tile (pulse x) (pulse y) (pulse z) →
      x ≠ y ∧ z = third x y := by
    unfold tile
    decide +kernel
  have f := lemma' a b (readPort s) (by rw [e]; exact h)
  exact ⟨f.1, e.symm.trans (congrArg pulse f.2)⟩

theorem decode (m : Selection k) (hk : k % 2 = 1) (h : Perfect m) :
    legal (ports m) ∧ edges (ports m) = m := by
  have e (i : Fin (k+1)) : pulse (ports m i) = m.link i :=
    one_pulse _ (all_links m hk h i)
  have localEq (i : Fin k) := local_ports (a := ports m i.castSucc)
    (b := ports m i.succ) (s := m.spoke i) (by rw [e,e]; exact h.2 i)
  have seam : ports m (Fin.last k) = -ports m 0 := by
    have hh := h.1 (-ports m 0)
    rw [← e, ← e] at hh
    simpa [pulse,eq_comm] using hh
  refine ⟨⟨seam,fun i => (localEq i).1⟩, ?_⟩
  have p : (edges (ports m)).link = m.link := funext e
  have q : (edges (ports m)).spoke = m.spoke := funext fun i => (localEq i).2.symm
  exact congrArg₂ Selection.mk p q

theorem encode (l : Line k) (h : legal l) : Perfect (edges l) := by
  refine ⟨?_, fun i => ?_⟩
  · intro u
    simp [edges, pulse, h.1]
    exact (show ∀ a b : C, a = -b ↔ -a = b by decide +kernel) _ _
  · have t : ∀ x y : C, x ≠ y → tile (pulse x) (pulse y) (pulse (third x y)) := by
      unfold tile
      decide +kernel
    exact t _ _ (h.2 i)

def graph_matching (k : Nat) (hk : k % 2 = 1) :
    {m : Selection k // Perfect m} ≃ {l : Line k // legal l} where
  toFun m := ⟨ports m.val,(decode m.val hk m.property).1⟩
  invFun l := ⟨edges l.val,encode l.val l.property⟩
  left_inv m := Subtype.ext (decode m.val hk m.property).2
  right_inv _ := Subtype.ext (ports_edges _)
