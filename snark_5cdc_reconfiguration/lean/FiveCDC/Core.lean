-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-! A sparse model. Edge sets are characteristic functions. Evenness is a binary
linear constraint. On a cubic graph the minimal nonzero even subsets of an
even set are exactly its circuit components. -/
namespace FiveCDC

abbrev Col := Fin 5
abbrev Bits (E : Type) := E → Bool
abbrev Lab (E : Type) := Col → Bits E
variable {E : Type}

def zeroB : Bits E := fun _ => false
def addB (x y : Bits E) : Bits E := fun e => x e ^^ y e
def Sub (x y : Bits E) := ∀ e, x e = true → y e = true

structure Code (E : Type) where
  even : Bits E → Prop
  nil : even zeroB
  plus : ∀ {x y}, even x → even y → even (addB x y)

def Two (r : Bits Col) := ∑ i, (r i).toNat = 2
def Valid (G : Code E) (A : Lab E) :=
  (∀ i, G.even (A i)) ∧ ∀ e, Two (fun i => A i e)
def NoFour (G : Code E) := ∀ A, Valid G A → ∀ i, A i ≠ zeroB
def Same (A B : Lab E) := ∃ σ : Equiv.Perm Col, ∀ i, B i = A (σ i)
def Circuit (G : Code E) (x : Bits E) :=
  G.even x ∧ x ≠ zeroB ∧ ∀ y, G.even y → Sub y x → y ≠ zeroB → y = x
def diff (A : Lab E) (i j : Col) := addB (A i) (A j)
def Move (G : Code E) (A : Lab E) (i j : Col) (x : Bits E) :=
  Circuit G x ∧ Sub x (diff A i j)
def flip (A : Lab E) (i j : Col) (x : Bits E) : Lab E :=
  fun k e => if x e then A (Equiv.swap i j k) e else A k e

theorem Same.refl (A : Lab E) : Same A A := ⟨Equiv.refl _, fun _ => rfl⟩
theorem Same.symm {A B : Lab E} (h : Same A B) : Same B A := by
  obtain ⟨σ,h⟩ := h
  exact ⟨σ.symm, fun i => by rw [h, σ.apply_symm_apply]⟩
theorem Same.trans {A B D : Lab E} (h : Same A B) (k : Same B D) : Same A D := by
  obtain ⟨σ,h⟩ := h
  obtain ⟨τ,k⟩ := k
  exact ⟨τ.trans σ, fun i => by rw [k,h]; rfl⟩

theorem Two.perm {r : Bits Col} (h : Two r) (σ : Equiv.Perm Col) :
    Two (fun i => r (σ i)) := (Equiv.sum_comp σ (fun i => (r i).toNat)).trans h

variable {G : Code E} {A B : Lab E} {i j : Col} {x : Bits E}

theorem Same.valid (h : Same A B) (v : Valid G A) : Valid G B := by
  obtain ⟨σ,h⟩ := h
  constructor
  · intro i; rw [h]; exact v.1 _
  · intro e; simp only [h]; exact (v.2 e).perm σ

theorem witness {x : Bits E} (h : x ≠ zeroB) : ∃ e, x e = true := by
  by_contra hn
  exact h (funext fun e => Bool.eq_false_iff.mpr fun he => hn ⟨e,he⟩)

theorem Move.ne (m : Move G A i j x) : i ≠ j := by
  obtain ⟨e,h⟩ := witness m.1.2.1
  intro eq
  have := m.2 e h
  simp [diff, addB, eq] at this

theorem flip_first (h : Sub x (diff A i j)) : flip A i j x i = addB (A i) x := by
  funext e
  have p := h e
  simp only [flip, Equiv.swap_apply_left, diff, addB] at *
  cases hx : x e <;> cases hi : A i e <;> cases hj : A j e <;> simp_all

theorem flip_second (h : Sub x (diff A i j)) : flip A i j x j = addB (A j) x := by
  funext e
  have p := h e
  simp only [flip, Equiv.swap_apply_right, diff, addB] at *
  cases hx : x e <;> cases hi : A i e <;> cases hj : A j e <;> simp_all

theorem flip_other {k : Col} (hi : k ≠ i) (hj : k ≠ j) :
    flip A i j x k = A k := by
  funext e; simp [flip, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem Move.valid (m : Move G A i j x) (v : Valid G A) : Valid G (flip A i j x) := by
  constructor
  · intro k
    by_cases h : k = i
    · rw [h, flip_first m.2]; exact G.plus (v.1 _) m.1.1
    by_cases t : k = j
    · rw [t, flip_second m.2]; exact G.plus (v.1 _) m.1.1
    rw [flip_other h t]; exact v.1 _
  · intro e
    cases h : x e
    · simpa only [flip, h, Bool.false_eq_true, ↓reduceIte] using v.2 e
    · simpa only [flip, h, ↓reduceIte] using (v.2 e).perm (Equiv.swap i j)

theorem Move.transport (m : Move G A i j x) (σ : Equiv.Perm Col) :
    Move G (A ∘ σ) (σ.symm i) (σ.symm j) x ∧
    flip (A ∘ σ) (σ.symm i) (σ.symm j) x = flip A i j x ∘ σ := by
  constructor
  · simpa [Move, diff] using m
  · funext k e
    by_cases h : k = σ.symm i
    · simp [h,flip]
    by_cases g : k = σ.symm j
    · simp [g,flip]
    have hi : σ k ≠ i := fun he => h (σ.eq_symm_apply.mpr he)
    have hj : σ k ≠ j := fun he => g (σ.eq_symm_apply.mpr he)
    simp [flip, Equiv.swap_apply_of_ne_of_ne h g, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem Move.undo (m : Move G A i j x) :
    Move G (flip A i j x) i j x ∧ flip (flip A i j x) i j x = A := by
  constructor
  · refine ⟨m.1, fun e he => ?_⟩
    simpa [diff,addB,flip,he,Bool.xor_comm] using m.2 e he
  · funext k e
    cases h : x e <;> simp [flip,h]

end FiveCDC
