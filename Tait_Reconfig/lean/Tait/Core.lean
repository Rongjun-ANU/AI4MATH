import Std

/-! Cubic graphs are encoded by three cyclically ordered edge ends at each vertex.
A frame is a permutation of the three colors, read in that order. -/
namespace Tait

abbrev Port := Fin 3
abbrev Color := Fin 3
abbrev Frame := Fin 6

structure Triple (α : Type) where
  a : α
  b : α
  c : α
  deriving DecidableEq, Repr, Inhabited

def Triple.get (s : Triple α) (i : Port) : α :=
  match i.val with | 0 => s.a | 1 => s.b | _ => s.c

def colors (f : Frame) : Triple Color :=
  match f.val with
  | 0 => ⟨0, 1, 2⟩ | 1 => ⟨0, 2, 1⟩ | 2 => ⟨1, 0, 2⟩
  | 3 => ⟨1, 2, 0⟩ | 4 => ⟨2, 0, 1⟩ | _ => ⟨2, 1, 0⟩

def frame (s : Triple Color) : Frame :=
  if s.a = 0 then (if s.b = 1 then 0 else 1)
  else if s.a = 1 then (if s.b = 0 then 2 else 3)
  else (if s.b = 0 then 4 else 5)

theorem frame_colors : ∀ f, frame (colors f) = f := by decide
theorem colors_complete : ∀ a b c : Color, a ≠ b → b ≠ c → c ≠ a →
    colors (frame ⟨a,b,c⟩) = ⟨a,b,c⟩ := by decide

def different (x y : Color) : Nat := if x = y then 0 else 1
def degree (p q : Frame) : Nat :=
  let x := colors p; let y := colors q
  different x.a y.a + different x.b y.b + different x.c y.c
def branch (p q : Frame) : Nat := if degree p q = 3 then 1 else 0
def positive (f : Frame) : Bool := f == 0 || f == 3 || f == 4
def permute (σ f : Frame) : Frame :=
  let t := colors f
  frame ⟨(colors σ).get t.a, (colors σ).get t.b, (colors σ).get t.c⟩

theorem support_degrees : ∀ p q, degree p q = 0 ∨ degree p q = 2 ∨ degree p q = 3 := by decide
theorem sign_change : ∀ p q, (positive p != positive q) = decide (degree p q = 2) := by decide
theorem relabel_sign : ∀ p q, positive (permute p q) = (positive p == positive q) := by decide
theorem relabel_degree : ∀ σ p q, degree (permute σ p) (permute σ q) = degree p q := by decide

/-- The nonzero Klein colors are encoded by 0,1,2 in frames and by 1,2,3 in a flow. -/
def delta (p q : Frame) (i : Port) : Nat :=
  ((colors p).get i).val.succ ^^^ ((colors q).get i).val.succ
theorem support_flow : ∀ p q, (delta p q 0 ^^^ delta p q 1 ^^^ delta p q 2) = 0 := by decide
theorem branch_labels : ∀ p q, degree p q = 3 →
    (delta p q 0 ≠ delta p q 1 ∧ delta p q 1 ≠ delta p q 2 ∧ delta p q 2 ≠ delta p q 0) := by decide
theorem strand_label : ∀ p q i j, degree p q = 2 → delta p q i ≠ 0 → delta p q j ≠ 0 →
    delta p q i = delta p q j := by decide

/-- An edge of the graded reconfiguration graph changes at most k branching vertices. -/
inductive Walk {X : Type} (d : X → X → Nat) (k : Nat) : X → X → Prop where
  | refl (x) : Walk d k x x
  | step : Walk d k x y → d y z ≤ k → Walk d k x z

theorem Walk.map {X Y : Type} {a : X → X → Nat} {b : Y → Y → Nat}
    {i j} (f : X → Y) (h : ∀ x y, a x y ≤ i → b (f x) (f y) ≤ j)
    {x y} (p : Walk a i x y) : Walk b j (f x) (f y) := by
  induction p with
  | refl => exact .refl _
  | step _ edge ih => exact .step ih (h _ _ edge)

def ConnectedAt {X : Type} (d : X → X → Nat) (k : Nat) := ∀ x y, Walk d k x y
def CrossAt {X : Type} (d : X → X → Nat) (k : Nat) :=
  ConnectedAt d 0 ∨ ∃ x y, ¬ Walk d 0 x y ∧ d x y ≤ k
def LeastAt (P : Nat → Prop) (n : Nat) := P n ∧ ∀ i, i < n → ¬ P i

theorem walk_invariant {X S : Type} {d : X → X → Nat} (p : X → S) {k}
    (h : ∀ x y, d x y ≤ k → p x = p y) {x y} (w : Walk d k x y) : p x = p y := by
  induction w with
  | refl => rfl
  | step _ e ih => exact ih.trans (h _ _ e)

/-- Corollary 3.2 from the invariance statement of Theorem 3.1 and even branching. -/
theorem dual_parity_obstruction {X : Type} (d : X → X → Nat) (π : X → Nat)
    (even : ∀ x y, d x y % 2 = 0) (inv : ∀ x y, d x y ≤ 2 → π x = π y)
    (both : ∃ x y, π x ≠ π y) {k : Nat} (hc : ConnectedAt d k) : 4 ≤ k := by
  obtain ⟨x,y,ne⟩ := both
  by_cases h : 4 ≤ k
  · exact h
  exfalso
  apply ne
  apply walk_invariant π _ (hc x y)
  intro a b hab
  exact inv a b (by have := even a b; omega)

end Tait
