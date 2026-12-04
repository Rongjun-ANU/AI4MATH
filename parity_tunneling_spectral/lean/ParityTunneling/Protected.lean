import ParityTunneling.Seeds
import ParityTunneling.Iteration
import Tait.NanotubeConnectivity

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The abstract minimax in Theorem 3.3 uses the actual three Kempe classes
of C40#11 and costs obtained by expanding the unprotected vertices. -/

namespace ParityTunneling.Protected
open Tait Tait.Finite ParityTunneling.Seeds
open Tait.Nanotube.Connectivity (Path connects connects_sound)

abbrev Class := Fin 3
private def part (i : Class) := partitions40[i.val]!
private def side (i : Class) : Nat := if i=1 then 0 else 2
private def selected (v : Nat) := !protected40.contains v
private def prof (i j : Class) := profiles selected (part i) (part j)
private def rows := (colorings c40).toList
private def label (c : Coloring) : Class := if (part 0).contains c then 0 else if (part 1).contains c then 1 else 2

def Single (a b : Coloring) : Prop :=
  Coverage.valid c40 a = true ∧ Coverage.valid c40 b = true ∧ (switches c40 a).contains b = true

private theorem members : (∀ i : Class,
    (part i).all (fun c => Coverage.valid c40 c && label c == i && plusCount c % 4 == side i) = true) ∧
    rows.all (fun c => (part (label c)).contains c) = true := by native_decide

private theorem closedClasses : rows.all (fun c => (switches c40 c).all (fun d => label c == label d)) = true :=
  by native_decide

private theorem connectedClasses : ∀ i : Class,
    connects (fun a b => (switches c40 a).contains b) (part i) = true := by native_decide

private theorem member_valid {i c} (h : c ∈ part i) : Coverage.valid c40 c = true := by
  have ok := List.all_eq_true.mp (members.1 i) c h
  simp only [Bool.and_eq_true] at ok
  exact ok.1.1

private theorem member_label {c} (h : Coverage.valid c40 c = true) : c ∈ part (label c) := by
  exact List.contains_iff_mem.mp (List.all_eq_true.mp members.2 c ((normalized_coverage_40 c).2 h))

private theorem invariant {A B : Type} {R : A → A → Prop} (f : A → B)
    (edges : ∀ {x y}, R x y → f x = f y) {x y} (p : Path R x y) : f x = f y := by
  induction p with
  | refl => rfl
  | edge h => exact edges h
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

/-- The three labels are exactly the single-switch components on all proper
normalized colourings. Membership and exchange moves use the seed's ports. -/
theorem seed_classes {x y} (hx : Coverage.valid c40 x = true) (hy : Coverage.valid c40 y = true) :
    Path Single x y ↔ label x = label y := by
  constructor
  · apply invariant
    rintro a b ⟨va,_,e⟩
    exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp closedClasses a
      ((normalized_coverage_40 a).2 va)) b (List.contains_iff_mem.mp e))
  · intro eq
    apply connects_sound _ _ (connectedClasses (label x)) _ id _ x (member_label hx) y (eq ▸ member_label hy)
    intro a ha b hb edge
    exact .edge ⟨member_valid ha,member_valid hb,edge⟩

/-- Edges of the weighted graph on Kempe classes at branching budget k. -/
def Step (m k : Nat) (i j : Class) : Prop :=
  i = j ∨ ∃ p ∈ prof i j, iteratedCost m p ≤ k

def GlobalAt (m k : Nat) := ∀ i j, Path (Step m k) i j
def WithinAt (m k : Nat) := ∀ i j, side i = side j →
  Path (fun a b => Step m k a b ∧ side a = side i ∧ side b = side i) i j

private theorem hub : (4,0) ∈ prof 0 1 ∧ (4,0) ∈ prof 2 1 := by native_decide
private theorem crossLower : ∀ i j : Class, side i ≠ side j →
    (prof i j).all (fun p => decide (4 ≤ p.1+p.2)) = true := by native_decide
private theorem reverseLower :
    (prof 2 0).all (fun p => decide (6 ≤ p.1+p.2 ∧ 4 ≤ p.2)) = true := by native_decide

private theorem cases3 : ∀ i : Class, i=0 ∨ i=1 ∨ i=2 := by decide

private theorem ordinary_le (m : Nat) (p : Nat × Nat) : p.1+p.2 ≤ iteratedCost m p := by
  have h : 1 ≤ 3^m := Nat.pow_pos (by decide)
  have h' := Nat.mul_le_mul_right p.2 h
  simpa [iteratedCost] using Nat.add_le_add_left h' p.1

private theorem cheap_same {m k i j} (hk : k < 4) (e : Step m k i j) : side i = side j := by
  rcases e with rfl | ⟨p,mem,bound⟩
  · rfl
  · by_cases eq : side i = side j
    · exact eq
    apply False.elim
    have h := of_decide_eq_true (List.all_eq_true.mp (crossLower i j eq) p mem)
    have z := ordinary_le m p
    omega

private theorem global_four (m : Nat) : GlobalAt m 4 := by
  have toHub (i : Class) : Path (Step m 4) i 1 := by
    rcases cases3 i with rfl | rfl | rfl
    · exact .edge (.inr ⟨(4,0),hub.1,by simp [iteratedCost]⟩)
    · exact .refl _
    · exact .edge (.inr ⟨(4,0),hub.2,by simp [iteratedCost]⟩)
  exact fun i j => .trans (toHub i) (.symm (toHub j))

private theorem within_upper (m : Nat) : WithinAt m (4*3^m+2) := by
  have link : Step m (4*3^m+2) 0 2 := by
    obtain ⟨p,hp,e⟩ := (protected_minimum m).1
    exact .inr ⟨p,hp,Nat.le_of_eq e⟩
  intro i j same
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl
  all_goals first | exact .refl _ | exact .edge ⟨link,rfl,rfl⟩ | exact .symm (.edge ⟨link,rfl,rfl⟩) | contradiction

private theorem within_lower (m k : Nat) (hk : k < 4*3^m+2) : ¬ WithinAt m k := by
  intro connected
  have noEdge {a b : Class} (e : Step m k a b ∧ side a = side 0 ∧ side b = side 0) : a = b := by
    obtain ⟨step,sa,sb⟩ := e
    rcases step with rfl | ⟨p,mem,bound⟩
    · rfl
    · rcases cases3 a with rfl|rfl|rfl <;> rcases cases3 b with rfl|rfl|rfl
      all_goals try rfl
      all_goals try exact False.elim ((by decide : side (1 : Class) ≠ side 0) sa)
      all_goals try exact False.elim ((by decide : side (1 : Class) ≠ side 0) sb)
      · have lower := (protected_minimum m).2 p mem
        omega
      · obtain ⟨lo,outer⟩ := of_decide_eq_true (List.all_eq_true.mp reverseLower p mem)
        have lower := iterated_lower m p lo outer
        omega
  have forbidden := invariant id noEdge (connected 0 2 rfl)
  exact (by decide : (0:Class) ≠ 2) forbidden

/-- Global and within-parity thresholds on the seed's three Kempe classes
with the iterated physical branching cost. The equalities hold for all m. -/
theorem class_thresholds (m : Nat) :
    LeastAt (GlobalAt m) 4 ∧ LeastAt (WithinAt m) (4*3^m+2) := by
  refine ⟨⟨global_four m,?_⟩,⟨within_upper m,within_lower m⟩⟩
  intro k hk h
  have diff := invariant side (cheap_same hk) (h 0 1)
  exact (by decide : side 0 ≠ side 1) diff

theorem family_order (m : Nat) :
    (ParityTunneling.Iteration.vertices (vertices c40) selected m).length = 5+35*3^m := by
  rw [ParityTunneling.Iteration.vertex_count]
  have counts : ((vertices c40).filter (fun v => !selected v)).length = 5 ∧
      ((vertices c40).filter selected).length = 35 := by decide +kernel
  rw [counts.1,counts.2,Nat.mul_comm]

end ParityTunneling.Protected
