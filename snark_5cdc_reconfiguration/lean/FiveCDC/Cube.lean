-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Incidence
namespace FiveCDC.Q
open Graph
set_option maxHeartbeats 3000000

abbrev V := Fin 8
abbrev E := Fin 12
def ends (e : E) : V × V :=
  match e.val with
  | 0 => (0,1)
  | 1 => (1,2)
  | 2 => (2,3)
  | 3 => (3,0)
  | 4 => (4,5)
  | 5 => (5,6)
  | 6 => (6,7)
  | 7 => (7,4)
  | 8 => (0,4)
  | 9 => (1,5)
  | 10 => (2,6)
  | _ => (3,7)
def star (u : V) : Port → E :=
  match u.val with
  | 0 => fun a => if a = 0 then 0 else if a = 1 then 3 else 8
  | 1 => fun a => if a = 0 then 0 else if a = 1 then 1 else 9
  | 2 => fun a => if a = 0 then 1 else if a = 1 then 2 else 10
  | 3 => fun a => if a = 0 then 2 else if a = 1 then 3 else 11
  | 4 => fun a => if a = 0 then 4 else if a = 1 then 7 else 8
  | 5 => fun a => if a = 0 then 4 else if a = 1 then 5 else 9
  | 6 => fun a => if a = 0 then 5 else if a = 1 then 6 else 10
  | _ => fun a => if a = 0 then 6 else if a = 1 then 7 else 11
theorem inc : Inc star ends := by
  constructor
  · exact (show ∀ v i j, star v i = star v j → i = j by decide +kernel)
  · exact (show ∀ e v, (∃ a, star v a = e) ↔ v = (ends e).1 ∨ v = (ends e).2 by decide +kernel)
  · decide +kernel
  · decide +kernel


-- Edges 0..3 and 4..7 are opposite squares. Edges 8..11 are the spokes.
def mask (i : Col) : Nat :=
  match i.val with
  | 0 => 0x00f
  | 1 => 0x0f0
  | 2 => 0xf55
  | 3 => 0xfaa
  | _ => 0
def A : Lab E := fun i e => (mask i).testBit e.val
def B := flip A 0 1 (A 0)

theorem good : Valid (code star) A := by
  have k : ∀ i v, (A i (star v 0) ^^ A i (star v 1) ^^ A i (star v 2)) = false := by decide +kernel
  exact ⟨k,fun e => two_eq.mpr ((show ∀ e, weight5 (fun i => A i e) = 2 by decide +kernel) e)⟩

theorem square : Move (code star) A 0 1 (A 0) := by
  exact ⟨inc.circuit (good.1 0) (l := [0,1,2,3]) (by decide +kernel),
    (show ∀ e, A 0 e = true → diff A 0 1 e = true by decide +kernel)⟩

theorem regression :
    Cubic star ∧ A 4 = zeroB ∧ B 0 = A 4 ∧
    Adj (state (G := code star) ⟨A,good⟩) (state (G := code star) ⟨B,square.valid good⟩) := by
  refine ⟨inc.cubic,funext (by decide +kernel),funext (by decide +kernel),
    (adj_state _ _).mpr ⟨?_,.inr ⟨0,1,A 0,square,Same.refl _⟩⟩⟩
  intro h
  have f := square.trivial_iff.mp h
  exact (by decide : A 0 4 ≠ diff A 0 1 4) (congrFun f 4)
end FiveCDC.Q
