-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Results

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace SnarkCovers.Flower
open Finset
noncomputable section
open scoped Classical
variable {k n : Nat}

open Transfer

-- The two off-centre labels determine a row once the doubled residue is fixed.
def labels (x : Row 4) := (pick x (dup x + 1),pick x (dup x + 2))
def labelledStep (x y : Row 4) : Bool :=
  let (p,n) := labels x
  let (u,v) := labels y
  if dir x y == sign4 x y then u == p && v == n else
    if dir x y then v == p && u != p && u != n else u == n && v != p && v != n

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 9000 in
theorem label_rule_table : ∀ a b c d : C, good ![a,b,c,d] →
    ((kids ![a,b,c,d]).all (labelledStep ![a,b,c,d])) = true := by
  decide +kernel

theorem label_rule {x y : Row 4} (h : step x y) : labelledStep x y = true := by
  have t : (kids x).all (labelledStep x) = true := by
    rw [← vector4 x]
    exact label_rule_table _ _ _ _ (by rw [vector4]; exact h.1)
  exact List.all_eq_true.mp t _ ((step_kids x y).mpr h)

set_option maxHeartbeats 5000000 in
theorem split_codes : ∀ a b c d e f : C, Six.balanced [a,b,c,d,e,f] = true →
    a ≠ b → c ≠ d → e ≠ f →
    Six.code a b ≠ Six.code c d ∧ Six.code c d ≠ Six.code e f ∧ Six.code e f ≠ Six.code a b := by
  decide +kernel

-- Multiplication of an integer formal series by 1 - a z, coefficient by coefficient.
def factor (a : Int) (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | i+1 => f (i+1) - a * f i

def lastFour (i : Nat) : Int := (paths step4 i).e
def lastMixed (i : Nat) : Int := (paths (step6 0) i).e

theorem series_four (i : Nat) :
    factor 6 (factor 4 (factor 2 lastFour)) i = if i = 3 then 4 else 0 := by
  match i with
  | 0 | 1 | 2 | 3 => decide +kernel
  | j+4 =>
    have h1 := Transfer.four_count (j+1) (by omega)
    have h2 := Transfer.four_count (j+2) (by omega)
    have h3 := Transfer.four_count (j+3) (by omega)
    have h4 := Transfer.four_count (j+4) (by omega)
    rw [ite_eq_right (by omega)]
    simp only [lastFour, factor, show ∀ n : Nat, n+4=n+1+1+1+1 from fun _ => rfl,
      show ∀ n : Nat, n+3=n+1+1+1 from fun _ => rfl,
      show ∀ n : Nat, n+2=n+1+1 from fun _ => rfl, Int.pow_succ] at *
    omega

theorem series_mixed (i : Nat) :
    factor 8 (factor (-4) (factor 2 (factor (-2) lastMixed))) i =
      if i = 3 then 24 else 0 := by
  match i with
  | 0 | 1 | 2 | 3 => decide +kernel
  | j+4 =>
    have h0 := mixed_count j
    have h1 := mixed_count (j+1)
    have h2 := mixed_count (j+2)
    have h3 := mixed_count (j+3)
    have h4 := mixed_count (j+4)
    rw [ite_eq_right (by omega)]
    simp only [lastMixed, factor, show ∀ n : Nat, n+4=n+1+1+1+1 from fun _ => rfl,
      show ∀ n : Nat, n+3=n+1+1+1 from fun _ => rfl,
      show ∀ n : Nat, n+2=n+1+1 from fun _ => rfl, Int.pow_succ] at *
    omega

theorem sharp_five (b : Bool) :
    (choicesFor b ![b,!b,b,b,b]).card = 5 := by
  rw [choices_card]
  cases b <;> decide +kernel

theorem max_missing_five (b : Bool) :
    ∃ x : Word 5, missing b x = 27 ∧ ∀ y : Word 5, missing b y ≤ 27 := by
  refine ⟨![b,!b,b,b,b],by rw [missing,sharp_five]; decide,?_⟩
  intro y
  have p := many (by decide : 5 ≥ 5) b y
  unfold missing
  omega

theorem all_directions (h : 5 ≤ k) :
    (univ.filter fun s : Word k => ∃ w, cover w ∧ atStep sign4 w = s).card = 2^k := by
  rw [← word_card, ← card_univ]
  congr 1
  apply filter_true_of_mem
  intro s _
  obtain ⟨d,p⟩ := every h false s
  simp only [Bool.false_eq_true,↓reduceIte] at p
  obtain ⟨w,g,_,e⟩ := p
  exact ⟨w,g,e⟩

theorem word_census :
    (univ.filter (fun s : Fin 5 → C => 3 ≤ zeros s)).card = 51 ∧
    (univ.filter (fun s : Fin 7 → C => 3 ≤ zeros s)).card = 939 := by
  rw [eligible,eligible]
  decide +kernel

end
end SnarkCovers.Flower
