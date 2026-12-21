import ParityTunneling.Windows

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Condition the five-fold transfer on both its cut word and its Vigneron
phase. A ten-belt block admits a uniform strictly positive marked
fraction even after fixing both ends and the phase increment. -/
namespace ParityTunneling.GradedWindows
open Tait.Nanotube Tait.Nanotube.Connectivity
abbrev State := Fin 80
def word (i : State) := FiveFold.states[i.val/4]!
def phase (i : State) : Residue := ⟨i.val%4,by omega⟩
def incoming (b : Bool) (j : State) : List (Word × Residue) :=
  (beltTiles false (word j)).flatMap fun l =>
    ((beltTiles true l.upper).filter (fun h => !b || Windows.markedTiles 5 l h)).map
      (fun h => (h.upper,phase j-l.offset-h.offset))

private def counts (b : Bool) : Windows.Matrix :=
  let all := (Array.ofFn (n:=80) fun j => incoming b j)
  Array.ofFn (n:=80) fun i => Array.ofFn (n:=80) fun j =>
    (all[j.val]!).countP fun e => decide (e=(word i,phase i))

def paths := counts false
def marked := counts true
def squared := Windows.multiply paths paths
def fiveBlocks := Windows.multiply (Windows.multiply squared paths) squared
def markedMiddle := Windows.multiply (Windows.multiply squared marked) squared

/-- Entries with zero denominator impose no condition. A positive
endpoint pair attains the stated minimum. -/
theorem marked_minimum :
    (∀ i j : State, 546*fiveBlocks[i.val]![j.val]! ≤ 1135*markedMiddle[i.val]![j.val]!) ∧
    (∃ i j : State, 0<fiveBlocks[i.val]![j.val]! ∧
      546*fiveBlocks[i.val]![j.val]! = 1135*markedMiddle[i.val]![j.val]!) := by native_decide

/-- The endpoint table retains every proper filling with its actual phase.
This comparison includes each allowed filling with its full multiplicity. -/
theorem entries : ∀ (b : Bool) (j : State), (incoming b j).Perm
    ((List.finRange 80).flatMap (fun i => List.replicate
      ((if b then marked else paths)[i.val]![j.val]!) (word i,phase i))) := by native_decide

/-- Any nonnegative weighting of the exterior completions, including a
fixed parity and a north-cap event, preserves the entrywise inequality. -/
theorem weighted_bound (pairs : List (State × State)) (weight : State → State → Nat) :
    546*(pairs.map (fun p => weight p.1 p.2*fiveBlocks[p.1.val]![p.2.val]!)).sum ≤
      1135*(pairs.map (fun p => weight p.1 p.2*markedMiddle[p.1.val]![p.2.val]!)).sum := by
  induction pairs with
  | nil => simp
  | cons p rest ih =>
    have h := Nat.mul_le_mul_left (weight p.1 p.2) (marked_minimum.1 p.1 p.2)
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (by simpa only [Nat.mul_left_comm (weight p.1 p.2)] using h) ih
end ParityTunneling.GradedWindows
