import HomologicalSnark.FlowerCells

/-! An explicit odd matching cover and signed unit certificate for every
odd Flower graph with at least three petals. The five rows use the same
link and spoke coordinates as the accepted Flower theorems.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerCells.MatchingCover

abbrev Column := Fin 5 → Link
abbrev Petal := Fin 5 → Cell

private def start (r : Fin 5) : Link := #[1,1,2,4,1][r.val]!
private def next (r : Fin 5) : Link := #[2,4,1,2,2][r.val]!
private def turn (r : Fin 5) : Link := #[4,1,2,1,1][r.val]!
private def finish (r : Fin 5) : Link := seam (start r)

/-- A row takes the outgoing link and the unique spoke left over from the
incoming and outgoing links at that petal. -/
private def step (p q : Column) (r : Fin 5) : Cell := ⟨q r,~~~(p r ||| q r)⟩

def complement (s : Cell) : Cell := ⟨~~~s.link,~~~s.spoke⟩

/-- The initial three turns close at the twisted seam. A pair of turns
from `start` to `next` and back inserts two further petals. -/
def cover : Nat → List Petal
  | 0 => [step start next,step next turn,step turn finish]
  | n+1 => step start next :: step next start :: cover n

def row (cells : List Petal) (r : Fin 5) := cells.map (fun s => s r)

/-- The complement is a two-factor in the labelled Flower graph. -/
def Perfect (cells : List Cell) := Factor (cells.map complement)

private def validTurn (p q : Column) := ∀ r, factorAt (~~~(p r)) (complement (step p q r))

private theorem valid : validTurn start next ∧ validTurn next start ∧ validTurn next turn ∧
    validTurn turn finish ∧ ∀ r, ~~~(finish r) = seam (~~~(start r)) := by
  unfold validTurn factorAt
  decide +kernel

theorem perfect (n : Nat) (r : Fin 5) : Perfect (row (cover n) r) := by
  refine ⟨~~~(start r),?_⟩
  induction n with
  | zero =>
    exact ⟨valid.1 r,valid.2.2.1 r,valid.2.2.2.1 r,valid.2.2.2.2 r⟩
  | succ n ih => exact ⟨valid.1 r,valid.2.1 r,ih⟩

def uses (p : Petal) (r : Fin 5) (spoke : Bool) (j : Fin 3) : Nat :=
  ((if spoke then (p r).spoke else (p r).link).getLsbD j.val).toNat

def multiplicity (p : Petal) (spoke : Bool) (j : Fin 3) : Nat :=
  ((List.finRange 5).map (fun r => uses p r spoke j)).sum

/-- The first four matchings have coefficient +1 and the last has coefficient -1. -/
def signedWeight (p : Petal) (spoke : Bool) (j : Fin 3) : Int :=
  (multiplicity p spoke j : Int) - 2 * (uses p 4 spoke j : Int)

private def coversEdges (p : Petal) : Prop := ∀ spoke j,
  multiplicity p spoke j % 2 = 1 ∧ signedWeight p spoke j = 1

private theorem local_weights : coversEdges (step start next) ∧ coversEdges (step next start) ∧
    coversEdges (step next turn) ∧ coversEdges (step turn finish) := by
  unfold coversEdges
  decide +kernel

theorem weights (n : Nat) (p : Petal) (h : p ∈ cover n) : coversEdges p := by
  induction n with
  | zero =>
    rcases List.mem_cons.mp h with rfl|h
    · exact local_weights.1
    rcases List.mem_cons.mp h with rfl|h
    · exact local_weights.2.2.1
    obtain rfl := List.mem_singleton.mp h
    exact local_weights.2.2.2
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact local_weights.1
    rcases List.mem_cons.mp h with rfl|h
    · exact local_weights.2.1
    exact ih h

theorem length_cover (n : Nat) : (cover n).length = 2*n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cover,ih] <;> omega

/-- For each accepted k the displayed five rows are perfect matchings, with
odd multiplicity and integer weight exactly one at every link and spoke. -/
theorem flower_five_matchings (k : Nat) (large : 3 ≤ k) (odd : k%2 = 1) :
    let cells := cover ((k-3)/2)
    cells.length = k ∧ (∀ r, Perfect (row cells r)) ∧
      ∀ p ∈ cells, ∀ spoke j, multiplicity p spoke j % 2 = 1 ∧ signedWeight p spoke j = 1 := by
  exact ⟨(length_cover _).trans (by omega),perfect _,weights _⟩

end HomologicalSnark.FlowerCells.MatchingCover
