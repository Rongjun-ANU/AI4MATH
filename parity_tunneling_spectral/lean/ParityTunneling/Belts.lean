import Tait.NanotubeGraphColorings

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Lemma 4.1 for the physical cut and circuit edges of Paper I. -/

namespace ParityTunneling.Belts
open Tait.Nanotube Tait.Nanotube.GraphRows

private def hit (c x : Color) : Nat := (x == c).toNat

/-- Number of spokes of the specified colour in a labelled cut word. -/
def multiplicity (c : Color) (v : Word) : Nat := (v.map (hit c)).sum

private theorem one_at_vertex (c s i j : Color) (h : s ≠ i ∧ i ≠ j ∧ j ≠ s) :
    hit c s + hit c i + hit c j = 1 := by
  revert h
  cases c <;> cases s <;> cases i <;> cases j <;> decide

private theorem pole_count (c : Color) {v edges : Word} {i last : Color}
    (walk : Walk v i edges last) :
    multiplicity c v + 2 * multiplicity c edges + hit c i = v.length + hit c last := by
  induction walk with
  | nil => simp [multiplicity]
  | @cons s i j last vs es h _ ih =>
    have one := one_at_vertex c s i j h
    simp only [multiplicity, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- On an open belt, the two endpoint terms are the entire discrepancy. -/
private theorem alternating_count (c : Color) (up low : Word) (width : up.length = low.length)
    {i last : Color} {edges : Word} (walk : Walk (Connectivity.weave up low) i edges last) :
    multiplicity c up + hit c i = multiplicity c low + hit c last := by
  induction up generalizing low i last edges with
  | nil =>
    cases low with
    | nil => cases walk; rfl
    | cons => simp at width
  | cons u us ih =>
    cases low with
    | nil => simp at width
    | cons l ls =>
      simp only [List.length_cons, Nat.succ.injEq] at width
      cases walk with
      | @cons _ _ j _ _ _ hu next =>
        cases next with
        | @cons _ _ k _ _ _ hl rest =>
          have a := one_at_vertex c u i j hu
          have b := one_at_vertex c l j k hl
          have tail := ih ls width rest
          simp only [multiplicity, List.map_cons, List.sum_cons] at tail ⊢
          omega

private theorem orient_count (f : Bool) (c : Color) (v : Word) :
    multiplicity c (orient f v) = multiplicity c v := by
  cases v <;> cases f <;> simp [orient, multiplicity, List.map_reverse]

private theorem rotate_count (c : Color) (v : Word) :
    multiplicity c (rotate v) = multiplicity c v := by
  cases v <;> simp [rotate, multiplicity, Nat.add_comm]

theorem belt_conservation {f : Bool} {up low edges : Word}
    (width : up.length = low.length) (ring : ProperCircuit (stripSpokes f up low) edges)
    (c : Color) : multiplicity c up = multiplicity c low := by
  obtain ⟨seed, walk⟩ := ring
  have h := alternating_count c (orient f up) (rotate (orient f low)) (by simpa using width) walk
  simpa only [rotate_count, orient_count, Nat.add_right_cancel_iff] using h

/-- All actual spoke cuts, listed from the last belt towards the north pole. -/
def cuts : CapEdges → List Word
  | .north v _ => [v]
  | .belt earlier v _ => v :: cuts earlier

theorem cut_count {w L g} (proper : ProperCap w L g) : (cuts g).length = L + 1 := by
  induction proper <;> simp [cuts, *]

private theorem cap_counts {w L g} (proper : ProperCap w L g) (c : Color) :
    (∀ v ∈ cuts g, multiplicity c v = multiplicity c g.boundary) ∧
    multiplicity c g.boundary % 2 = w % 2 := by
  induction proper with
  | @pole v e width ring =>
    obtain ⟨seed, walk⟩ := ring
    have count := pole_count c walk
    constructor
    · simp [cuts, CapEdges.boundary]
    · change multiplicity c v % 2 = w % 2
      omega
  | @belt L g v e prior width ring ih =>
    have equal := belt_conservation (prior.width.trans width.symm) ring c
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | earlier
      · rfl
      · exact (ih.1 u earlier).trans equal
    · exact (congrArg (· % 2) equal.symm).trans ih.2

/-- Lemma 4.1. For every proper physical edge colouring, any two of its
L+1 actual cuts have the same labelled multiplicity and the width's parity. -/
theorem exact_belt_multiplicity {w L : Nat} {g : EdgeColoring}
    (h : IsProper w L (fun _ => true) g) (c : Color)
    {u v : Word} (hu : u ∈ cuts g.cap) (hv : v ∈ cuts g.cap) :
    multiplicity c u = multiplicity c v ∧ multiplicity c v % 2 = w % 2 := by
  obtain ⟨allCuts, parity⟩ := cap_counts h.1 c
  exact ⟨(allCuts _ hu).trans (allCuts _ hv).symm, (congrArg (· % 2) (allCuts _ hv)).trans parity⟩

end ParityTunneling.Belts
