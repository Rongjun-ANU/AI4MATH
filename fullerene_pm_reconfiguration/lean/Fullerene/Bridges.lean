-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Fullerene.Graph

namespace Fullerene
variable {p n i j : Nat}
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- A bit selects the adjacent column pair (2i,2i+1). -/
def pairCap (s : Nat) : Tile :=
  ⟨3*(s%2) + 12*(s/2%2) + 48*(s/4%2), 2*(s%2) + 8*(s/2%2) + 32*(s/4%2)⟩
def pairs (p : Nat) := List.range (2^(p/2))
def pairWord (s n : Nat) := foot (pairCap s)::column (pairCap s) n

def blockCheck (p : Nat) :=
  (pairs p).all fun s =>
    decide (pairCap s ∈ ports p (2*pc s)) &&
    (List.range (p/2)).all fun j =>
      s.testBit j ||
      let t := s ||| 2^j
      let x := pairCap s
      let y := pairCap t
      t < 2^(p/2) && pc t == pc s + 1 && (x.d ^^^ y.d) == 3 * 4^j &&
      (x.h ^^^ y.h) == 2 * 4^j && cost (foot x) (foot y) == 1 &&
      cost x y == 3 && cost (idle x.d) (idle y.d) == 4

theorem block_check (hp : Width p) : blockCheck p = true := by
  rcases hp with rfl|rfl <;> decide +kernel

theorem pair_mem (hp : Width p) (hi : i < 2^(p/2)) : Sec p n (2*pc i) (pairWord i n) := by
  have r := List.all_eq_true.mp (block_check hp) i (List.mem_range.mpr hi)
  have h : pairCap i ∈ ports p (2*pc i) := of_decide_eq_true ((Bool.and_eq_true _ _).mp r).1
  exact finish h ⟨column_mem hp (mem_ports.mp h).1,column_node _ _⟩

theorem disjoint (hp : Width p) (hi : i < p/2) (hj : j < p/2) (hne : i ≠ j) :
    (3*4^i) &&& (3*4^j) = 0 := by
  have test : (List.range (p/2)).all (fun a => (List.range (p/2)).all fun b =>
      a == b || ((3*4^a) &&& (3*4^b) == 0)) = true := by
    rcases hp with rfl|rfl <;> decide +kernel
  have r := List.all_eq_true.mp (List.all_eq_true.mp test _ (List.mem_range.mpr hi))
    _ (List.mem_range.mpr hj)
  simpa [hne] using r

/-- The footprint and the exact length are independent of all other
    selected pairs. This proves simultaneous availability after any subset. -/
theorem pair_bridge (hp : Width p) (hi : i < 2^(p/2)) (hj : j < p/2)
    (free : i.testBit j = false) :
    let t := i ||| 2^j
    Sec p n (2*pc i) (pairWord i n) ∧ Sec p n (2*pc i+2) (pairWord t n) ∧
    ((pairCap i).d ^^^ (pairCap t).d) = 3*4^j ∧
    ((pairCap i).h ^^^ (pairCap t).h) = 2*4^j ∧
    Cycle p n (pairWord i n) (pairWord t n) ∧
    dist (pairWord i n) (pairWord t n) = 4*(n+1) := by
  have r := List.all_eq_true.mp (block_check hp) i (List.mem_range.mpr hi)
  have b := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp r).2 j (List.mem_range.mpr hj)
  simp only [free,Bool.false_or,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at b
  obtain ⟨⟨⟨⟨⟨⟨lt,hc⟩,fd⟩,fh⟩,ca⟩,cb⟩,cc⟩ := b
  let t := i ||| 2^j
  have x := pair_mem (n:=n) hp hi
  have y : Sec p n (2*pc i+2) (pairWord t n) := by
    have a := pair_mem (n:=n) hp lt
    rw [hc,Nat.mul_add,Nat.mul_one] at a
    exact a
  have d : dist (pairWord i n) (pairWord t n) = 4*(n+1) := by
    unfold pairWord t
    rw [dist,column_dist,ca,cb,cc]; omega
  refine ⟨x,y,fd,fh,(single_iff hp x.1 y.1).mpr ?_,d⟩
  have ne : holes (pairWord i n) ≠ holes (pairWord t n) := by rw [x.2,y.2]; omega
  refine ⟨fun e => ne (congrArg holes e),?_⟩
  intro w hw e
  by_cases a : holes w = holes (pairWord i n)
  · have k := crossing_gap hp hw y.1 (a ▸ ne)
    exact .inl (dist_zero.mp (show dist (pairWord i n) w = 0 by omega)).symm
  · have k := crossing_gap hp x.1 hw (Ne.symm a)
    exact .inr (dist_zero.mp (show dist w (pairWord t n) = 0 by omega))

/-- A finite exact distance histogram for the exceptional graph. -/
def histogram (ws : List Word) : List Nat :=
  (List.range 25).map fun i => (ws.filter (fun u => dist exceptional u == i)).length

theorem histogram24 :
    let ws := [0,2,4,6].flatMap (fun q => words 6 q 1)
    ws.length = 54 ∧ histogram ws =
    [1,0,0,0,0,0,0,0,0,0,0,0,12,0,8,0,9,0,16,0,4,0,0,0,4] := by
  decide +kernel

end Fullerene
