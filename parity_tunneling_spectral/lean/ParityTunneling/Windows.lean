import ParityTunneling.FiveFold
import Tait.NanotubeConnectivity
import Tait.Finite

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Two successive zigzag belts, with every coloured ring edge and every
middle spoke present. A marked window contains a bicoloured cycle which
does not touch either external cut. All arithmetic below is exact. -/

namespace ParityTunneling.Windows
open Tait.Nanotube Tait.Nanotube.Connectivity

private instance : Inhabited Color := ⟨.red⟩

private abbrev Labels := Array (List Color)
abbrev Matrix := Array (Array Nat)

private structure Filling where
  upper : Nat
  ring : Array Color
  deriving Inhabited

structure Edge where
  u : Nat
  v : Nat
  color : Color

private def incoming (w : Nat) (states : Labels) (f : Bool) :=
  states.map fun lower => (beltTiles f lower).map fun t =>
    ({upper := states.toList.idxOf t.upper, ring := (t.edgeColors.drop (2*w)).toArray} : Filling)

private def ringEdges (n offset : Nat) (c : Array Color) :=
  (List.range n).map fun i => ({u := offset+i, v := offset+(i+1)%n, color := c[i]!} : Edge)

private def seam (w : Nat) (middle : List Color) :=
  (List.range w).map fun i =>
    let j := (i+1)%w
    ({u := 2*i+1, v := 2*w+2*((w-j)%w), color := middle[j]!} : Edge)

def interiorEdges (w : Nat) (lower upper : Tile) : List Edge :=
  ringEdges (2*w) 0 (upper.edgeColors.drop (2*w)).toArray ++
    ringEdges (2*w) (2*w) (lower.edgeColors.drop (2*w)).toArray ++ seam w lower.upper

/-- In traversal order the first belt is forward, the second is reversed.
Seam index j occurs after top index j-1 in the first, at upper index -j
in the second. External north/south spokes are omitted. -/
private def cycleCount (w : Nat) (upper lower : Filling) (middle : List Color) : Nat := Id.run do
  let n := 4*w
  let edges := ringEdges (2*w) 0 upper.ring ++ ringEdges (2*w) (2*w) lower.ring ++ seam w middle
  let mut total := 0
  for excluded in colors do
    let mut adj : Array (List Nat) := Array.replicate n []
    for e in edges do
      if e.color != excluded then
        adj := adj.modify e.u (e.v :: ·)
        adj := adj.modify e.v (e.u :: ·)
    for part in Tait.Finite.components (List.range n) (fun v => adj[v]!) do
      if part.all (fun v => adj[v]!.length == 2) then total := total+1
  return total

/-- A two-belt record is stored from the south toward the north. Its middle
spokes occur in the lower tile's upper cut. -/
def cycleMultiplicity (w : Nat) (lower upper : Tile) : Nat :=
  cycleCount w ⟨0,(upper.edgeColors.drop (2*w)).toArray⟩
    ⟨0,(lower.edgeColors.drop (2*w)).toArray⟩ lower.upper

def markedTiles (w : Nat) (lower upper : Tile) : Bool := 0 < cycleMultiplicity w lower upper

structure Windows where
  paths : Matrix
  marked : Matrix
  cycles : Matrix
  histogram : Array Nat
  complete : Bool

private def inc (m : Matrix) (i j n : Nat) := m.modify i (fun row => row.modify j (·+n))

def enumerate (w : Nat) (states : Labels) : Windows := Id.run do
  let a := incoming w states true
  let b := incoming w states false
  let zero := Array.replicate states.size (Array.replicate states.size 0)
  let mut paths := zero
  let mut marked := zero
  let mut cycles := zero
  let mut histogram := Array.replicate (4*w+1) 0
  let mut complete := true
  for j in [:states.size] do
    for last in b[j]! do
      if last.upper >= states.size || last.ring.size != 2*w then complete := false
      for first in a[last.upper]! do
        if first.upper >= states.size || first.ring.size != 2*w then complete := false
        let c := cycleCount w first last states[last.upper]!
        if c >= histogram.size then complete := false
        paths := inc paths first.upper j 1
        if c > 0 then marked := inc marked first.upper j 1
        cycles := inc cycles first.upper j c
        histogram := histogram.modify c (·+1)
  return ⟨paths,marked,cycles,histogram,complete⟩

def total (m : Matrix) := (m.toList.map (fun xs => xs.toList.sum)).sum

def multiply (a b : Matrix) : Matrix := Id.run do
  let n := a.size
  let mut out := #[]
  for i in [:n] do
    let mut row := Array.replicate n 0
    for k in [:n] do
      let x := a[i]![k]!
      if x != 0 then
        for j in [:n] do
          row := row.modify j (· + x*b[k]![j]!)
    out := out.push row
  return out

def five := enumerate 5 ParityTunneling.FiveFold.states
def balancedCuts : Labels := ((words 6).filter Sector.balanced.accepts).toArray
def six := enumerate 6 balancedCuts

theorem five_window_counts : five.complete = true ∧ total five.paths = 520 ∧
    total five.marked = 360 ∧ total five.cycles = 440 ∧
    five.histogram.toList.take 4 = [160,310,20,30] := by native_decide

private def adjacent (v : List Color) : Bool :=
  let d := (v.idxOf .green + 5 - v.idxOf .blue)%5
  d == 1 || d == 4

private def rowOrbit (i : Nat) (adj : Bool) :=
  (((List.range 20).filter (fun j => adjacent ParityTunneling.FiveFold.states[j]! == adj)).map
    fun j => five.paths[i]![j]!).sum

def fiveSquared := multiply five.paths five.paths

theorem five_orbit_matrix : ∀ (i : Fin 20),
    (rowOrbit i false, rowOrbit i true) =
      (if adjacent ParityTunneling.FiveFold.states[i.val]! then (12,8) else (20,12)) :=
  by native_decide

theorem five_primitive : (∀ i j : Fin 20, five.paths[i.val]![j.val]! = five.paths[j.val]![i.val]!) ∧
    (∀ i j : Fin 20, 12 ≤ fiveSquared[i.val]![j.val]!) ∧
    (∃ i j : Fin 20, fiveSquared[i.val]![j.val]! = 12) := by native_decide

/-- Coefficients of a+b√5, with exact integer addition and multiplication. -/
abbrev Quadratic := Int × Int
private def add (x y : Quadratic) : Quadratic := (x.1+y.1,x.2+y.2)
private def mul (x y : Quadratic) : Quadratic := (x.1*y.1+5*x.2*y.2,x.1*y.2+x.2*y.1)
private def bulkWeight (i : Nat) : Quadratic :=
  if adjacent ParityTunneling.FiveFold.states[i]! then (2,0) else (1,1)

private def normSq := (List.range 20).foldl (fun a i => add a (mul (bulkWeight i) (bulkWeight i))) (0,0)
private def markedMoment := (List.range 20).foldl (fun a i =>
  (List.range 20).foldl (fun b j =>
    add b (mul (Int.ofNat (five.cycles[i]![j]!),0) (mul (bulkWeight i) (bulkWeight j)))) a) (0,0)

/-- With v twice the positive orbit eigenvector, this is
5 vᵀWv = (20−7√5)(14+6√5) vᵀv. -/
theorem five_bulk_identity : mul (5,0) markedMoment = mul (mul (20,-7) (14,6)) normSq ∧
    normSq ≠ (0,0) := by native_decide

def sixSquared := multiply six.paths six.paths
def sixCubed := multiply sixSquared six.paths
def sixMarkedMiddle := multiply (multiply six.paths six.marked) six.paths

theorem six_window_counts : balancedCuts.size = 90 ∧ six.complete = true ∧
    total six.paths = 8616 ∧ total six.marked = 5412 ∧
    (∀ i j : Fin 90, 9 ≤ sixSquared[i.val]![j.val]!) ∧
    (∃ i j : Fin 90, sixSquared[i.val]![j.val]! = 9) := by native_decide

/-- Positive denominators, the uniform bound and an attaining endpoint
pair together give the exact minimum 1636/2251. -/
theorem six_marked_minimum :
    (∀ i j : Fin 90, 0 < sixCubed[i.val]![j.val]! ∧
      1636*sixCubed[i.val]![j.val]! ≤ 2251*sixMarkedMiddle[i.val]![j.val]!) ∧
    (∃ i j : Fin 90, 1636*sixCubed[i.val]![j.val]! = 2251*sixMarkedMiddle[i.val]![j.val]!) :=
  by native_decide

/-- Arbitrary finite exterior multiplicities preserve the marked-window
bound. Each entry counts the outside completions at its two endpoints. -/
theorem six_weighted_marked_bound (pairs : List (Fin 90 × Fin 90))
    (weight : Fin 90 → Fin 90 → Nat) :
    1636 * (pairs.map (fun p => weight p.1 p.2 * sixCubed[p.1.val]![p.2.val]!)).sum ≤
    2251 * (pairs.map (fun p => weight p.1 p.2 * sixMarkedMiddle[p.1.val]![p.2.val]!)).sum := by
  induction pairs with
  | nil => simp
  | cons p rest ih =>
    have point := Nat.mul_le_mul_left (weight p.1 p.2) ((six_marked_minimum.1 p.1 p.2).2)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (by simpa only [Nat.mul_left_comm (weight p.1 p.2)] using point) ih

private def capCounts := balancedCuts.map (fun v => (poleOffsets true v).length)
private def afterTwo (transpose : Bool) (i : Nat) :=
  ((List.range 90).map fun j => capCounts[j]! *
    (if transpose then six.paths[j]![i]! else six.paths[i]![j]!)).sum

theorem six_cap_certificate : capCounts.toList.sum = 24 ∧
    (((List.range 90).filter (fun i => (balancedCuts[i]!)[0]! == (balancedCuts[i]!)[3]!)).map
      (fun i => capCounts[i]!)).sum = 12 ∧
    ∀ i : Fin 90, 20*capCounts[i.val]! ≤ afterTwo false i ∧
      20*capCounts[i.val]! ≤ afterTwo true i := by native_decide

end ParityTunneling.Windows
