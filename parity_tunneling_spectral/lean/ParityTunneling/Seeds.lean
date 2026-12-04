import Tait.FiniteCoverage

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Finite witnesses evaluated from cyclic neighbour lists and proper colourings.
Vertices and Atlas records follow the manuscript's numbering. -/

namespace ParityTunneling.Seeds
open Tait Tait.Finite

def c40 : Rotation := #[
  ⟨1,6,4⟩,⟨2,5,0⟩,⟨3,8,1⟩,⟨4,10,2⟩,⟨0,12,3⟩,⟨1,9,7⟩,⟨7,15,0⟩,⟨5,17,6⟩,
  ⟨2,11,9⟩,⟨8,19,5⟩,⟨3,13,11⟩,⟨10,21,8⟩,⟨4,16,14⟩,⟨14,23,10⟩,⟨12,25,13⟩,
  ⟨6,18,16⟩,⟨15,27,12⟩,⟨7,20,18⟩,⟨17,29,15⟩,⟨9,22,20⟩,⟨19,31,17⟩,⟨11,24,22⟩,
  ⟨21,32,19⟩,⟨13,26,24⟩,⟨23,34,21⟩,⟨14,28,26⟩,⟨25,36,23⟩,⟨16,30,28⟩,⟨27,37,25⟩,
  ⟨18,31,30⟩,⟨29,39,27⟩,⟨20,33,29⟩,⟨22,35,33⟩,⟨32,39,31⟩,⟨24,36,35⟩,⟨34,38,32⟩,
  ⟨26,37,34⟩,⟨28,38,36⟩,⟨39,35,37⟩,⟨30,33,38⟩]

def protected40 : List Nat := [8,9,12,21,25]
def apices : List Nat := [0,1,2,3]

/-- Enumeration order of descendants at a single simultaneous truncation. -/
def partialTruncate (g : Rotation) (selected : Nat → Bool) : Rotation := Id.run do
  let start := fun v => ((List.range v).map fun u => if selected u then 3 else 1).sum
  let endpoint := fun v u => start v + (if selected v then (neighbors g v).idxOf u else 0)
  let rows := (vertices g).flatMap fun v =>
    let ext := fun i => endpoint (g[v]!.get i) v
    if selected v then ports.map fun i =>
      ⟨ext i, start v + (i.val+1)%3, start v + (i.val+2)%3⟩
    else [⟨ext 0,ext 1,ext 2⟩]
  return rows.toArray

def k4 : Rotation := #[⟨1,2,3⟩,⟨0,3,2⟩,⟨0,1,3⟩,⟨0,2,1⟩]

private def opposite (g : Rotation) (d : Nat) :=
  let v := d/3
  let w := (neighbors g v)[d%3]!
  3*w + (neighbors g w).idxOf v

private def turn (d k : Nat) := 3*(d/3) + (d%3+k)%3
private def faceStep (g : Rotation) (d : Nat) := turn (opposite g d) 1

private def onPentagon (g : Rotation) (d : Nat) : Bool :=
  let step := faceStep g
  let a := step d
  let b := step a
  let c := step b
  let e := step c
  [d,a,b,c,e].eraseDups.length == 5 && step e == d

/-- Each of the three incident face walks has period five exactly at
these four vertices of the 28-vertex seed. -/
theorem tetrahedral_apices :
    (vertices c28).filter (fun v => ports.all (fun i => onPentagon c28 (3*v+i.val))) = apices := by
  native_decide

/-- Vertices of the leapfrog are darts. Their three neighbours are the
opposite dart, the next dart on the face, and the previous one. -/
def leapfrog (g : Rotation) : Rotation :=
  ((List.range (3*g.size)).map fun d =>
    ⟨opposite g d, faceStep g d, opposite g (turn d 2)⟩).toArray

def doubleLeapfrog := leapfrog (leapfrog k4)
def apexLift := partialTruncate c28 apices.contains

def planeMap : Array Nat := #[15,32,7,16,25,4,17,20,10,35,12,5,34,19,6,33,24,0,
  29,14,11,27,31,3,28,18,2,23,13,8,22,26,9,21,30,1]

/-- A bijection preserving every cyclic vertex rotation, with one common
orientation throughout the embedding. -/
def orientedMap (g h : Rotation) (phi : Array Nat) : Bool :=
  g.size == h.size && phi.size == g.size && phi.toList.mergeSort == vertices h &&
    (vertices g).all fun u =>
      let mapped := (neighbors g u).map fun v => phi[v]!
      let target := neighbors h phi[u]!
      (List.range 3).any fun r => mapped == target.rotateLeft r

theorem double_leapfrog_isomorphism :
    doubleLeapfrog.size = 36 ∧ apexLift.size = 36 ∧ orientedMap doubleLeapfrog apexLift planeMap = true :=
  by native_decide

def classes (g : Rotation) : List (List Coloring) := Id.run do
  let xs := colorings g
  let adj := kempeAdj g xs
  let parts := (components (List.range xs.size) fun i => adj[i]!).mergeSort (fun a b => a.length ≥ b.length)
  return parts.map fun p => p.map fun i => xs[i]!

private def summary (parts : List (List Coloring)) :=
  parts.map fun part => (part.length, (part.map fun c => plusCount c % 4).eraseDups)

def partitions40 := classes c40
def partitions28 := classes c28
def partitions36 := classes doubleLeapfrog

theorem normalized_coverage_40 (c : Coloring) :
    c ∈ (colorings c40).toList ↔ Coverage.valid c40 c = true := by
  apply Coverage.sound_and_complete
  native_decide

theorem normalized_coverage_36 (c : Coloring) :
    c ∈ (colorings doubleLeapfrog).toList ↔ Coverage.valid doubleLeapfrog c = true := by
  apply Coverage.sound_and_complete
  native_decide

theorem seed_enumerations_nodup :
    (colorings c40).toList.Nodup ∧ (colorings doubleLeapfrog).toList.Nodup := by native_decide

theorem seed_class_profiles :
    summary partitions40 = [(92,[2]),(58,[0]),(1,[2])] ∧
    summary partitions28 = [(20,[2]),(10,[0])] ∧ summary partitions36 = [(20,[2]),(10,[0])] :=
  by native_decide

def branchingSet (a b : Coloring) : List Nat :=
  (List.range a.size).filter fun v => branch a[v]! b[v]! == 1

/-- All relative colour permutations are included. A row consists of the
numbers of fixed and expanding branching vertices. -/
def profiles (selected : Nat → Bool) (left right : List Coloring) : List (Nat × Nat) :=
  left.flatMap fun a => right.flatMap fun b => frames.map fun σ =>
    let bs := branchingSet a (relabel σ b)
    ((bs.filter (fun v => !selected v)).length, (bs.filter selected).length)

def within40 := profiles (fun v => !protected40.contains v) partitions40[0]! partitions40[2]!
def cross28 := profiles apices.contains partitions28[0]! partitions28[1]!
def cross36 := profiles (fun _ => false) partitions36[0]! partitions36[1]!

private def witness (left right : List Coloring) (fixed : List Nat) : Bool :=
  left.any fun a => right.any fun b => frames.any fun σ => branchingSet a (relabel σ b) == fixed

theorem protected_seed_witnesses :
    witness partitions40[0]! partitions40[1]! [8,9,12,21] = true ∧
    witness partitions40[2]! partitions40[1]! [8,12,21,25] = true ∧
    within40.length = 552 ∧ within40.count (2,4) = 3 ∧ (2,4) ∈ within40 ∧
    within40.all (fun p => decide (6 ≤ p.1+p.2 ∧ 4 ≤ p.2)) = true := by native_decide

def iteratedCost (m : Nat) (p : Nat × Nat) := p.1 + 3^m*p.2

theorem iterated_lower (m : Nat) (p : Nat × Nat) (hs : 6 ≤ p.1+p.2) (hu : 4 ≤ p.2) :
    4*3^m+2 ≤ iteratedCost m p := by
  have pos : 0 < 3^m := Nat.pow_pos (by decide)
  obtain ⟨q,eq⟩ : ∃ q, 3^m = q+1 := ⟨3^m-1,by omega⟩
  have bound := Nat.mul_le_mul_left q hu
  simp only [iteratedCost,eq,Nat.succ_mul,Nat.mul_succ] at *
  simp only [Nat.zero_mul, Nat.mul_zero] at bound ⊢
  omega

/-- Exact optimum over all 552 seed comparisons for every truncation depth. -/
theorem protected_minimum (m : Nat) :
    (∃ p ∈ within40, iteratedCost m p = 4*3^m+2) ∧
    ∀ p ∈ within40, 4*3^m+2 ≤ iteratedCost m p := by
  obtain ⟨_,_,_,_,mem,lower⟩ := protected_seed_witnesses
  refine ⟨⟨(2,4),mem, by simp [iteratedCost,Nat.mul_comm,Nat.add_comm]⟩,?_⟩
  intro p hp
  obtain ⟨hs,hu⟩ := of_decide_eq_true (List.all_eq_true.mp lower p hp)
  exact iterated_lower m p hs hu

theorem double_leapfrog_pairs :
    cross28.length = 1200 ∧ cross28.count (5,1) = 96 ∧ cross28.count (8,0) = 168 ∧
    (8,0) ∈ cross28 ∧ cross28.all (fun p => 8 ≤ iteratedCost 1 p) = true ∧
    (8,0) ∈ cross36 ∧ cross36.all (fun p => 8 ≤ p.1) = true := by native_decide

end ParityTunneling.Seeds
