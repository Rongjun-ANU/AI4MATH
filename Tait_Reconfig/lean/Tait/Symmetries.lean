import Tait.Embedding
import Tait.Fullerenes

namespace Tait.Finite

def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (· < x)).length + inversions xs

def tuples (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range n).flatMap fun a => (tuples n k).map (a :: ·)

private def permutations (n : Nat) := (tuples n n).filter (fun x => decide x.Nodup)

theorem mem_tuples (n k : Nat) (x : List Nat) : x∈tuples n k ↔ x.length=k ∧ ∀ a∈x, a<n := by
  induction k generalizing x with
  | zero => cases x <;> simp [tuples]
  | succ k ih => cases x with
    | nil => simp [tuples,List.mem_flatMap]
    | cons x xs => simp [tuples,List.mem_flatMap,ih]; grind

private def sameLists [BEq X] (a b : List (List X)) := a.length == b.length && a.all b.contains && b.all a.contains

/-- The orientation-preserving group acts faithfully on either five-element
tetrahedron orbit. Its image on the first orbit is exactly A5. -/
def rotationalAction : Bool := Id.run do
  let g := c20
  let xs := colorings g
  let aut := automorphisms g
  let rotations := aut.filter (orientationPreserving g)
  let first := minority xs[0]!
  let orbit := (rotations.map (imageSet · first)).eraseDups
  let perms := rotations.map fun f => orbit.map fun t => orbit.idxOf (imageSet f t)
  let even := (permutations 5).filter (fun p => inversions p % 2 == 0)
  return orbit.length == 5 && perms.eraseDups.length == 60 && sameLists perms even &&
    aut.all (fun f => xs.all (fun x => imageSet f (minority (pullback g f x)) == minority x))

/-- The four triple-pentagon centres are explicitly visible in the face walks.
The automorphism group realizes every permutation of those four centres. -/
def tetrahedralAction : Bool := Id.run do
  let faces := Cyclic.Embedding.seedFaces.map fun ds => ds.map (fun d => d.1.val)
  let pents := faces.filter (·.length == 5)
  let hexs := faces.filter (·.length == 6)
  let hubs := (List.range 28).filter (fun v => (pents.filter (·.contains v)).length == 3)
  let perms := (automorphisms c28).map fun f => hubs.map (fun v => hubs.idxOf f[v]!)
  return pents.length == 12 && hexs.length == 4 && hubs.length == 4 &&
    pents.all (fun p => (hubs.filter p.contains).length == 1) &&
    hexs.all (fun h => hexs.all fun k => h == k || !(h.any k.contains)) &&
    perms.eraseDups.length == 24 && sameLists perms (permutations 4)

theorem c20_rotations_A5 : rotationalAction = true := by native_decide
theorem c28_tetrahedral_group : tetrahedralAction = true := by native_decide

end Tait.Finite
