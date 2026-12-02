import Tait.Fullerenes

namespace Tait.Finite

/-- Bit planes of the frame codes speed up the finite threshold calculations. -/
structure Packed where
  sign : Nat
  b₀ : Nat
  b₁ : Nat
  b₂ : Nat
  deriving Inhabited

def bits (c : Coloring) (test : Frame → Bool) :=
  c.foldr (fun f n => 2*n + (test f).toNat) 0

def pack (x : Coloring) : Packed := ⟨bits x positive, bits x (fun f => f.val.testBit 0),
    bits x (fun f => f.val.testBit 1), bits x (fun f => f.val.testBit 2)⟩

theorem branch_bit : ∀ a b, branch a b = ((positive a == positive b) && a != b).toNat := by decide

def branchMask (x y : Packed) : Nat :=
  let differentCode := (x.b₀ ^^^ y.b₀) ||| (x.b₁ ^^^ y.b₁) ||| (x.b₂ ^^^ y.b₂)
  differentCode ^^^ (differentCode &&& (x.sign ^^^ y.sign))

/-- Clearing the lowest set bit once per unit of budget. -/
def within : Nat → Nat → Bool
  | 0, m => m == 0
  | k+1, m => m == 0 || within k (m &&& (m-1))

def smallTransition (xs : Array Packed) (relabels : Array (List Packed))
    (k : Nat) (a b : List Nat) : Bool :=
  a.any fun i => b.any fun j => relabels[j]!.any (fun y => within k (branchMask xs[i]! y))

def thresholdPair (cs : Array Coloring) (classes : Array (List Nat)) : Nat × Nat := Id.run do
  if classes.size ≤ 1 then return (0,0)
  let packs := cs.map pack
  let relabels := cs.map (fun c => frames.map (fun s => pack (relabel s c)))
  let ids := List.range classes.size
  let mut first := 8
  for k in [2,4,6] do
    let mut adj := Array.replicate classes.size ([] : List Nat)
    for i in ids do
      for j in [i+1:classes.size] do
        if smallTransition packs relabels k classes[i]! classes[j]! then
          first := min first k
          adj := (adj.modify i (j::·)).modify j (i::·)
    if (component ids (adj[·]!) 0).length == ids.length then return (first,k)
  return (first,8)

def graphProfile (g : Rotation) : Nat × List (Nat × Nat) × (Nat × Nat) := Id.run do
  let cs := colorings g
  let adj := kempeAdj g cs
  let classes := components (List.range cs.size) (adj[·]!)
  let prof := classes.map fun cl =>
    let rs := (cl.map fun i => plusCount cs[i]! % 4).eraseDups
    (cl.length, if rs.length == 1 then rs.head! else 4)
  return (cs.size,prof.mergeSort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)),
    thresholdPair cs classes.toArray)

def prism (m : Nat) : Rotation := ((List.range (2*m)).map fun v =>
  let i := v%m; let l := (i+m-1)%m; let r := (i+1)%m
  if v < m then ⟨m+i,r,l⟩ else ⟨m+r,i,m+l⟩).toArray

def openEnds (g : Rotation) (u v : Nat) :=
  let a := neighbors g u; let b := neighbors g v
  let i := a.idxOf v; let j := b.idxOf u
  [(a[(i+1)%3]!,u),(a[(i+2)%3]!,u),(b[(j+1)%3]!,v),(b[(j+2)%3]!,v)]

/-- Delete two marked endpoints in each factor and join the four ends in cyclic
reverse order, optionally shifted by one step. -/
def glue (g h : Rotation) (a b : Nat × Nat) (split : Bool) : Rotation := Id.run do
  let left := (vertices g).filter fun i => i != a.1 && i != a.2
  let right := (vertices h).filter fun i => i != b.1 && i != b.2
  let cutL := openEnds g a.1 a.2
  let cutR := ((openEnds h b.1 b.2).reverse).rotateLeft split.toNat
  let l := left.map fun v =>
    let atPort := fun p =>
      let j := g[v]!.get p
      if j == a.1 || j == a.2 then left.length + right.idxOf cutR[cutL.idxOf (v,j)]!.1
      else left.idxOf j
    (⟨atPort 0, atPort 1, atPort 2⟩ : Triple Nat)
  let r := right.map fun v =>
    let atPort := fun p =>
      let j := h[v]!.get p
      if j == b.1 || j == b.2 then left.idxOf cutL[cutR.idxOf (v,j)]!.1
      else left.length + right.idxOf j
    (⟨atPort 0, atPort 1, atPort 2⟩ : Triple Nat)
  return (l++r).toArray

def tableRow (g : Rotation) (e : Nat × Nat) (split : Bool) :=
  let h := glue g g e e split
  let (n,classes,thresholds) := graphProfile h
  (n,classes.length,thresholds.2)

def selfGluingTable : Bool :=
  ([(c20,(0,5),false),(c20,(0,5),true),
    (c28,(0,22),false),(c28,(0,22),true),(c28,(22,25),false),(c28,(22,25),true),
    (c28,(19,25),false),(c28,(19,25),true)].map fun (g,e,s) => tableRow g e s) ==
  [(96,2,2),(92,45,4),(1296,3,4),(972,3,4),(576,3,4),(572,3,4),(1216,1,0),(1212,6,4)]

def unmatchedExample (g h : Rotation) (e f : Nat × Nat) (n : Nat) : Bool := Id.run do
  let new := glue g h e f false
  let left := (vertices g).filter (fun i => i != e.1 && i != e.2)
  let cs := colorings new
  let ends := (openEnds g e.1 e.2).take 2
  let spots := ends.map fun (v,w) => (left.idxOf v, (neighbors g v).idxOf w)
  let boundaryColor := fun (c : Coloring) (j : Nat) =>
    let (v,p) := spots[j]!
    (colors c[v]!).get ⟨p%3,Nat.mod_lt _ (by decide)⟩
  return validGraph new && cs.size == n && cs.all fun c => boundaryColor c 0 != boundaryColor c 1

def heterogeneous : Bool :=
  let q := prism 4; let p := prism 5; let h := glue q p (0,1) (0,1) true
  unmatchedExample q p (0,1) (0,1) 9 && unmatchedExample h h (0,6) (1,10) 14

/-- Computational base cases of both families; profile is (class size, N₊ mod 4). -/
def baseCases : Bool :=
  graphProfile (tube 5 2) == (10,List.replicate 10 (1,0),(2,4)) &&
  graphProfile (tube 5 3) == (40,[(40,3)],(0,0)) &&
  graphProfile (tube 5 4) == (200,List.replicate 5 (8,0) ++ [(160,2)],(4,4)) &&
  graphProfile (tube 5 5) == (1040,[(320,3),(720,1)],(4,4)) &&
  graphProfile (tube 6 2) == (20,[(4,0),(16,2)],(4,4)) &&
  graphProfile (tube 6 3) == (152,[(152,2)],(0,0)) &&
  graphProfile (tube 6 4) == (1056,[(64,2),(992,0)],(4,4))

theorem nanotube_base_cases : baseCases = true := by native_decide
theorem self_gluing_table : selfGluingTable = true := by native_decide
theorem incompatible_gluings : heterogeneous = true := by native_decide

end Tait.Finite
