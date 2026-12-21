/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Census

/-! Section 5. Enumerate marked-edge orbits on the nine supplied
zero-deficit rotations, and check the recorded nonunit Smith triples
against both ranks and the four lists of homology degrees. -/

open JFlat
namespace EdgeReview

abbrev Adj := Array (Array Nat)
abbrev Entry := String × Nat × Nat × Nat
abbrev Pivot := Int × Int × Nat

def graph (line : String) : Option Adj := do
  let _ ← parseGraph line
  let n::v ← (line.trimAscii.toString.splitOn " ").mapM String.toNat? | none
  let cells := v.toArray
  return (Array.range n).map (fun i => #[cells[3*i]!,cells[3*i+1]!,cells[3*i+2]!])

/-- Number vertices on first encounter, scanning a triple from the
incoming edge in its given cyclic order. A rooted isomorphism forces
these numbers. Equal codes give the isomorphism by matching numbers. -/
def rooted (g : Adj) (x y : Nat) : Option (Array Nat) := do
  let mut order := #[(x,y)]
  let mut index := (Array.replicate g.size g.size).set! x 0
  let mut code := #[]
  for i in [:g.size] do
    let some (u,first) := order[i]? | none
    let start := g[u]!.idxOf first
    guard (start < 3)
    for k in [:3] do
      let v := g[u]![(start+k)%3]!
      if index[v]! == g.size then
        index := index.set! v order.size
        order := order.push (v,u)
      code := code.push index[v]!
  return code

/-- Forget the direction of the root edge while preserving the
orientation at each vertex. Keep the least engine edge in each orbit. -/
def representatives (name : String) (g : Adj) : Option (List Entry) := do
  let mut seen := #[]
  let mut answer := #[]
  let mut id := 0
  for u in [:g.size] do
    for v in g[u]! do
      if u < v then
        let p ← rooted g u v
        let q ← rooted g v u
        if !seen.contains p && !seen.contains q then
          seen := (seen.push p).push q
          answer := answer.push (name,id,u,v)
        id := id+1
  guard (2*id == 3*g.size)
  return answer.toList

def orbits (planar rotation kempe : String) : Option (List Entry) := do
  let graphs ← (rotation.trimAscii.toString.splitOn "\n").mapM graph
  let rows := (tableRows planar).take 35
  let mut out := []
  let mut total := 0
  let mut count := 0
  for row in rows do
    if row[9]! != "0" then continue
    let name := row[0]!
    let [info] := (tableRows kempe).filter (fun r => r[0]! == name) | none
    guard (info[2]! == row[3]!)
    let n ← ((name.splitOn "#").head!.drop 1).toString.toNat?
    let k ← info[1]!.toNat?
    guard (n ≤ 36 && k > 0)
    let some g := (graphs.filter (fun a => a.size == n))[k-1]? | none
    let list ← representatives name g
    out := out ++ list
    total := total + (3*g.size)/2
    count := count+1
  guard (count == 9 && total == 447 && out.length == 293)
  return out

def sameEdges (actual : List Entry) (rows : List (List String)) : Bool :=
  let saved := rows.mapM fun r => do
    return (r[0]!,← r[2]!.toNat?,← r[3]!.toNat?,← r[4]!.toNat?)
  match saved with
  | none => false
  | some xs => xs.length == actual.length && actual.all (xs.contains ·)

def readPivot (s : String) : Option Pivot := do
  let [x,y,z] := s.splitOn "," | none
  return (← x.toInt?,← y.toInt?,← z.toNat?)

def readBlock (s : String) : Option (List Pivot) := do
  if s.isEmpty then return []
  let ps ← ((s.drop 1 |>.dropEnd 1).toString.splitOn ")(").mapM readPivot
  guard (String.join (ps.map fun (x,y,z) => s!"({x},{y},{z})") == s)
  return ps

def degrees (l : List Int) : String :=
  if l.isEmpty then "0" else
    String.intercalate " " (((l.mergeSort (· ≤ ·)).eraseDups).map fun i => s!"{i}:{l.count i}")

def checkBlocks (r : List String) (grades : List (List String)) : Option Unit := do
  let [name,t,k,_,_,status,_,unitRanks,zeroRanks,hom,pivots] := r | none
  let sel := grades.filter fun row => row.take 3 == [name,t,k]
  if status == "unresolved" then
    guard (pivots.isEmpty && sel.isEmpty)
    return ()
  guard (status == "resolved" && pivots.startsWith "[" && pivots.endsWith "]")
  let blocks ← ((pivots.drop 1 |>.dropEnd 1).toString.splitOn "][").mapM readBlock
  let ranks ← quadNums unitRanks
  let red ← quadNums zeroRanks
  let dims ← quadNums hom
  let [grade] := sel | none
  guard (blocks.length == 4)
  let mut ds : Array (List Int) := Array.replicate 4 []
  for ps in blocks, i in [:4] do
    guard (red[i]! + ps.length == ranks[i]!)
    for (x,y,e) in ps do
      guard (e > 0 && x + (#[1,1,2,1] : Array Int)[i]! == y + 6*(e : Int))
      ds := ds.modify i (x :: ·)
      ds := ds.modify ((i+1)%4) (y :: ·)
  guard (ds.map List.length == dims && (ds.map degrees).toList == grade.drop 7)

end EdgeReview

open EdgeReview
def main : IO Unit := do
  let some es := orbits planarData rotationData kempeData | throw (IO.userError "Rotation error")
  let rows := tableRows edgeData
  unless sameEdges es rows && !sameEdges es rows.tail do
    throw (IO.userError "Orbit mismatch or missing row accepted")
  IO.println "Verified 293 edge orbits on 447 edges and rejected a missing representative"
  let grades := tableRows gradeData
  unless (rows.all fun r => (checkBlocks r grades).isSome) && grades.length == 203 do
    throw (IO.userError "Smith pivot, degree or rank mismatch")
  let some r := rows.find? (fun a => a[0]! == "C30#2" && a[2]! == "14") |
    throw (IO.userError "Missing C30#2 edge 14")
  for altered in ["[][][][]","[][(3,-2,2)(4,-1,1)][(0,-4,1)(1,-3,1)][]",
      "[][(4,-1,1)(4,-1,1)][(0,-4,1)(1,-3,1)][]"] do
    if (checkBlocks (r.set 10 altered) grades).isSome then
      throw (IO.userError "Incorrect Smith block accepted")
  IO.println "Verified 812 pivot lists and 203 profiles, rejected missing pivots, wrong power and wrong degree"
