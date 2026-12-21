/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Bits

namespace JFlat

/-- A vertex is a cyclically ordered triple of positive edge labels. -/
abbrev Vertex := Nat × Nat × Nat
abbrev Web := List Vertex
abbrev Paint := Array Nat
def turn (v : Vertex) : Vertex := (v.2.1,v.2.2,v.1)
def labels (v : Vertex) := [v.1,v.2.1,v.2.2]
def edges (w : Web) := (w.flatMap labels).eraseDups.mergeSort (· ≤ ·)
def distinct3 (a b c : Nat) : Bool := a != b && b != c && c != a
def vertexOK (v : Vertex) := distinct3 v.1 v.2.1 v.2.2 && !(labels v).contains 0

def w4 : Web := [
  (1,2,3),(1,12,4),(4,13,5),(5,14,6),(2,6,7),(7,15,8),(8,16,9),
  (3,9,10),(10,17,11),(11,18,12),(19,30,37),(13,19,20),(20,38,21),
  (14,21,22),(22,39,23),(15,23,24),(24,40,25),(16,25,26),(26,41,27),
  (17,27,28),(28,42,29),(18,29,30),(31,37,36),(31,32,38),
  (32,33,39),(33,34,40),(34,35,41),(35,36,42)]

/-- The input rotation of the T=132 isomer, in the engine's vertex order. -/
def c30Rotation : Web := [
  (4,7,1),(0,9,2),(1,11,3),(2,13,4),(3,5,0),(4,15,6),(5,17,7),
  (6,8,0),(7,19,9),(8,10,1),(9,21,11),(10,12,2),(11,23,13),
  (12,14,3),(13,24,15),(14,16,5),(15,26,17),(16,18,6),(17,27,19),
  (18,20,8),(19,28,21),(20,22,10),(21,29,23),(22,24,12),(23,25,14),
  (24,29,26),(25,27,16),(26,28,18),(27,29,20),(28,25,22)]

def c30Edges := c30Rotation.zipIdx.flatMap fun (v,i) =>
  (labels v).filterMap fun j => if i < j then some (i,j) else none

def c30 : Web := c30Rotation.zipIdx.map fun (v,i) =>
  let e := fun j => c30Edges.idxOf (min i j,max i j) + 1
  (e v.1,e v.2.1,e v.2.2)

def cut (w : Web) (e : Nat) : Option (Web × Nat × Nat × Nat × Nat) := do
  let (ends,rest) := w.partition fun v => (labels v).contains e
  let [x,y] := ends | none
  let pair := fun v : Vertex =>
    let a := if v.1 == e then v else if v.2.1 == e then turn v else turn (turn v)
    a.2
  let (a,b) := pair x
  let (c,d) := pair y
  return (rest,a,b,c,d)

/-- Coalesce pairs of stubs, retaining the least label in each component.
A component with no remaining incidence is a closed circle. -/
def splice (w : Web) (pairs : List (Nat × Nat)) : Web × List Nat := Id.run do
  let mut id := Array.range 46
  for (a,b) in pairs do
    let x := id[a]!
    let y := id[b]!
    id := id.map fun z => if z == x || z == y then min x y else z
  let g := w.map fun (a,b,c) => (id[a]!, id[b]!, id[c]!)
  let loose := ((pairs.map fun p => id[p.1]!).eraseDups).filter fun u =>
    !(g.any fun v => (labels v).contains u)
  return (g,loose)

def corners (w : Web) (mark : Nat) : Option (Array Web × Array Nat) := do
  let (r,a,b,c,d) ← cut w mark
  let (k,[]) := splice r [(a,b),(c,d)] | none
  let (l,[]) := splice r [(a,d),(b,c)] | none
  return (#[w, r ++ [(mark,d,a),(mark,b,c)], k, l], #[a,b,c,d])

/-- An order of vertices meeting the already visited set at each step.
Empty output for a nonempty web detects disconnection. -/
def visitOrder (w : Web) : Web := Id.run do
  let mut order := []
  let mut todo := w
  let mut seen := Array.replicate 46 false
  for _ in [:w.length] do
    let score := fun v : Vertex => ((labels v).filter fun e => seen[e]!).length
    let u := todo.foldl (fun a b => if score a < score b then b else a) todo.head!
    if !order.isEmpty && score u == 0 then return []
    order := u :: order
    todo := todo.erase u
    for e in labels u do seen := seen.set! e true
  return order.reverse

def permutations3 : List Vertex := [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

def enumerate (w : Web) : Array Paint := Id.run do
  let vs := visitOrder w
  if vs.isEmpty then return #[]
  let mut states := #[Array.replicate 46 3]
  for (a,b,c) in vs do
    let mut next := #[]
    for s in states do
      let fits := fun e k => s[e]! == 3 || s[e]! == k
      for (i,j,k) in permutations3 do
        if fits a i && fits b j && fits c k then
          next := next.push (((s.set! a i).set! b j).set! c k)
    states := next
  return states

structure Face where
  vertices : List Nat
  rim : List Nat
  stubs : List Nat
deriving Inhabited, Repr

/-- Traverse the incoming dart, preceding rim edge, then the opposite dart.
Start each orbit at its least (vertex, incoming edge) in lexicographic order. -/
def smallFace (w : Web) : Option Face := do
  guard (!w.isEmpty && w.all vertexOK)
  let n := w.length
  let mut ends := Array.replicate 46 ([] : List Nat)
  let mut darts := #[]
  let mut order := #[]
  for (v,i) in w.zipIdx do
    let vs := [v,turn v,turn (turn v)]
    let keys := (vs.zipIdx.mergeSort (fun a b => a.1.1 ≤ b.1.1)).map fun t => 3*i+t.2
    order := order ++ keys.toArray
    for t in vs do
      let e := t.1
      guard (e < 46)
      ends := ends.set! e (darts.size :: ends[e]!)
      darts := darts.push t
  guard (ends.all fun z => z.isEmpty || z.length == 2)
  let mut used := Array.replicate (3*n) false
  let mut count := 0
  let mut best : Face := ⟨[],[],[]⟩
  for start in order do
    if used[start]! then continue
    count := count + 1
    let mut v := []
    let mut r := []
    let mut x := []
    let mut j := start
    for _ in [:3*n] do
      if used[j]! then break
      used := used.set! j true
      let (_,stub,e) := darts[j]!
      v := j/3 :: v
      r := e :: r
      x := stub :: x
      let [p,q] := ends[e]! | none
      j := if p/3 == j/3 then q else p
    guard (j == start)
    let rim := r.reverse
    if count == 1 || rim.length < best.rim.length ||
        (rim.length == best.rim.length && decide (rim < best.rim)) then
      best := ⟨v.reverse,rim,x.reverse⟩
  guard (used.all id && 2*count == n+4 && !(visitOrder w).isEmpty)
  guard (best.rim.Nodup && best.vertices.Nodup &&
    best.stubs.all (fun e => !best.rim.contains e))
  return best


/-- Rim lengths 1, 2, 3 and 4 denote a reversed zip, bigon, triangle
and square. A nonzero cap is the terminal circle. -/
structure Patch where
  r : List Nat
  x : List Nat
  cap : Nat
deriving Inhabited, Repr

abbrev Path := List Patch

def branches : Nat → Web → List Path
  | 0, _ => []
  | fuel+1, w => Id.run do
    let some f := smallFace w | return []
    let rest := w.zipIdx.filterMap fun (v,i) => if f.vertices.contains i then none else some v
    if rest.any (fun v => (labels v).any f.rim.contains) then return []
    let step := fun (r x : List Nat) (pairs : List (Nat × Nat)) =>
      match splice rest pairs with
      | ([],[e]) => [[Patch.mk r x e]]
      | (g,[]) => (branches fuel g).map (Patch.mk r x 0 :: ·)
      | _ => []
    match f.rim, f.stubs with
    | [i,j], [a,b] => return step [i,j] [a,b] [(a,b)]
    | [i,j,k], [a,b,c] =>
      if !(distinct3 a b c) then return []
      return (branches fuel (rest ++ [(a,b,c)])).map
        (Patch.mk [i,j,k] [a,b,c] 0 :: ·)
    | [i,j,k,l], [a,b,c,d] =>
      return step [i,j,k,l] [a,b,c,d] [(a,b),(c,d)] ++
             step [j,k,l,i] [b,c,d,a] [(b,c),(d,a)]
    | _,_ => return []

def paths (g : Web) (first : Bool) : List Path :=
  if !first then branches g.length g else
  if (smallFace g).isNone then [] else
  (edges g).flatMap fun e => Id.run do
    let some (rest,a,b,c,d) := cut g e | return []
    let (s,[]) := splice rest [(a,d),(b,c)] | return []
    return (branches g.length s).map (Patch.mk [e] [a,d,b,c] 0 :: ·)

def pathCount (g : Web) (m : Nat) : List (Nat × Nat × Nat × Nat) := Id.run do
  let some (ws,_) := corners g m | return []
  return ws.toList.zipIdx.map fun (w,j) =>
    let pp := paths w (j == 0)
    let size := pp.map fun p => 3 * 2 ^ (p.countP fun f => f.r.length == 2)
    ((enumerate w).size, pp.length, size.sum, (pp.map List.length).sum)

def markedOK : Bool :=
  c30Edges.length == 45 && c30Edges[14]? == some (7,8) &&
  (corners c30 15).map Prod.snd == some #[2,14,16,17] &&
  (corners w4 4).map Prod.snd == some #[1,12,13,5] &&
  (w4.zipIdx.filterMap fun (v,i) => if (labels v).contains 4 then some (i+1) else none) == [2,3]

end JFlat
