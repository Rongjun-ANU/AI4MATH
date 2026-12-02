import Tait.Core

namespace Tait.Finite

abbrev Rotation := Array (Triple Nat)
abbrev Coloring := Array Frame

def ports : List Port := [0,1,2]
def frames : List Frame := List.finRange 6
def neighbors (g : Rotation) (v : Nat) := ports.map (g[v]!.get ·)
def vertices (g : Rotation) := List.range g.size

def validGraph (g : Rotation) : Bool := (vertices g).all fun v =>
  let ns := neighbors g v
  ns.eraseDups.length == 3 && !ns.contains v &&
    ns.all (fun w => w < g.size && (neighbors g w).contains v)

structure Link where
  here : Port
  back : Nat
  there : Port
  deriving Repr
structure Step where
  normalize : Bool
  links : List Link

/-- Process vertices in breadth-first order to keep the enumeration sparse. -/
def bfs (g : Rotation) : List Nat := Id.run do
  if g.isEmpty then return []
  let mut order := #[0]
  for j in [:g.size] do
    if j < order.size then
      for v in neighbors g order[j]! do
        if !order.contains v then order := order.push v
  return order.toList ++ ((vertices g).filter (!order.contains ·))

def plan (g : Rotation) (order : List Nat) : List Step := Id.run do
  let mut processed : List Nat := []
  let mut steps : List Step := []
  for v in order do
    let mut links := []
    for i in ports do
      let w := g[v]!.get i
      if let some j := processed.idxOf? w then
        for l in ports do
          if g[w]!.get l == v then links := ⟨i,j,l⟩ :: links
    steps := ⟨processed.isEmpty,links⟩ :: steps
    processed := v :: processed
  return steps

def accepts (s : Step) (f : Frame) (old : List Frame) : Bool :=
  (!s.normalize || f == 0) && s.links.all fun l =>
    (old[l.back]?.map fun a => (colors a).get l.there) == some ((colors f).get l.here)

def Legal : List Step → List Frame → Prop
  | [], [] => True
  | s :: ss, f :: fs => accepts s f fs = true ∧ Legal ss fs
  | _, _ => False

def assignments : List Step → List (List Frame)
  | [] => [[]]
  | s :: ss => (assignments ss).flatMap fun fs =>
      ((frames.filter (accepts s · fs)).map (· :: fs))

/-- Exhaustiveness of the search, for any number of vertices and any port constraints. -/
theorem mem_assignments (ss : List Step) (xs : List Frame) : xs ∈ assignments ss ↔ Legal ss xs := by
  induction ss generalizing xs with
  | nil => cases xs <;> simp [assignments, Legal]
  | cons s ss ih =>
    cases xs with
    | nil => simp [assignments, Legal]
    | cons f fs =>
      simp [assignments, Legal, frames, ih, and_comm]
      constructor
      · rintro ⟨ys,h,g,⟨rfl,rfl⟩,v⟩; exact ⟨h,v⟩
      · rintro ⟨h,v⟩; exact ⟨fs,h,f,⟨rfl,rfl⟩,v⟩

def colorings (g : Rotation) : Array Coloring := Id.run do
  let order := bfs g
  let ranks := (vertices g).map (order.reverse.idxOf ·)
  return ((assignments (plan g order)).map fun x => (ranks.map (x[·]!)).toArray).toArray

/-- A cyclically ordered rotation table for the zigzag tube (poles at rows 0 and 2k-1). -/
def tube (w k : Nat) : Rotation := ((List.range (2*k*w)).map fun v =>
  let r := v / w; let i := v % w
  let atR := fun row col => row*w + col%w
  let prev := (i+w-1)%w; let next := (i+1)%w
  if r == 0 then ⟨atR 1 i, atR 0 next, atR 0 prev⟩
  else if r+1 == 2*k then ⟨atR (r-1) i, atR r prev, atR r next⟩
  else if r%2 == 1 then
    if (r-1)/2%2 == 0 then ⟨atR (r-1) i, atR (r+1) i, atR (r+1) next⟩
    else ⟨atR (r-1) i, atR (r+1) prev, atR (r+1) i⟩
  else if (r-2)/2%2 == 0 then ⟨atR (r-1) prev, atR (r+1) i, atR (r-1) i⟩
    else ⟨atR (r-1) i, atR (r+1) i, atR (r-1) next⟩).toArray

def c20 := tube 5 2
/-- The tetrahedral fullerene, in the vertex numbering and sphere orientation of the manuscript. -/
def c28 : Rotation := #[
  ⟨22,10,16⟩, ⟨17,4,23⟩, ⟨24,5,11⟩, ⟨12,6,18⟩, ⟨7,1,8⟩, ⟨9,2,7⟩, ⟨8,3,9⟩,
  ⟨5,27,4⟩, ⟨4,21,6⟩, ⟨6,15,5⟩, ⟨14,0,13⟩, ⟨13,2,15⟩, ⟨15,3,14⟩, ⟨10,26,11⟩,
  ⟨12,20,10⟩, ⟨11,9,12⟩, ⟨19,0,20⟩, ⟨21,1,19⟩, ⟨20,3,21⟩, ⟨17,25,16⟩,
  ⟨16,14,18⟩, ⟨18,8,17⟩, ⟨26,0,25⟩, ⟨25,1,27⟩, ⟨27,2,26⟩, ⟨22,19,23⟩, ⟨24,13,22⟩, ⟨23,7,24⟩]

def plusCount (c : Coloring) : Nat := (c.toList.filter positive).length

def relabel (σ : Frame) (x : Coloring) : Coloring := x.map (permute σ)
def inverseFrame (x : Frame) : Frame := (frames.find? (fun σ => permute σ x == 0)).getD 0
theorem normalized_unique : ∀ x σ, permute σ x = 0 ↔ σ = inverseFrame x := by decide
def normalize (x : Coloring) := relabel (inverseFrame x[0]!) x

def component (nodes : List Nat) (adj : Nat → List Nat) (start : Nat) : List Nat := Id.run do
  let mut queue := #[start]
  for i in [:nodes.length] do
    if i < queue.size then
      for j in adj queue[i]! do
        if nodes.contains j && !queue.contains j then queue := queue.push j
  return queue.toList.mergeSort

def components (nodes : List Nat) (adj : Nat → List Nat) : List (List Nat) := Id.run do
  let mut seen := []
  let mut result := []
  for i in nodes do
    if !seen.contains i then
      let c := component nodes adj i
      seen := c ++ seen
      result := c :: result
  return result.reverse

def kempeCycles (g : Rotation) (x : Coloring) (omitted : Color) :=
  components (vertices g) fun v =>
    (ports.filter fun p => (colors x[v]!).get p != omitted).map (g[v]!.get ·)

def spectrum (g : Rotation) (x : Coloring) :=
  (ports.flatMap fun c => (kempeCycles g x c).map List.length).mergeSort

def switches (g : Rotation) (x : Coloring) := ports.flatMap fun omitted =>
  let swap : Frame := (⟨1,5,2⟩ : Triple Frame).get omitted
  (kempeCycles g x omitted).map fun cyc =>
    normalize ((vertices g).map fun v => if cyc.contains v then permute swap x[v]! else x[v]!).toArray

def kempeAdj (g : Rotation) (xs : Array Coloring) : Array (List Nat) := Id.run do
  let index := Std.HashMap.ofList ((xs.toList.zipIdx).map fun (c,i) => (c,i))
  return xs.map fun c =>
    ((switches g c).filterMap (fun x => if x == c then none else index[x]?)).eraseDups

def pairCost (x y : Coloring) : Nat × Nat := Id.run do
  let mut n := 0
  let mut deg := 0
  for i in [:x.size] do
    let d := degree x[i]! y[i]!
    if d == 3 then n := n+1
    deg := deg + d
  return (n,deg/2)

def relativeMin (x y : Coloring) : Nat × Nat :=
  (frames.map fun σ => pairCost x (relabel σ y)).foldl (fun a b =>
    if a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2) then a else b) (x.size+1,3*x.size)

end Tait.Finite
