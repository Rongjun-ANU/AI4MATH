import Tait.Finite

namespace Tait.Finite

def faceLengths (g : Rotation) : List Nat := Id.run do
  let mut seen := #[]
  let mut lengths := []
  for u in vertices g do
    for v in neighbors g u do
      if !seen.contains (u,v) then
        let mut pair := (u,v)
        let mut len := 0
        for _ in [:3*g.size] do
          if seen.contains pair then break
          seen := seen.push pair; len := len+1
          let ns := neighbors g pair.2
          pair := (pair.2,ns[(ns.idxOf pair.1+1)%3]!)
        lengths := len :: lengths
  return lengths.mergeSort

/-- Extend a partial vertex bijection in BFS order. Each extension checks adjacency
and non-adjacency to every vertex already assigned. -/
def automorphisms (g : Rotation) : List (Array Nat) := Id.run do
  let order := bfs g
  let mut domain : List Nat := []
  let mut partials : List (List Nat) := [[]]
  for v in order do
    let nv := neighbors g v
    let parent := domain.findIdx? (nv.contains ·)
    partials := partials.flatMap fun images =>
      let cand := match parent with
        | none => vertices g
        | some j => neighbors g images[j]!
      (cand.filter fun y => !images.contains y &&
        (domain.zip images).all fun (p,q) => nv.contains p == (neighbors g y).contains q).map (· :: images)
    domain := v :: domain
  return partials.map fun xs => ((vertices g).map fun v => xs[domain.idxOf v]!).toArray

def orientationPreserving (g : Rotation) (f : Array Nat) : Bool := (vertices g).all fun v =>
  let ns := (neighbors g v).map (f[·]!)
  let dest := neighbors g f[v]!
  ns == dest || ns == dest.rotateLeft 1 || ns == dest.rotateLeft 2

def pullback (g : Rotation) (f : Array Nat) (c : Coloring) : Coloring :=
  normalize ((vertices g).map fun v =>
    let read := fun i => (colors c[f[v]!]!).get
      ⟨(neighbors g f[v]!).idxOf f[g[v]!.get i]! % 3, Nat.mod_lt _ (by decide)⟩
    frame ⟨read 0,read 1,read 2⟩).toArray

def distances (g : Rotation) (root : Nat) : Array Nat := Id.run do
  let mut ds := (Array.replicate g.size g.size).set! root 0
  let mut queue := #[root]
  for j in [:g.size] do
    if j < queue.size then
      let v := queue[j]!
      for w in neighbors g v do
        if ds[w]! == g.size then
          ds := ds.set! w (ds[v]!+1)
          queue := queue.push w
  return ds

def setsOfSize : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, a::xs => ((setsOfSize n xs).map (a :: ·)) ++ setsOfSize (n+1) xs

def minority (c : Coloring) : List Nat :=
  (List.range c.size).filter fun v => positive c[v]! == decide (plusCount c < c.size/2)

def imageSet (f : Array Nat) (s : List Nat) := (s.map (f[·]!)).mergeSort

/-- The finite assertions of Theorem 4.1, in its distance-three definition of tetrahedra. -/
def dodecahedronProfile : Bool := Id.run do
  let g := c20
  let vs := vertices g
  let cs := colorings g
  let ds := vs.map (distances g)
  let tets := (setsOfSize 4 vs).filter fun t => t.all fun x => t.all fun y =>
    x == y || ds[x]![y]! == 3
  let ts := cs.map minority
  let aut := automorphisms g
  let rotations := aut.filter (orientationPreserving g)
  let orbit := fun t => (rotations.map (imageSet · t)).eraseDups
  let orbs := (tets.map fun t => (orbit t).mergeSort).eraseDups
  let adj := kempeAdj g cs
  let mut counts := #[0,0,0]
  for i in [:cs.size] do
    for j in [i+1:cs.size] do
      let a := ts[i]!; let b := ts[j]!
      let best := relativeMin cs[i]! cs[j]!
      let together := (orbit a).contains b
      let common := (a.filter b.contains).length
      let opposite := ((a.map fun v => (vs.find? (fun x => ds[v]![x]! == 5)).getD g.size).mergeSort == b)
      if together && common == 0 && best == (2,15) then counts := counts.modify 0 (·+1)
      else if !together && common == 1 && best == (4,12) then counts := counts.modify 1 (·+1)
      else if !together && common == 0 && opposite && best == (4,18) then counts := counts.modify 2 (·+1)
      else return false
  return validGraph g && faceLengths g == List.replicate 12 5 &&
    cs.size == 10 && cs.all (fun c => plusCount c == 4 || plusCount c == 16) &&
    adj.all List.isEmpty && tets.length == 10 && ts.toList.eraseDups.length == 10 &&
    tets.all ts.contains && aut.length == 120 && rotations.length == 60 &&
    orbs.length == 2 && orbs.all (fun o => o.length == 5 && o.flatten.eraseDups.length == 20) &&
    counts == #[20,20,5]

/-- The counts, single-swap graph, symmetries, spectra and relative distances in Proposition 4.2. -/
def tetrahedralProfile : Bool := Id.run do
  let g := c28
  let cs := colorings g
  let ids := List.range cs.size
  let adj := kempeAdj g cs
  let parts := components ids (adj[·]!)
  let a := ids.filter (fun i => plusCount cs[i]! % 4 == 0)
  let b := ids.filter (fun i => plusCount cs[i]! % 4 == 2)
  if !parts.contains a || !parts.contains b || parts.length != 2 then return false
  let centers := a.filter (fun i => adj[i]!.length == 9)
  let others := a.filter (!centers.contains ·)
  let aut := automorphisms g
  let fixed := ids.filter fun i => aut.all fun f => pullback g f cs[i]! == cs[i]!
  let spectra := cs.map (spectrum g)
  let records := (b.flatMap fun i => a.flatMap fun j => frames.map fun σ => pairCost cs[i]! (relabel σ cs[j]!))
  let hist := [6,8,10,12,14].map fun n => (records.filter (fun p => p.1 == n)).length
  let atSix := (records.filter (fun p => p.1 == 6)).map Prod.snd
  let sp1 := b.filter (fun i => spectra[i]! == [8,8,8,20,20,20])
  let sp2 := b.filter (fun i => spectra[i]! == [8,8,14,14,20,20])
  return validGraph g && faceLengths g == List.replicate 12 5 ++ List.replicate 4 6 &&
    cs.size == 30 && a.length == 10 && b.length == 20 && centers.length == 1 &&
    others.all (fun i => adj[i]!.length == 3) &&
    (components others (adj[·]!)).map List.length == [3,3,3] &&
    aut.length == 24 && fixed == centers &&
    spectra[centers.head!]! == [8,8,8,8,8,8,12,12,12] &&
    others.all (fun i => spectra[i]! == [8,8,12,28,28]) && sp1.length == 8 && sp2.length == 12 &&
    records.length == 1200 && hist == [120,432,400,224,24] && atSix.min? == some 23

end Tait.Finite
