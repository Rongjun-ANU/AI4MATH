/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Radial

/-! Reinstate every vertex not incident with a triple line. An entry
marked singular comes with the index of an incident page and an
explicit triple side containing the vertex. -/
namespace JFlat.Disk.Spherical.Radial

def corners (b : Block) : List Pair :=
  b.keys.flatMap fun i => [(i,b.lo),(i,b.hi)]

def Hits (d : Grid) (v : Pair) : Prop :=
  ∃ i ∈ d.graph.nodes, ∃ e ∈ (d.cell i).sides, v ∈ corners e ∧ (d.index e).length = 3

abbrev Stars := Std.HashMap Pair (Sum Nat (Nat × Block))

def starTable (d : Grid) : Stars := Id.run do
  let f := forest d.graph.bound d.graph.bonds
  let mut a : Stars := {}
  for i in d.graph.nodes do
    for v in corners (d.cell i) do a := a.insert v (.inl (root f i))
  for i in d.graph.nodes do
    for e in (d.cell i).sides do
      if (d.index e).length == 3 then
        for v in corners e do a := a.insert v (.inr (i,e))
  return a

def fit (d : Grid) (a : Stars) (v : Pair) (k : Nat) : Bool :=
  match a[v]? with
  | none => false
  | some (.inl j) => j == k
  | some (.inr (i,e)) => i < d.cells.size && (d.cell i).sides.contains e &&
      (corners e).contains v && (d.index e).length == 3

def stars (d : Grid) :=
  let a := starTable d
  let f := forest d.graph.bound d.graph.bonds
  d.graph.nodes.all fun i => (corners (d.cell i)).all fun v => fit d a v (root f i)

def allStars :=
  Rays.jobs.all fun z => z.2.all fun p =>
    match render z.1 p with
    | none => false
    | some g => stars (build g)

end JFlat.Disk.Spherical.Radial
