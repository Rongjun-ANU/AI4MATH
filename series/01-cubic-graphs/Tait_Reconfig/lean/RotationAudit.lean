import Tait.NanotubeAlignment
import Tait.Finite

namespace RotationAudit
open Tait.Nanotube Tait.Nanotube.Connectivity

abbrev EdgeTable := Std.HashMap (Nat × Nat) Tait.Color
def key (a b : Nat) := (min a b,max a b)
def asFin : Tait.Nanotube.Color → Tait.Color
  | .red => 0 | .green => 1 | .blue => 2

def addRing (dict : EdgeTable) (ring : List Nat) (cs : Word) : Option EdgeTable := do
  if ring.length≠cs.length then return ← none
  let mut out := dict
  let vs := ring.toArray
  for (c,j) in cs.zipIdx do
    let a ← vs[j]?
    let b ← vs[(j+1)%vs.size]?
    let e := key a b
    if out.contains e then return ← none
    out := out.insert e (asFin c)
  return out

/-- Decode through graph neighbours, independently of all sign and cost
formulae in the transfer. Cyclic edge j joins traversal positions j and j+1. -/
def decode (w k : Nat) (x : Code) : Option Tait.Finite.Coloring := do
  let layers := x.reverse.toArray
  if layers.size≠k+1 then return ← none
  let mut e : EdgeTable := {}
  for j in [:k] do
    let t ← layers[j+1]?
    if t.upper.length≠w then return ← none
    for (c,i) in t.upper.zipIdx do
      let edge := key ((2*j)*w+i) ((2*j+1)*w+i)
      if e.contains edge then return ← none
      e := e.insert edge (asFin c)
  let north ← layers[0]?
  e ← addRing e (List.range w) (north.edgeColors.drop w)
  for j in [:k-1] do
    let top := 2*j+1
    let index (i : Nat) := if j%2=0 then i%w else (w - i%w)%w
    let vs := (List.range w).flatMap fun i => [top*w+index i,(top+1)*w+index (i+1)]
    let strip ← layers[j+1]?
    e ← addRing e vs (strip.edgeColors.drop (2*w))
  let south ← layers[k]?
  e ← addRing e ((List.range w).map fun i => (2*k-1)*w+i) (south.edgeColors.drop w)
  if e.size≠3*w*k then return ← none
  let g := Tait.Finite.tube w k
  let mut out := #[]
  for (nb,v) in g.toList.zipIdx do
    let a ← e[key v nb.a]?
    let b ← e[key v nb.b]?
    let c ← e[key v nb.c]?
    let triple : Tait.Triple Tait.Color := ⟨a,b,c⟩
    let f := Tait.frame triple
    if Tait.colors f ≠ triple then return ← none
    out := out.push f
  return out

def audit (w k : Nat) : IO Unit := do
  let xs := (closedCodes w (k-1) Sector.all.accepts).toArray
  let actual := Tait.Finite.colorings (Tait.Finite.tube w k)
  let target := Std.HashSet.ofList actual.toList
  let mut got := ({} : Std.HashSet Tait.Finite.Coloring)
  let mut labelled := ({} : Std.HashSet Tait.Finite.Coloring)
  let mut previous : Option (Code × Tait.Finite.Coloring) := none
  let mut pairs := 0
  for x in xs do
    let some col := decode w k x | throw (IO.userError "unassigned or improper edges")
    unless Tait.Finite.plusCount col % 4 == (residue x).val do
      throw (IO.userError "rotation sign mismatch")
    labelled := labelled.insert col
    got := got.insert (Tait.Finite.normalize col)
    if let some (y,other) := previous then
      let some stat := replayClosed (k-1) x y | throw (IO.userError "replay failed")
      let (br,ch) := Tait.Finite.pairCost col other
      unless stat.positiveA == Tait.Finite.plusCount col && stat.positiveB == Tait.Finite.plusCount other &&
          stat.branches == br && stat.changedEnds == 2*ch do throw (IO.userError "paired totals mismatch")
      pairs := pairs + 1
    previous := some (x,col)
  unless labelled.size == xs.size && got.size == actual.size && actual.size*6 == xs.size &&
      got.toList.all target.contains do throw (IO.userError "enumeration mismatch")
  IO.println s!"w={w} k={k} labelled={labelled.size} normalized={got.size} pairs={pairs} exact agreement"

#eval show IO Unit from do
  for (w,k) in [(5,2),(5,3),(5,4),(5,5),(6,2),(6,3),(6,4)] do audit w k

end RotationAudit
