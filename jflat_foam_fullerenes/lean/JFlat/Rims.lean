/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Fixed
import JFlat.Corners
import JFlat.Four

/-! Check the labelled upper collar against the original, unrefined
web. Check the cellular grading and compare the whole signed incidence
list before and after triangulating horizontal panels. -/
namespace JFlat.Disk.Spherical.Fixed
open Rays Radial

abbrev Edge := Vec × Vec
def endpoints (w : Web) (e : Nat) : Edge :=
  let (i,j) := ends ((mesh w).getD default) e
  (ray (vertices w) i,ray (vertices w) j)

def part (a : Table) (d : Grid) (i : Nat) : Edge :=
  let ks := (d.cell i).keys
  (ray a ks[0]!,ray a ks[1]!)

def same (e : Edge) (x y : Vec) := e == (x,y) || e == (y,x)
def quarter (x y : Vec) := divide (plus (mul 3 x) y) 4
def splitAtQuarter (x y : Vec) (e f : Edge) :=
  let z := quarter x y
  mul 4 z == plus (mul 3 x) y &&
    ((same e x z && same f z y) || (same f x z && same e z y))

def joinsEdge (v : Edge) : List Edge → Bool
  | [e] => same e v.1 v.2
  | [e,f] => splitAtQuarter v.1 v.2 e f || splitAtQuarter v.2 v.1 e f
  | _ => false

def outer (d : Grid) (n : Nat) :=
  d.graph.nodes.filter fun i => (d.cell i).hi == n

def tagged (d : Grid) (s : Soup) (is : List Nat) (e : Nat) :=
  is.filter fun i => s.top.contains (e,d.owner i)

def collar (w : Web) (a : Table) (d : Grid) (s : Soup) (n : Nat) :=
  let is := outer d n
  let es := edges w
  2 ≤ n && n ≤ 64 &&
  d.graph.nodes.all (fun i => (d.cell i).hi ≤ n) &&
  is.all (fun i => (d.cell i).keys.length == 2 && (d.cell i).lo+1 == n &&
    es.any (fun e => s.top.contains (e,d.owner i))) &&
  s.top.all (fun v => es.contains v.1 && is.any (fun i => d.owner i == v.2)) &&
  es.all fun e => joinsEdge (endpoints w e) ((tagged d s is e).map (part a d))

/-- Owners at every vertex, side and page of the actual subdivision. -/
def incidences (d : Grid) : List (List Nat) × List (List Nat) × List (List Nat) := Id.run do
  let mut v : Std.HashMap Pair (List Nat) := {}
  let mut l : Std.HashMap Block (List Nat) := {}
  let mut f := []
  for (b,i) in d.cells do
    f := [i] :: f
    for p in (Radial.corners b).eraseDups do v := v.insert p (i :: v.getD p [])
    for u in b.sides do l := l.insert u (i :: l.getD u [])
  return (v.toList.map Prod.snd,l.toList.map Prod.snd,f)

def seamEuler (d : Grid) : Int :=
  let ss := d.lines.toList.filterMap fun (e,is) =>
    if is.length == 3 && e.side then some e else none
  ((ss.flatMap Radial.corners).eraseDups.length : Int) - ss.length

abbrev Cells := List (List Nat) × List (List Nat) × List (List Nat)
def panelCells (s : Soup) : Cells := (s.sites,s.lines,s.faces.map (fun i => [i]))
def eulerCount (z : Cells) : Int := (z.1.length:Int) - z.2.1.length + z.2.2.length
def positive (z : Cells) := z.1 ++ z.2.2
def normalize (xs : List (List Nat)) :=
  (xs.map fun l => l.eraseDups.mergeSort (· ≤ ·)).mergeSort (· ≤ ·)

def preserves (d : Grid) (s : Soup) (p : Path) :=
  let z := incidences d
  let u := panelCells s
  (-2 * eulerCount z - seamEuler d == (Word.mk p []).deg) &&
    normalize (positive z ++ u.2.1) == normalize (positive u ++ z.2.1)

def rimTest (w : Web) (p : Path) :=
  match construct w p with
  | none => false
  | some (g,s) =>
    let d := build g
    collar w (table w g.net) d s (g.floors.length+1) && preserves d s p

def allRims := jobs.all fun z => z.2.all (rimTest z.1)
end JFlat.Disk.Spherical.Fixed
