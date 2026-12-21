/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Rays
import Std.Data.HashMap

/-! Subdivide each horizontal panel into the triangles of the original
mesh. A cell with keys I and levels [l,h] has nonnegative coefficients
supported in I, with sum in [l,h]. This describes both the trapezoidal
walls and the triangular horizontal pieces. -/
namespace JFlat.Disk.Spherical.Radial

structure Block where
  keys : List Nat
  lo : Nat
  hi : Nat
deriving Inhabited, DecidableEq, BEq, Hashable, Repr

def subs : List Nat → List (List Nat)
  | [] => [[]]
  | i::is => let r := subs is; r ++ r.map (i::·)

def Block.faces (b : Block) : List Block :=
  (subs b.keys).flatMap fun l =>
    [Block.mk l b.lo b.hi, Block.mk l b.lo b.lo, Block.mk l b.hi b.hi]

def Block.incl (e b : Block) :=
  b.lo ≤ e.lo && e.hi ≤ b.hi && e.keys.all b.keys.contains

def Block.sane (ts : Web) (b : Block) :=
  (b.keys.Pairwise (· < ·) : Bool) && 0 < b.lo &&
    ((b.keys.length == 3 && b.lo == b.hi) || (b.keys.length == 2 && b.hi == b.lo+1)) &&
    ts.any (fun t => b.keys.all (labels t).contains)

def Block.side (e : Block) :=
  (e.keys.length == 2 && e.lo == e.hi) || (e.keys.length == 1 && e.hi == e.lo+1)

def Block.sides (b : Block) := (b.faces.filter Block.side).eraseDups

abbrev Data := Array (Block × Nat)
abbrev Index := Std.HashMap Block (List Nat)

def pieces (g : Globe) : Data := Id.run do
  let m := g.net
  let mut a := #[]
  for (l,i) in g.floors.zipIdx do
    let r := g.floors.length-i
    for e in live l.before do
      let d := m.label.toList.idxOf e
      let v := d/3
      let w := m.rev d/3
      a := a.push (⟨[min v w,max v w],r,r+1⟩,wall i e)
    for (t,k) in l.panels.zipIdx do
      for f in t.leaves do
        let j := m.web.length + m.rims.idxOf f
        for d in f do
          let v := d/3
          let w := m.rev d/3
          a := a.push (⟨[min v w,max v w,j],r,r⟩,panel i k)
  return a

structure Grid where
  cells : Data
  lines : Index
  first : Array Nat
  bonds : List (Block × Pair)

def build (g : Globe) : Grid := Id.run do
  let a := pieces g
  let mut idx : Index := {}
  let mut pick := Array.replicate (64*(g.floors.length+1)) a.size
  for ((b,e),i) in a.zipIdx do
    pick := pick.set! e i
    idx := idx.insert b (i :: idx.getD b [])
    for s in b.sides do idx := idx.insert s (i :: idx.getD s [])
  let ps := idx.toList.filterMap fun (s,is) =>
    match is with
    | [i,j] => some (s,i,j)
    | _ => none
  return ⟨a,idx,pick,ps⟩

namespace Grid
def graph (d : Grid) : Graph := ⟨List.range d.cells.size,d.bonds.map Prod.snd,d.cells.size⟩
def cell (d : Grid) (i : Nat) := (d.cells[i]!).1
def owner (d : Grid) (i : Nat) := (d.cells[i]!).2
def pick (d : Grid) (e : Nat) := d.first.getD e d.cells.size
def index (d : Grid) (b : Block) := d.lines.getD b []

def valid (d : Grid) (ts : Web) (s : Soup) :=
  let n := d.cells.size
  let k := forest d.graph.bound d.graph.bonds
  let f := forest (raw s).bound s.bonds
  let present := s.faces.foldl (fun a i => a.setIfInBounds i true)
    (Array.replicate (raw s).bound false)
  d.graph.valid && (List.range n).all (fun i =>
    let b := d.cell i
    let r := root f (d.owner i)
    b.sane ts && d.index b == [i] && present.getD (d.owner i) false &&
    root f (d.owner (root k i)) == r && root k (d.pick r) == root k i &&
    b.sides.all fun e =>
      let xs := d.index e
      xs.contains i && xs.length ≤ 3 && xs.Nodup && xs.all fun j =>
        j < n && e.incl (d.cell j) && (xs.length == 3 || root k j == root k i)) &&
  s.faces.all (fun e => d.pick e < n && d.owner (d.pick e) == e) &&
  d.bonds.all fun (e,i,j) => e.side && e.incl (d.cell i) && e.incl (d.cell j) &&
    d.index e == [i,j] && (e.keys.Pairwise (· < ·) : Bool)

def seams (d : Grid) : List (List Nat) :=
  d.lines.toList.filterMap fun (_,is) =>
    if is.length == 3 then some ((is.map d.owner).mergeSort (· ≤ ·)) else none

def matchesSeams (d : Grid) (s : Soup) :=
  decide (d.seams.Perm (s.seams.map (fun v => (labels v).mergeSort (· ≤ ·))))

end Grid

def check (w : Web) (p : Path) :=
  match construct w p with
  | none => false
  | some (g,s) =>
    let d := build g
    d.valid (Rays.tiles g.net) s && d.matchesSeams s

def allGrids := Rays.jobs.all fun z => z.2.all (check z.1)
end JFlat.Disk.Spherical.Radial
