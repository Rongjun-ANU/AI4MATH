/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Rims

/-! Check the ends of the triple lines and their boundary labels.
All coordinates and midpoint tests in these checks are integral. -/
namespace JFlat.Disk.Spherical.Fixed
open Rays Radial

def knots (w : Web) :=
  ((edges w).flatMap fun e => let z := endpoints w e; [z.1,z.2]).eraseDups

def tips (d : Grid) (n : Nat) :=
  (outer d n).flatMap fun i => (d.cell i).sides.filter fun u =>
    u.hi == n && (d.index u).length == 3

def tagOf (s : Soup) (i : Nat) :=
  ((s.top.find? (fun v => v.2 == i)).getD (0,0)).1

def taggedTriples (s : Soup) (ls : List (List Nat)) :=
  ls.filterMap fun l =>
    if l.all (fun i => s.top.contains (tagOf s i,i)) then
      some ((l.map (tagOf s)).mergeSort (· ≤ ·))
    else none

def traceTest (w : Web) (a : Table) (d : Grid) (s : Soup) (n : Nat) :=
  let xs := tips d n
  let ks := knots w
  let ys := xs.map (fun u => ray a u.keys.head!)
  let ls := d.seams
  let t := taggedTriples s ls
  xs.all (fun u => u.keys == [u.keys.head!]) &&
    ys.all ks.contains && ks.all ys.contains &&
    ls.all (fun l => l.all s.faces.contains) &&
    w.all (fun v => t.contains ((labels v).mergeSort (· ≤ ·))) &&
    (edges w).all fun e =>
      let z := endpoints w e
      ks.all fun v => mul 2 v != plus z.1 z.2

def borderTest (w : Web) (p : Path) :=
  match construct w p with
  | none => false
  | some (g,s) => traceTest w (table w g.net) (build g) s (g.floors.length+1)

def allBorders := jobs.all fun z => z.2.all (borderTest z.1)
end JFlat.Disk.Spherical.Fixed
