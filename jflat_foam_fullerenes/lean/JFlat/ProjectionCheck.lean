/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Rims

/-! An integral viewpoint just outside a supporting plane. All edge
tests use the original unsplit endpoints of the marked web. -/
namespace JFlat.Disk.Spherical.Fixed
open Rays

def eye (w : Web) : Rays.Vec :=
  let r := ((mesh w).getD default).rims.headD []
  let a := vertices w
  let z := divide (r.foldl (fun s d => plus s (ray a (d/3))) (0,0,0)) r.length
  plus z (0,0,if 0 < (plane a r).v.2.2 then 1 else -1)

def behind (v : Rays.Vec) (p : Plane) : Bool := 0 < p.k && Rays.dot p.v v < p.k

def sees (v : Rays.Vec) (p : Plane) : Bool :=
  0 < p.k && p.v.2.2 != 0 && p.k < Rays.dot p.v v

def rests (e : Edge) (p : Plane) : Bool :=
  Rays.dot p.v e.1 == p.k && Rays.dot p.v e.2 == p.k

def sight (w : Web) (ps : List Plane) (v : Rays.Vec) :=
  ps.any (sees v) && (edges w).all fun e =>
    (ps.filter (behind v)).any (rests (endpoints w e))

def allViews := marked.all fun z => sight z.1 (planes z.1) (eye z.1)

theorem views_replay : allViews = true := by native_decide

end JFlat.Disk.Spherical.Fixed
