/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Hulls

/-! One integral polyhedron per marked web. An initial zip
subdivides four of its edges at the first quarter, preserving
the original endpoints. Every face center is an exact average. -/
namespace JFlat.Disk.Spherical.Fixed
open Rays

def mul (n : Int) (v : Vec) : Vec := (n*v.1,n*v.2.1,n*v.2.2)
def divide (v : Vec) (n : Int) : Vec := (v.1/n,v.2.1/n,v.2.2/n)
def diff (v w : Vec) := plus v (flip w)
def primitive (u : Vec) : Vec :=
  divide u (u.1.natAbs.gcd (u.2.1.natAbs.gcd u.2.2.natAbs) : Int)

def vertices (w : Web) : Table :=
  let h := homogeneous.getD (marked.findIdx fun a => a.1 == w) #[]
  let n := h.foldl (fun l x => l.lcm x.2) (1 : Nat)
  h.map fun (v,d) => mul (4*27720*((n/d : Nat):Int)) v

def ends (m : Mesh) (e : Nat) : Pair :=
  let d := m.label.toList.idxOf e
  (d/3,m.rev d/3)

def neighbor (m : Mesh) (i e : Nat) : Nat :=
  let (a,b) := ends m e
  if a == i then b else a

def table (w : Web) (m : Mesh) : Table := Id.run do
  let v := vertices w
  let mut a := v
  if w.length < m.web.length then
    for i in [:4] do
      let j := w.length+i
      let p := ray v (neighbor m j (46+i))
      let q := ray v (neighbor m j (m.web[j]!.2.1))
      a := a.push (divide (plus (mul 3 p) q) 4)
  for r in m.rims do
    let u := r.foldl (fun x d => plus x (ray a (d/3))) (0,0,0)
    a := a.push (divide u r.length)
  return a

structure Plane where
  v : Vec
  k : Int
deriving Inhabited, Repr

def plane (a : Table) (r : Ring) : Plane :=
  let x := ray a (r[0]!/3)
  let y := ray a (r[1]!/3)
  let z := ray a (r[2]!/3)
  let n := primitive (cross (diff y x) (diff z x))
  ⟨n,Rays.dot n x⟩

def planes (w : Web) : List Plane :=
  let a := vertices w
  ((mesh w).getD default).rims.map (plane a)

def supports (a : Table) (ps : List Plane) (ts : Web) :=
  ps.all (fun p => 0 < p.k && a.all fun v => Rays.dot p.v v ≤ p.k) &&
  ts.all fun t => ps.any fun p => (labels t).all fun i => Rays.dot p.v (ray a i) == p.k

def fits (w : Web) (m : Mesh) :=
  let a := table w m
  supports a (planes w) (tiles m) && valid a (tiles m)

def sources := Rays.jobs.flatMap fun (w,ps) => ps.map fun p => (w,Rays.input w p)

def allFixed := sources.eraseDups.all fun z =>
  match z.2.bind mesh with
  | some m => fits z.1 m
  | none => false

end JFlat.Disk.Spherical.Fixed
