/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.CellRecords

/-! Exact ray coordinates for the common spherical mesh. Cone a
polygon from its own center. No numerical tolerance or embedding
theorem enters the tests. Relaxation only proposes coordinates. -/
namespace JFlat.Disk.Spherical.Rays

abbrev Vec := Int × Int × Int
abbrev Table := Array Vec
def cross (p q : Vec) : Vec :=
  (p.2.1*q.2.2-p.2.2*q.2.1,p.2.2*q.1-p.1*q.2.2,p.1*q.2.1-p.2.1*q.1)
def dot (p q : Vec) : Int := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2
def flip (p : Vec) : Vec := (-p.1,-p.2.1,-p.2.2)
def plus (p q : Vec) : Vec := (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
def ray (a : Table) (i : Nat) : Vec := a.getD i (0,0,0)
def crossAt (a : Table) (i j : Nat) := cross (ray a i) (ray a j)

def tiles (m : Mesh) : Web :=
  m.rims.zipIdx.flatMap fun (r,j) =>
    r.map fun d => (m.web.length+j,d/3,m.rev d/3)

def initial (m : Mesh) : Option (Table × List Nat) := do
  let some (r,j) := m.rims.zipIdx.find? (fun x => x.1.length == 5) | none
  let fence := r.map (·/3)
  let k := m.web.length + j
  let mut a := Array.replicate (m.web.length+m.rims.length) ((0,0,1) : Vec)
  a := a.set! k (0,0,-1)
  let coords : List (Int × Int) := [(0,10),(9,3),(6,-8),(-6,-8),(-9,3)]
  for (v,(x,y)) in fence.zip coords do
    a := a.set! v (1000000*x,1000000*y,1)
  return (a,k::fence)

def propose (m : Mesh) : Table := Id.run do
  let some (a,fixed) := initial m | return #[]
  let ts := tiles m
  let vs := (List.range a.size).filter fun i => !fixed.contains i
  let neighbors := vs.map fun i => (i,ts.filterMap fun t =>
    if i == t.1 then some t.2.1 else if i == t.2.1 then some t.2.2
    else if i == t.2.2 then some t.1 else none)
  let mut q := a
  for _ in [:240] do
    for (i,adj) in neighbors do
      let p := adj.foldl (fun s k => plus s (ray q k)) (0,0,0)
      q := q.set! i (p.1/adj.length,p.2.1/adj.length,1)
  return q

def faceNormals (a : Table) (v : Vertex) :=
  [crossAt a v.2.1 v.2.2,crossAt a v.2.2 v.1,crossAt a v.1 v.2.1]

def normal (a : Table) (t : Vertex) (i : Nat) : Vec :=
  if i == t.1 then crossAt a t.2.1 t.2.2
  else if i == t.2.1 then crossAt a t.2.2 t.1
  else crossAt a t.1 t.2.1

def independent (a : Table) (t : Vertex) :=
  distinct3 t.1 t.2.1 t.2.2 && (labels t).all fun i =>
    i < a.size && 0 < dot (normal a t i) (ray a i) &&
      (labels t).all fun j => i == j || dot (normal a t i) (ray a j) == 0

/-- A separating linear functional is positive on the first cone off
the common face and nonpositive on the second. -/
def separates (a : Table) (t u : Vertex) (n : Vec) :=
  (labels t).all (fun i => 0 ≤ dot n (ray a i) &&
    ((labels u).contains i || 0 < dot n (ray a i))) &&
  (labels u).all (fun i => dot n (ray a i) ≤ 0)

def trial (a : Table) (t u : Vertex) : Vec := Id.run do
  if t == u then return (0,0,0)
  let quick := faceNormals a t ++ (faceNormals a u).map flip
  for n in quick do
    if separates a t u n then return n
  let mut acc : Vec := (0,0,0)
  let mixed := (labels t).flatMap fun i => (labels u).map (crossAt a i)
  for n in quick ++ mixed ++ mixed.map flip do
    if (labels t).all (fun i => 0 ≤ dot n (ray a i)) &&
       (labels u).all (fun i => dot n (ray a i) ≤ 0) then
      acc := plus acc n
  return acc

def valid (a : Table) (ts : Web) :=
  ts.all (independent a) && ts.all fun t => ts.all fun u => separates a t u (trial a t u)

def cert (m : Mesh) := valid (propose m) (tiles m)

def input (w : Web) (p : Path) : Option Web := do
  let z::_ := p | none
  if z.r.length == 1 then zipMesh w z else some w

def jobs := marked.map (fun z => (z.1,paths z.1 z.2)) ++ extra
def sources := jobs.flatMap fun (w,ps) => ps.map (input w)

def allFans := sources.eraseDups.all fun x =>
  match x.bind mesh with
  | some m => cert m
  | none => false

end JFlat.Disk.Spherical.Rays
