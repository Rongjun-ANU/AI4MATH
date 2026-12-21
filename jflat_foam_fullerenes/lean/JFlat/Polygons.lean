/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.CellRecords

/-! Recover the endpoints of every line in the incidence array.
Index a site by its time and its vertex in the fixed sphere mesh.
Horizontal lines are mesh edges. Vertical lines join successive sites
over the same vertex. Check the boundary cycle of every sheet. -/
namespace JFlat.Disk.Spherical
abbrev EdgeList := List Pair

def site (i v : Nat) := 64*i+v
def horizontal (m : Mesh) (i e : Nat) : Pair :=
  let a := m.label.toList.idxOf e
  (site i (a/3),site i (m.rev a/3))

structure Positions where
  tips : EdgeList
  vertices : List Nat
deriving Inhabited

def initialSites (m : Mesh) (t : Tags) : Positions :=
  ⟨(live t).map (horizontal m 0),m.web.zipIdx.filterMap fun (v,j) =>
    if (walls 0 t (labels v)).isEmpty then none else some (site 0 j)⟩

def positions (g : Globe) : Positions := Id.run do
  let m := g.net
  let mut a := initialSites m g.floors.head!.before
  for (l,i) in g.floors.zipIdx do
    let mut tips := a.tips
    let mut vs := a.vertices
    for (v,j) in m.web.zipIdx do
      let es := labels v
      let up := !(walls i l.before es).isEmpty
      let down := !(walls (i+1) l.after es).isEmpty
      if up then tips := (site i j,site (i+1) j)::tips
      if up || down then vs := site (i+1) j :: vs
    for e in edges m.web do
      if l.before[e]! != 0 || l.after[e]! != 0 then
        tips := horizontal m (i+1) e :: tips
    a := ⟨tips,vs⟩
  return a

def Positions.ends (d : Positions) (e : Nat) := d.tips[e]!

def nextEdge (i : Nat) (es : EdgeList) : Option (Nat × EdgeList) := do
  let [((x,y),k)] := es.zipIdx.filter (fun p => p.1.1 == i || p.1.2 == i) | none
  return (if x == i then y else x,es.eraseIdx k)

/-- Starting from any one side, the rest of the unoriented boundary
is a single simple return path. Parallel sides of a bigon are allowed. -/
def cycle (es : EdgeList) : Bool := Id.run do
  let (x,y)::rest := es | return false
  let mut u := y
  let mut seen := [x]
  let mut todo := rest
  for _ in [:rest.length] do
    if seen.contains u then return false
    let some (j,t) := nextEdge u todo | return false
    seen := u::seen
    u := j
    todo := t
  return u == x && todo.isEmpty && seen.length ≥ 2

def coherent (s : Soup) (d : Positions) : Bool := Id.run do
  if d.tips.length != s.lines.length || d.vertices.length != s.sites.length then return false
  if !decide d.vertices.Nodup then return false
  let mut around := Array.replicate (raw s).bound ([] : EdgeList)
  let mut stars := Array.replicate (raw s).bound ([] : List Nat)
  for (es,(i,j)) in s.lines.zip d.tips do
    if i == j || i ≥ stars.size || j ≥ stars.size || !decide es.Nodup then return false
    for e in es do
      if e ≥ around.size then return false
      around := around.modify e ((i,j)::·)
    stars := stars.modify i (es ++ ·)
    stars := stars.modify j (es ++ ·)
  for (i,ls) in d.vertices.zip s.sites do
    if i ≥ stars.size || !decide (stars[i]!.eraseDups.Perm ls) then return false
    stars := stars.set! i []
  return stars.all List.isEmpty && s.faces.all fun e => cycle around[e]!

def described (w : Web) (p : Path) :=
  match construct w p with
  | some (g,s) => coherent s (positions g)
  | none => false

def allPolygons : Bool :=
  marked.all (fun z => (paths z.1 z.2).all (described z.1)) &&
    extra.all (fun a => a.2.all (described a.1))

end JFlat.Disk.Spherical
