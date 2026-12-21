/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Cells

/-! A spherical polygon mesh. A dart on an outgoing edge at vertex u
has number 3*u+i. Face boundaries turn to the previous port on arrival.
Subdividing the four stubs of a zip permits both resolutions to use one
fixed mesh. Darts are occurrences, even on a two-vertex web. -/
namespace JFlat.Disk.Spherical

abbrev Ring := List Nat
abbrev Tags := Array Nat

structure Mesh where
  web : Web
  label : Array Nat
  twin : Array Nat
  rims : List Ring
deriving Inhabited, Repr

def prev (d : Nat) := 3*(d/3)+(d+2)%3
def Mesh.rev (m : Mesh) (d : Nat) := m.twin[d]!
def Mesh.id (m : Mesh) (d : Nat) := m.label[d]!
def Mesh.back (m : Mesh) (r : Ring) := r.reverse.map m.rev
def cyclicPairs (l : Ring) := l.zip (l.tail ++ l.take 1)
def Mesh.simple (m : Mesh) (r : Ring) : Bool :=
  2 ≤ r.length && (r.map (·/3)).Nodup && (r.map m.id).Nodup &&
  (cyclicPairs r).all fun (d,e) => d < m.label.size && m.rev d / 3 == e / 3

def mesh (w : Web) : Option Mesh := do
  guard (!w.isEmpty && w.all vertexOK)
  let ds := (w.flatMap labels).toArray
  let mut ends := Array.replicate 52 ([] : List Nat)
  for i in [:ds.size] do
    let e := ds[i]!
    guard (e < 52)
    ends := ends.modify e (i :: ·)
  let mut rev := Array.replicate ds.size 0
  for xs in ends do
    if xs.isEmpty then continue
    let [a,b] := xs | none
    guard (a/3 != b/3)
    rev := (rev.set! a b).set! b a
  let mut used := Array.replicate ds.size false
  let mut faces := []
  for i in [:ds.size] do
    if used[i]! then continue
    let mut j := i
    let mut f := []
    for _ in [:ds.size] do
      if used[j]! then break
      used := used.set! j true
      f := j :: f
      j := prev rev[j]!
    guard (j == i)
    faces := f.reverse :: faces
  return ⟨w,ds,rev,faces.reverse⟩

def sameRing (r s : Ring) : Bool :=
  let n := r.idxOf (s.headD 999)
  r.drop n ++ r.take n == s

/-- Split at the beginning of a cyclic run. -/
def splitRun (f : Nat → Bool) (r : Ring) : Ring × Ring :=
  let i := ((cyclicPairs r).findIdx fun (a,b) => !f a && f b) + 1
  let t := r.drop i ++ r.take i
  (t.takeWhile f,t.dropWhile f)

structure Glue where
  join : Ring
  left : Ring
  right : Ring
deriving Inhabited, Repr

def Glue.out (g : Glue) := g.left ++ g.right
def Glue.valid (m : Mesh) (a b : Ring) (g : Glue) : Bool :=
  !g.join.isEmpty && !g.left.isEmpty && !g.right.isEmpty &&
  m.simple a && m.simple b && m.simple g.out &&
  sameRing a (g.join ++ g.left) && sameRing b (m.back g.join ++ g.right) &&
  ((a.map (·/3)).filter fun i => (b.map (·/3)).contains i).length == g.join.length+1

def Mesh.merge (m : Mesh) (a b : Ring) : Option Glue := do
  let shared := fun i => b.contains (m.rev i)
  let (u,v) := splitRun shared a
  let (_,w) := splitRun (fun i => a.contains (m.rev i)) b
  let g := Glue.mk u v w
  guard (g.valid m a b)
  return g

/-- Positive certificates for a sphere obtained by joining two disks.
Every intermediate disk is built by gluing disks on a nonempty proper
path, including precisely its endpoints. -/
inductive DiskTree where
  | leaf (rim : Ring)
  | node (g : Glue) (a b : DiskTree)
deriving Inhabited
def DiskTree.rim : DiskTree → Ring
  | .leaf r => r
  | .node g .. => g.out
def DiskTree.leaves : DiskTree → List Ring
  | .leaf r => [r]
  | .node _ a b => a.leaves ++ b.leaves
def DiskTree.check (m : Mesh) : DiskTree → Bool
  | .leaf r => m.simple r
  | .node g a b => a.check m && b.check m && g.valid m a.rim b.rim

def shell (m : Mesh) : Nat → List DiskTree → Option (DiskTree × DiskTree)
  | 0,_ => none
  | _+1,[a,b] => some (a,b)
  | k+1,ts => do
    for (a,i) in ts.zipIdx do
      for (b,j) in ts.zipIdx do
        if i ≥ j then continue
        let some g := m.merge a.rim b.rim | continue
        return ← shell m k (.node g a b :: (ts.eraseIdx j).eraseIdx i)
    none

def Mesh.verified (m : Mesh) : Bool :=
  let order := List.range m.label.size
  m.label == (m.web.flatMap labels).toArray && m.twin.size == m.label.size &&
  m.rims.flatten.mergeSort (· ≤ ·) == order &&
  order.all (fun d => m.rev d < m.label.size && m.rev (m.rev d) == d &&
    m.rev d / 3 != d / 3 && m.id d == m.id (m.rev d)) &&
  m.rims.all (fun r => (cyclicPairs r).all fun (d,e) => prev (m.rev d) == e) &&
  match shell m m.rims.length (m.rims.map DiskTree.leaf) with
  | none => false
  | some (a,b) => a.check m && b.check m && sameRing a.rim (m.back b.rim) &&
    (a.leaves ++ b.leaves).Perm m.rims

def zipMesh (w : Web) (z : Patch) : Option Web := do
  let [e] := z.r | none
  let [a,d,b,c] := z.x | none
  let refine := fun v =>
    if cyclic (e,a,b) v then (e,46,48)
    else if cyclic (e,c,d) v then (e,49,47) else v
  return w.map refine ++ [(50,a,46),(47,d,50),(48,b,51),(51,c,49)]

def foundation (w : Web) (p : Path) : Option Mesh := do
  let z::_ := p | none
  if z.r.length == 1 then mesh (← zipMesh w z) else mesh w

def circle (m : Mesh) (ts : List DiskTree) :=
  match ts with
  | [a,b] => sameRing a.rim (m.back b.rim)
  | _ => false

/-- Cut out a full shared path of atoms. No other boundary contact
is allowed and the seams have opposite orientations. -/
def eraseRun (m : Mesh) (ts : List DiskTree) (es : Ring) : Option (List DiskTree) := do
  let e::_ := es | none
  let ([a,b],rest) := ts.partition (fun t => (t.rim.map m.id).contains e) | none
  let g ← m.merge a.rim b.rim
  guard ((g.join.map m.id).Perm es)
  return .node g a b :: rest

end JFlat.Disk.Spherical
