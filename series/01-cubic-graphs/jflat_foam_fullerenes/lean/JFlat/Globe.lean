/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Spherical

/-! Work in a fixed spherical cellulation. Walls persist over an
interval. At a surgery time the horizontal faces are actual unions
of the original mesh polygons, bounded by walks of mesh darts. -/
namespace JFlat.Disk.Spherical

def atoms (t : Tags) (k : Nat) := (List.range t.size).filter (fun e => t[e]! == k)
def live (t : Tags) := (List.range t.size).filter (fun e => t[e]! != 0)

def projected (m : Mesh) (t : Tags) (r : Ring) : Ring :=
  let tags := r.map fun d => t[m.id d]!
  (cyclicPairs tags).filterMap fun (i,j) => if i == j then none else some i

def tagOf (t : Tags) (v : Vertex) :=
  ((labels v).map fun e => t[e]!).filter (· != 0)

/-- Contract only bivalent subdivision sites. Branch sites retain order. -/
def collapse (m : Mesh) (t : Tags) : Option Web := do
  let mut out := []
  for v in m.web do
    match tagOf t v with
    | [] => continue
    | [a,b] => guard (a == b)
    | [a,b,c] =>
      guard (distinct3 a b c)
      out := (a,b,c) :: out
    | _ => none
  return out.reverse

structure Drawing where
  tags : Tags
  disks : List DiskTree
deriving Inhabited

def Drawing.ok (m : Mesh) (w : Web) (d : Drawing) : Bool :=
  let t := d.tags
  let darts := (List.range m.label.size).filter fun x => t[m.id x]! != 0
  let boundary := d.disks.flatMap fun a => projected m t a.rim
  t.size == 52 && ((d.disks.map DiskTree.rim).flatten.mergeSort (· ≤ ·) == darts) &&
    d.disks.all (fun a => m.simple a.rim && ((projected m t a.rim).Nodup : Bool)) &&
    match collapse m t with
    | none => false
    | some x => remove w x == some [] &&
      if w.isEmpty then circle m d.disks && ((live t).map (fun i => t[i]!)).eraseDups.length == 1
      else ((live t).map (fun i => t[i]!)).eraseDups.Perm (edges w) &&
        (edges w).all fun e => (boundary.count e == 2)

def idTags (w : Web) :=
  let es := edges w
  (Array.range 52).map fun i => if es.contains i then i else 0
def start (m : Mesh) (w : Web) (p : Path) : Option Drawing := do
  let d := m.rims.map DiskTree.leaf
  let z::_ := p | none
  let mut a := idTags w
  if z.r.length != 1 then return ⟨a,d⟩
  for (e,i) in z.x.zipIdx do a := a.set! (46+i) e
  let u ← eraseRun m d [50]
  return ⟨a,← eraseRun m u [51]⟩

def fuse (ids : Tags) (a b : Nat) : Tags :=
  let x := ids[a]!
  let y := ids[b]!
  ids.map fun z => if z == x || z == y then min x y else z

structure Floor where
  before : Tags
  after : Tags
  panels : List DiskTree
deriving Inhabited

def terminal (d : Drawing) : Floor := ⟨d.tags,Array.replicate 52 0,d.disks.take 1⟩

def zipper (m : Mesh) (t : Tags) (z : Patch) : Option (Drawing × Floor) := do
  let [e] := z.r | none
  let [a,d,b,c] := z.x | none
  let p := m.rims.map DiskTree.leaf
  let x ← p.find? (fun u => (u.rim.map m.id).Perm [e,46,47,50])
  let y ← p.find? (fun u => (u.rim.map m.id).Perm [e,48,49,51])
  let q ← eraseRun m p [e]
  let r ← eraseRun m q [46,48]
  let s ← eraseRun m r [47,49]
  let f := fuse (fuse (Array.range 52) a d) b c
  let tags := (Array.range 52).map fun i =>
    if i == 50 then f[a]! else if i == 51 then f[b]!
    else if i ≥ 46 || i == e then 0 else f[t[i]!]!
  return (⟨tags,s⟩,⟨t,tags,[x,y]⟩)

def surgery (m : Mesh) (u : Drawing) (z : Patch) : Option (Drawing × Floor) := do
  let t := u.tags
  if z.r.length == 1 then return ← zipper m t z
  let [face] := u.disks.filter (fun d => sameRing (projected m t d.rim) z.r) | none
  let ids := Array.range 52
  let (ns,lost) ← (match z.r,z.x with
    | [e,f],[a,b] => some ((fuse ids a b).set! e (min a b),[f])
    | [e,f,g],[a,_,c] => some ((ids.set! e a).set! f c,[g])
    | [e,f,g,h],[a,b,c,d] =>
      let j := fuse (fuse ids a b) c d
      some ((j.set! e j[a]!).set! g j[c]!,[f,h])
    | _,_ => none)
  let mut disks := u.disks
  for k in lost do disks ← eraseRun m disks (atoms t k)
  let tags := t.map fun i => if lost.contains i then 0 else ns[i]!
  return (⟨tags,disks⟩,⟨t,tags,[face]⟩)

def walk (m : Mesh) : Web → Drawing → Path → Option (List Floor)
  | _,_,[] => none
  | w,d,z::zs => do
    guard (d.ok m w)
    let (v,loose) ← descend w z
    let (s,h) ← surgery m d z
    if z.cap == 0 then
      guard loose.isEmpty
      return h :: (← walk m v s zs)
    guard (zs.isEmpty && v.isEmpty && loose == [z.cap] && s.ok m [] &&
      (live s.tags).all (fun i => s.tags[i]! == z.cap))
    return [h,terminal s]

structure Globe where
  net : Mesh
  floors : List Floor
deriving Inhabited

def render (w : Web) (p : Path) : Option Globe := do
  let m ← foundation w p
  guard m.verified
  let d ← start m w p
  let fs ← walk m w d p
  return ⟨m,fs⟩

end JFlat.Disk.Spherical
