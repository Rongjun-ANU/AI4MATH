/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Globe

/-! Polygonal foam in the product of a fixed sphere mesh and an
interval. Rows are numbered from the top. A wall means one rectangle
over a mesh edge, a panel is a disk in a level sphere. All incidences
below are obtained from polygon boundaries, before any colors. -/
namespace JFlat.Disk.Spherical

abbrev Pair := Nat × Nat

def wall (i e : Nat) := 64*(i+1)+e
def panel (i k : Nat) := wall i (52+k)
def walls (i : Nat) (t : Tags) (es : List Nat) : List Nat :=
  es.filterMap fun e => if t[e]! == 0 then none else some (wall i e)

/-- The link at a site of an intermediate sphere has at most five
directions, three horizontal and two vertical. Suppress bivalent
directions without discarding closed components. -/
def contract (p : Nat) (ls : List Pair) : Option (List Pair) := do
  let (hit,rest) := ls.partition fun (a,b) => a == p || b == p
  let other := fun e : Pair => if e.1 == p then e.2 else e.1
  if hit.isEmpty || hit.length == 3 then return ls
  let [a,b] := hit | none
  let x := other a
  let y := other b
  if x == y then
    guard rest.isEmpty
    return [(x,x)]
  return (x,y)::rest

inductive Link where
  | regular | seam | tetra
deriving Inhabited, DecidableEq, BEq, Repr

def link (ls : List Pair) : Option Link := do
  let mut a := ls
  for p in [:5] do
    if let [(u,v)] := a then
      if u == v then return .regular
    a ← contract p a
  if let [(u,v)] := a then
    if u == v then return .regular
  let ns := a.flatMap (fun (x,y) => [x,y])
  guard (a.all fun (x,y) => x != y)
  let vs := ns.eraseDups
  guard (vs.all fun x => ns.count x == 3)
  if vs.length == 2 then return .seam
  guard (vs.length == 4 && (a.map fun (x,y) => (min x y,max x y)).Nodup)
  return .tetra

structure Soup where
  faces : List Nat
  lines : List (List Nat)
  sites : List (List Nat)
  top : List Pair
  marks : List Nat
  singular : Nat
deriving Inhabited

def base (m : Mesh) (t : Tags) : Soup :=
  let es := live t
  let verts := (m.web.map fun v => walls 0 t (labels v)).filter (!·.isEmpty)
  ⟨[],es.map (fun e => [wall 0 e]),verts,es.map (fun e => (t[e]!,wall 0 e)),[],0⟩

def germs (pole : Nat) (t : Tags) (vs : Ring) : List Pair :=
  vs.zipIdx.filterMap fun (e,k) => if t[e]! == 0 then none else some (pole,k)

/-- Crossing a floor, the link edge of a horizontal panel joins its
two boundary directions there. The two ends are distinct even for
a bigon. -/
def addFloor (m : Mesh) (i : Nat) (h : Floor) (a : Soup) : Option Soup := do
  let u := h.before
  let d := h.after
  let ps := h.panels.zipIdx.map fun (r,k) => (r.rim.map m.id,panel i k)
  guard (ps.length ≤ 2 && h.panels.all fun x => m.simple x.rim)
  let mut lines := a.lines
  let mut sites := a.sites
  let mut tetra := a.singular
  for v in m.web do
    let es := labels v
    let top := walls i u es
    let bot := walls (i+1) d es
    let mut g := germs 3 u es ++ germs 4 d es
    let mut met := top ++ bot
    for (r,k) in ps do
      let atSite := es.zipIdx.filterMap fun (e,j) => if r.contains e then some j else none
      if atSite.isEmpty then continue
      let [x,y] := atSite | none
      g := (x,y)::g
      met := k::met
    if !top.isEmpty then lines := top :: lines
    if met.isEmpty then continue
    let shape ← link g
    if shape == .tetra then tetra := tetra+1
    sites := met :: sites
  for e in edges m.web do
    let ps' := ps.filterMap fun (r,k) => if r.contains e then some k else none
    let meet := walls i u [e] ++ walls (i+1) d [e] ++ ps'
    if !meet.isEmpty then
      guard (meet.length == 2 || meet.length == 3)
      lines := meet :: lines
  let fs := walls i u (edges m.web) ++ ps.map Prod.snd
  return {a with faces := fs ++ a.faces, lines, sites, singular := tetra}

def populate (g : Globe) (p : Path) : Option Soup := do
  let m := g.net
  let h::_ := g.floors | none
  guard (g.floors.length == p.length+1)
  let mut a := base m h.before
  let mut cur := h.before
  let mut marks := []
  for (l,i) in g.floors.zipIdx do
    guard (l.before == cur)
    let old := a.singular
    a ← addFloor m i l a
    cur := l.after
    if i == p.length then
      guard (l.panels.length == 1 && (live cur).isEmpty && a.singular == old)
      marks := panel i 0 :: marks
    else
      let z := p[i]!
      guard (a.singular == old + (if z.r.length == 3 then 1 else 0))
      if z.r.length == 2 then
        let e::_ := atoms l.before z.r.head! | none
        marks := wall i e :: marks
  return {a with marks := marks.reverse}

def Soup.bonds (s : Soup) := s.lines.filterMap fun l => match l with
  | [a,b] => some (a,b)
  | _ => none

def Soup.seams (s : Soup) : Web := s.lines.filterMap fun l => match l with
  | [a,b,c] => some (a,b,c)
  | _ => none

end JFlat.Disk.Spherical
