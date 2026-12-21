/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Field

namespace JFlat

def shift : Array Int := #[1,1,2,1]

/-- The color sequence on all surviving half-edges determines the exterior.
Corner 1 has its two new vertices appended to the old exterior. -/
def exterior (ws : Array Web) (mark j : Nat) (c : Paint) : Nat := Id.run do
  let fixed := if j == 0 then ws[0]!.filter (fun v => !(labels v).contains mark)
               else ws[j]!.take (ws[0]!.length - 2)
  let mut z := 0
  for e in fixed.flatMap labels do z := 3*z + c[e]!
  return z

structure Hit where
  src : Nat
  dst : Nat
  x : Nat
  y : Nat
deriving Inhabited

def hits (ws : Array Web) (colors : Array (Array Paint)) (mark : Nat)
    (ports : Bits) (j : Nat) : Option (Array Hit) := do
  let k := (j+1)%4
  let src := colors[j]!
  let dst := colors[k]!
  let l := src.map (exterior ws mark j)
  let r := dst.map (exterior ws mark k)
  guard (l.toList.Nodup && r.toList.Nodup && l.size == src.size && r.size == dst.size)
  let mut matches' := #[]
  for i in [:l.size] do
    let z := r.idxOf l[i]!
    if z == r.size then continue
    let a := ports[0]!
    let b := ports[1]!
    let c := ports[2]!
    let d := ports[3]!
    let es := if j == 2 then #[min a b,min a b,min c d,min c d]
              else if j == 3 then #[min a d,min b c,min b c,min a d] else ports
    let pat := es.map fun e => src[i]![e]!
    let u := pat[0]!
    let v := pat[1]!
    let w := pat[2]!
    let t := pat[3]!
    guard (#[u == w && v == t && u != v, u == v && w == t && u != w,
        u == v && v == w && w == t, u == t && v == w && u != v][j]!)
    let h := (Array.range 3).map fun p =>
      let n := (pat.filter (· != p)).size
      if n == 0 then (0 : Int) else 1 - ((n/2 : Nat) : Int)
    guard (h.toList.sum == -shift[j]!)
    matches' := matches'.push ⟨i,z,weight ptX h #[] [],weight ptY h #[] []⟩
  return matches'

def image (a : Family) (trans : Array Hit) (s : Int) : Family :=
  a.map fun v => Id.run do
    let mut x := 0
    let mut y := 0
    for t in trans do
      x := x ||| (fmul (slot v.x t.src) t.x <<< (8*t.dst))
      y := y ||| (fmul (slot v.y t.src) t.y <<< (8*t.dst))
    return ⟨v.deg+s,x,y⟩

/-- Read E=1 over the cube roots of unity. Test all entries of degree at most
zero and all odd degrees at both field points. Only degree zero survives
at the origin. In the large (-1,+1) block every position has degree zero. -/
def pair (a b : Family) : Option (Bits × Bits) := do
  let mut generic := #[]
  let mut ordinary := #[]
  for v in a do
    let x := sparse v.x
    let y := sparse v.y
    let mut u := 0
    let mut w := 0
    for t in b, j in [:b.size] do
      let d := v.deg + t.deg
      let z := dot y t.y
      guard (z ≤ 1 && (z == 0 || (d ≥ 0 && d % 6 == 0)))
      if d ≤ 0 || d % 2 != 0 then guard (dot x t.x == z)
      if z == 1 then
        u := u ||| unitBit j
        if d == 0 then w := w ||| unitBit j
    generic := generic.push u
    ordinary := ordinary.push w
  return (generic,ordinary)

structure Input where
  samples : Samples
  web : Array Web
  colors : Array (Array Paint)
  ports : Bits
  mark : Nat
  npaths : Bits
  nsteps : Bits
deriving Inhabited

def makeInput (g : Web) (e : Nat) : Option Input := do
  let (ws,p) ← corners g e
  let cs := ws.map enumerate
  let mut a := #[]
  let mut count := #[]
  let mut steps := #[]
  for w in ws, j in [:4] do
    let pp := paths w (j == 0)
    let v ← evaluate pp cs[j]!
    count := count.push pp.length
    steps := steps.push (pp.map List.length).sum
    a := a.push v
  return ⟨a,ws,cs,p,e,count,steps⟩

def Input.bases (a : Input) : Samples := (Array.range 4).map fun j =>
  pick a.samples[j]! a.colors[j]!.size

def Input.ok (a : Input) (dims paths' lengths patches : Bits) : Bool :=
  a.colors.map Array.size == dims && a.npaths == paths' &&
    a.samples.map Array.size == lengths && a.nsteps == patches

structure Forms where
  gram : Maps
  paired : Maps
  unitGram : Maps
  unitPaired : Maps
  hits : Bits
deriving Inhabited

def buildForms (src : Input) (v : Samples) : Option Forms := do
  guard (v.map Array.size == src.colors.map Array.size)
  let mut b := #[]
  let mut p := #[]
  let mut g := #[]
  let mut t := #[]
  let mut sizes := #[]
  for j in [:4] do
    let tr ← hits src.web src.colors src.mark src.ports j
    let im := image v[j]! tr shift[j]!
    let (gg,bb) ← pair v[j]! v[j]!
    let (tt,pp) ← pair im v[(j+1)%4]!
    sizes := sizes.push tr.size
    b := b.push bb
    g := g.push gg
    t := t.push tt
    p := p.push pp
  return ⟨b,p,g,t,sizes⟩

def solveCycle (g p : Maps) : Maps := (Array.range 4).map fun j =>
  let target := g[(j+1)%4]!
  solveCols target.size target p[j]!

def equations (g d p : Maps) : Bool := (List.range 4).all fun j =>
  let t := g[(j+1)%4]!
  checkProduct t.size p[j]!.size t d[j]! (bitsAt p[j]!)

def quickRanks (g : Maps) : Bits := (Array.range 4).map fun j =>
  (reduceCols 224 g[j]!).basis.size

def testForms (g : Web) (m : Nat) : Option (Bits × Bits × Bits × Bits × Bits) := do
  let src ← makeInput g m
  let f ← buildForms src src.bases
  return (f.hits,quickRanks f.gram,quickRanks f.paired,quickRanks f.unitGram,quickRanks f.unitPaired)

end JFlat
