/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Pairing
namespace JFlat

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving BEq, DecidableEq, Inhabited, Repr

def Quad.arr (q : Quad) : Bits := #[q.a,q.b,q.c,q.d]

structure Square where
  g : Maps
  p : Maps
  d : Maps
deriving Inhabited

def square (g p : Maps) : Square := ⟨g,p,solveCycle g p⟩

/-- The product and rank tests are verified against mathlib in Chain.lean. -/
def linkOK (a b c u v h : Nat) (A B : Bits) : Bool :=
  rankOK b a u A && rankOK c b v B && prodZero b a B A && decide (b = u+v+h)

def Square.ok (s : Square) (n r h : Quad) : Bool :=
  linkOK n.d n.a n.b r.d r.a h.a s.d[3]! s.d[0]! &&
  linkOK n.a n.b n.c r.a r.b h.b s.d[0]! s.d[1]! &&
  linkOK n.b n.c n.d r.b r.c h.c s.d[1]! s.d[2]! &&
  linkOK n.c n.d n.a r.c r.d h.d s.d[2]! s.d[3]!

def gramOK (a b : Nat) (g d p : Bits) : Bool :=
  rankOK b b b g && checkProduct b a g d (bitsAt p)

def Square.closedOK (s : Square) (n : Quad) : Bool :=
  s.d.size == 4 && s.g.size == 4 && s.p.size == 4 &&
  gramOK n.a n.b s.g[1]! s.d[0]! s.p[0]! &&
  gramOK n.b n.c s.g[2]! s.d[1]! s.p[1]! &&
  gramOK n.c n.d s.g[3]! s.d[2]! s.p[2]! &&
  gramOK n.d n.a s.g[0]! s.d[3]! s.p[3]!

abbrev Degrees := Array (Array Int)
def degreeMask (ds : Array Int) (a : Int) : Nat := Id.run do
  let mut m := 0
  for d in ds, i in [:ds.size] do
    if d == a then m := m ||| unitBit i
  return m

def blockAt (a : Bits) (ds : Array Int) (d : Int) : Bits :=
  (a.zip ds).filterMap fun (v,k) => if k == d then some v else none

def supported (a : Bits) (src tgt : Array Int) (s : Int) : Bool :=
  a.size == src.size && (a.zip src).all fun (v,d) =>
    v < unitBit tgt.size && (List.range tgt.size).all fun j =>
      !(v.testBit j) || (decide (d+s ≥ tgt[j]!) && (d+s-tgt[j]!) % 6 == 0)

def specialize (m : Bits) (src tgt : Array Int) (s : Int) : Bits :=
  (m.zip src).map fun (v,a) => v &&& degreeMask tgt (a+s)

/-- The grading of the basis determines the homogeneous monomial of
every nonzero entry over F₂[E]. Check admissibility before setting E=0. -/
def fiber (d : Degrees) (g p : Maps) : Option (Maps × Maps) := do
  let mut gram := #[]
  let mut rows := #[]
  for j in [:4] do
    let e := d[j]!
    let f := d[(j+1)%4]!
    guard (supported g[j]! e (e.map (-·)) 0 && supported p[j]! e (f.map (-·)) shift[j]!)
    gram := gram.push (specialize g[j]! e (e.map (-·)) 0)
    rows := rows.push (specialize p[j]! e (f.map (-·)) shift[j]!)
  return (gram,rows)

def degrees (v : Samples) : Degrees := v.map fun vs => vs.map Col.deg

def gradedOK (d : Degrees) (s : Square) (expected : Array (List Int)) : Bool := Id.run do
  for j in [:4] do
    let k := (j+3)%4
    let e := d[j]!
    let f := d[(j+1)%4]!
    if s.d[j]!.size != e.size then return false
    for v in s.d[j]!, a in e do
      if (v &&& degreeMask f (a+shift[j]!)) != v then return false
    let mut hs := []
    for a in e.toList.eraseDups.mergeSort (· ≤ ·) do
      let u := blockAt s.d[k]! d[k]! (a-shift[k]!)
      let v := blockAt s.d[j]! e a
      let i := (reduceCols e.size u).basis.size
      let o := (reduceCols f.size v).basis.size
      if !(rankOK e.size u.size i u && rankOK f.size v.size o v) || i+o > v.size then
        return false
      hs := hs ++ List.replicate (v.size-i-o) a
    if hs != expected[j]! then return false
  return true

def cDims : Quad := ⟨132,222,204,114⟩
def cRanks : Quad := ⟨78,142,58,54⟩
def cHom : Quad := ⟨0,2,4,2⟩
def wDims : Quad := ⟨180,168,72,84⟩
def wSmall : Quad := ⟨178,168,72,84⟩
def wRanks : Quad := ⟨107,60,12,71⟩
def wGeneric : Quad := ⟨108,60,12,72⟩
def wHom : Quad := ⟨0,1,0,1⟩
def acyclic : Quad := ⟨0,0,0,0⟩

def c30FromRotation : Option Square := do
  guard (markedOK && fieldOK)
  let src ← makeInput c30 15
  guard (src.ok cDims.arr #[377,16,14,8] #[4968,222,204,114] #[4464,176,142,87])
  let v := src.bases
  let d := degrees v
  let f ← buildForms src v
  guard (f.hits == #[78,144,60,54] && d.map (fun ds => ds.toList.sum) == #[0,0,0,0])
  let (g,p) ← fiber d f.unitGram f.unitPaired
  guard (g == f.gram && p == f.paired)
  let s := square g p
  guard (gradedOK d s #[[],[3,4],[-2,-1,0,1],[-4,-3]])
  return s

def c30Check (s : Option Square) : Bool :=
  match s with
  | none => false
  | some z => z.closedOK cDims && z.ok cDims cRanks cHom

end JFlat
