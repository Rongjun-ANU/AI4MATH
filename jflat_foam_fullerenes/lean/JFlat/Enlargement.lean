/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Checks
namespace JFlat

def twoPointTest (a : Family) (coord : Col → Nat) (negDim : Nat) : Bool := Id.run do
  let basis := fun p : Col → Bool =>
    let v := (a.filter p).map coord
    (indep 180 v).map fun i => v[i]!
  let even := basis (fun v => v.deg % 2 == 0)
  let neg := basis (fun v => v.deg < 0 && v.deg % 2 == 1)
  let low := basis (fun v => v.deg == -3)
  let pos := basis (fun v => v.deg == 1)
  if even.size != 120 || (indep 120 (fullGram even)).size != 120 ||
      neg.size != negDim || low.size != 10 then return false
  for v in neg do
    let s := sparse v
    if !(even ++ neg).all (fun u => dot s u == 0) then return false
  for v in low do
    let s := sparse v
    if !pos.all (fun u => dot s u == 0) then return false
  return true

def fullBlock (a : Family) : Option Bits := do
  guard ((a.filter fun v => -6 ≤ v.deg && v.deg ≤ 6).size == 4242 &&
    (a.filter fun v => v.deg == 8).size == 6)
  guard (twoPointTest a Col.x 30 && twoPointTest a Col.y 29)
  let l := a.filter fun v => v.deg == -1
  let r := a.filter fun v => v.deg == 1
  guard (l.size == 324 && r.size == 432)
  let (u,t) ← pair l r
  guard (u == t)
  return t

def radicalBasis (v : Family) : Option Family := do
  let (_,g) ← pair v v
  let r := reduceCols 180 g
  guard (rankOK 180 180 178 g && r.relations.size == 2)
  let mut w := v
  for b in r.relations, i in [127,178] do
    let d := v[i]!.deg
    guard (b.log2 == i && d == (if i == 127 then 1 else 5) &&
      (b &&& degreeMask (v.map Col.deg) d) == b)
    let co := fun f : Col → Nat => combine (v.map f) b (List.finRange v.size)
    w := w.set! i ⟨d,co Col.x,co Col.y⟩
  return w

def dropRadical (a : Array α) : Array α :=
  (a.zipIdx).filterMap fun (v,i) => if i == 127 || i == 178 then none else some v

def selectRows (is : Array Nat) (v : Nat) : Nat := Id.run do
  let mut z := 0
  for j in is, k in [:is.size] do
    if v.testBit j then z := z ||| unitBit k
  return z

/-- Remove the two radical directions from the source and test spaces. -/
def pairedSquare (g p : Maps) : Option Square := do
  let a := g[0]!
  let b := p[0]!
  let c := p[3]!
  for i in [127,178] do
    guard (a[i]! == 0 && b[i]! == 0 && a.all (fun v => !v.testBit i) &&
      c.all (fun v => !v.testBit i))
  let project := selectRows (dropRadical (Array.range 180))
  let gb := g.set! 0 ((dropRadical a).map project)
  let pb := (p.set! 0 (dropRadical b)).set! 3 (c.map project)
  return square gb pb

def lower (d : Degrees) (i : Nat) : Degrees :=
  d.modify 0 fun v => v.modify i (· - 6)

def admissible (d : Degrees) (m : Maps) : Bool :=
  (List.range 4).all fun j => supported m[j]! d[j]! d[(j+1)%4]! shift[j]!

def specMaps (d : Degrees) (m : Maps) : Maps :=
  (Array.range 4).map fun j => specialize m[j]! d[j]! d[(j+1)%4]! shift[j]!

/-- Graded rank of the complement in a fixed degree class. -/
def prefixRank (v : Array Int) (a : Bits) (d : Int) : Nat :=
  let cols := (a.zip v).filterMap fun (c,i) =>
    if i ≤ d && (d-i)%6 == 0 then some c else none
  (reduceCols 224 cols).basis.size

def splitRow (v : Array Int) (a : Bits) (d : Int) : Nat × Nat :=
  let b := prefixRank v a d - prefixRank v a (d-6)
  (v.toList.count d - b,b)

def tableOne (d : Degrees) (m : Maps) : Bool := Id.run do
  let kernels : Maps := #[
    #[0,0,2,1,11,3,19,4,18,3,9,1,1], #[0,1,1,9,9,18,16,19,15,11,7,2,0],
    #[0,0,1,7,3,15,4,16,3,9,1,1,0], #[0,0,0,1,0,3,0,4,0,3,0,1,0]]
  let comps : Maps := #[
    #[1,0,9,9,18,16,19,16,11,7,2,0,0], #[0,1,7,3,15,4,16,3,9,1,1,0,0],
    #[0,1,0,3,0,4,0,3,0,1,0,0,0], #[0,2,1,11,3,19,4,18,3,9,1,1,0]]
  for j in [:4] do
    if !(d[j]!.all fun t => -6 ≤ t && t ≤ 6) then return false
    for i in [:13] do
      let b := (i : Int) - 6
      let (x,y) := splitRow d[j]! m[j]! b
      if x != kernels[j]![i]! || y != comps[j]![i]! then return false
      if j == 0 then
        let (k,c) := splitRow (lower d 127)[0]! m[0]! b
        let (l,t) := splitRow (lower d 178)[0]! m[0]! b
        if k != x || c + (if b == 1 then 1 else 0) != y + (if b == -5 then 1 else 0) ||
            t != y || l + (if b == 5 then 1 else 0) != x + (if b == -1 then 1 else 0)
            then return false
  return true

structure WResult where
  small : Square
  one : Square
  five : Square
  block : Bits
  minor : Bits
  raw : Maps
  base : Maps
  unit : Square
deriving Inhabited

def w4FromRotation : Option WResult := do
  guard (fieldOK && markedOK)
  let a ← makeInput w4 4
  guard (a.ok wDims.arr #[294,14,8,7] #[4248,168,72,84] #[3276,142,79,71])
  let full ← fullBlock a.samples[0]!
  let original := a.bases
  let v := original.set! 0 (← radicalBasis original[0]!)
  let d := degrees v
  guard (d.map (fun ds => ds.toList.sum) == #[6,0,0,0])
  let f ← buildForms a v
  guard (f.hits == wGeneric.arr)
  let generic := square f.unitGram f.unitPaired
  let m := generic.d
  guard (admissible d m && tableOne d m)
  let (g,p) ← fiber d f.unitGram f.unitPaired
  guard (g == f.gram && p == f.paired)
  let small ← pairedSquare g p
  guard (gradedOK (d.modify 0 dropRadical) small #[[],[-4],[],[4]])
  let raw := specMaps d m
  guard (equations g raw p)
  let one := blockAt m[0]! d[0]! 1
  let one0 := blockAt raw[0]! d[0]! 1
  guard (rankOK 168 20 16 one && rankOK 168 20 15 one0 && raw[0]![127]! == 0)
  let images := blockAt raw[3]! d[3]! 0
  guard (rankOK 180 4 4 images && rankOK 180 5 5 (images.push (unitBit 127)))
  guard (d[3]![81]! == 4 && raw[3]![81]! == unitBit 178)
  let minor := (blockAt p[3]! d[3]! 0).map (selectRows #[51,52,58,59])
  let mut sq := #[]
  for i in [127,178] do
    let e := lower d i
    guard (admissible e m)
    let (b,t) ← fiber e f.unitGram f.unitPaired
    sq := sq.push (Square.mk b t (specMaps e m))
  guard (gradedOK (lower d 127) sq[0]! #[[],[],[],[]])
  guard (gradedOK (lower d 178) sq[1]! #[[-1,1],[-4],[],[4]])
  guard (((lower d 127)[0]!.toList.count (-1)) == 19 &&
    ((lower d 178)[0]!.toList.count (-1)) == 20)
  return ⟨small,sq[0]!,sq[1]!,full,minor,raw,g,generic⟩

def w4OK (z : WResult) : Bool :=
  z.small.closedOK wSmall && z.small.ok wSmall wRanks wHom &&
  z.one.closedOK wDims && z.one.ok wDims wGeneric acyclic &&
  z.five.closedOK wDims && z.five.ok wDims wRanks ⟨2,1,0,1⟩ &&
  rankOK 432 324 19 z.block && rankOK 4 4 4 z.minor &&
  rankOK 180 180 178 z.base[0]! &&
  z.unit.closedOK wDims && z.unit.ok wDims wGeneric acyclic &&
  (Square.mk #[] #[] z.raw).ok wDims ⟨107,60,12,72⟩ ⟨1,1,0,0⟩

def w4Check : Option WResult → Bool
  | none => false
  | some z => w4OK z

end JFlat
