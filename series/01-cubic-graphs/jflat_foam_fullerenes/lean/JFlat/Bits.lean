/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import Std

namespace JFlat

/-- Column-major binary matrix. A column is a bit mask, bit 0 is the first row. -/
abbrev Bits := Array Nat

def unitBit (i : Nat) : Nat := 2^i

def combine (a : Bits) (v : Nat) : List (Fin n) → Nat
  | [] => 0
  | k :: ks => (if v.testBit k.val then a.getD k.val 0 else 0) ^^^ combine a v ks

def checkProduct (inner cols : Nat) (a b : Bits) (expected : Nat → Nat) : Bool :=
  let indices := List.finRange inner
  (List.finRange cols).all fun j =>
    combine a (b.getD j.val 0) indices == expected j.val

def zeros (n : Nat) : Bits := Array.replicate n 0
def bitsAt (a : Bits) (i : Nat) : Nat := a.getD i 0

/-- Elimination proposes witnesses. Their correctness is checked separately. -/
structure Reduction where
  basis : Bits
  lifts : Bits
  index : Bits
  relations : Bits
deriving Inhabited

def reduceCols (rows : Nat) (a : Bits) : Reduction := Id.run do
  let mut ls : Bits := #[]
  let mut ps : Bits := #[]
  let mut seen := Array.replicate rows a.size
  let mut rels := #[]
  for j in [:a.size] do
    let mut v := a[j]!
    let mut p := unitBit j
    for _ in [:rows] do
      if v == 0 then break
      let i := v.log2
      let s := seen.getD i a.size
      if s == a.size then
        seen := seen.setIfInBounds i ls.size
        ls := ls.push v
        ps := ps.push p
        break
      v := v ^^^ ls[s]!
      p := p ^^^ ps[s]!
    if v == 0 then rels := rels.push p
  return ⟨ls,ps,seen,rels⟩

def Reduction.coords (r : Reduction) (v : Nat) : Nat := Id.run do
  let mut w := v
  let mut z := 0
  for _ in [:r.index.size] do
    if w == 0 then break
    let i := w.log2
    let j := r.index.getD i r.basis.size
    if j < r.basis.size then
      w := w ^^^ r.basis[j]!
      z := z ^^^ unitBit j
    else
      w := w ^^^ unitBit i
  return z

def solveCols (n : Nat) (a b : Bits) : Bits :=
  let r := reduceCols n a
  let idx := List.finRange r.basis.size
  b.map fun v => combine r.lifts (r.coords v) idx

/-- L = A P, Q L = I and L B = A certify the precise rank. -/
def rankOK (rows cols rank : Nat) (a : Bits) : Bool :=
  let r := reduceCols rows a
  let q := (Array.range rows).map fun i => r.coords (unitBit i)
  let b := a.map r.coords
  a.size == cols && r.basis.size == rank &&
    checkProduct cols rank a r.lifts (bitsAt r.basis) &&
    checkProduct rows rank q r.basis unitBit &&
    checkProduct rank cols r.basis b (bitsAt a)

def prodZero (inner cols : Nat) (a b : Bits) : Bool :=
  checkProduct inner cols a b (fun _ => 0)

end JFlat
