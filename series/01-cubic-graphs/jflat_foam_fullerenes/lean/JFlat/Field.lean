/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Geometry

namespace JFlat

/-- F_2[z]/(z^6+z+1), represented in the basis 1,z,...,z^5. -/
def ztimes (a : Nat) : Nat :=
  if a < 32 then 2*a else (2*a) ^^^ 67

def expTab : Array Nat := Id.run do
  let mut t := #[1]
  for _ in [:62] do t := t.push (ztimes t.back!)
  return t

def logTab : Array Nat := Id.run do
  let mut t := Array.replicate 64 0
  for i in [:63] do t := t.set! expTab[i]! i
  return t

def fmul (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else expTab[(logTab[a]! + logTab[b]!) % 63]!

def finv (a : Nat) : Nat := expTab[(63 - logTab[a]!) % 63]!
def ptX : Array Nat := #[2,48,17]
def ptY : Array Nat := #[1,59,58]

def sym (p : Array Nat) : Vertex :=
  let a := p[0]!
  let b := p[1]!
  let c := p[2]!
  (a ^^^ b ^^^ c, fmul a b ^^^ fmul b c ^^^ fmul c a, fmul (fmul a b) c)

def fieldOK : Bool :=
  expTab.toList.eraseDups.length == 63 && !expTab.contains 0 &&
  ztimes expTab.back! == 1 && sym ptX == (35,37,11) && sym ptY == (0,0,1) &&
  (List.range 64).all fun i =>
    (List.range 64).all fun j =>
      (i == 0 || fmul i (finv i) == 1) && fmul i j < 64 &&
      fmul i (ztimes j) == ztimes (fmul i j) && fmul i (j ^^^ 1) == (fmul i j ^^^ i)

/-- One byte per coloring. The two spare bits prevent carries across slots.
All eight boundary sets have size at most 222. -/
def high : Nat := ((2^(8*224) - 1) / 255) <<< 6

def slot (v i : Nat) : Nat := (v >>> (8*i)) &&& 63

def zvec (v : Nat) : Nat :=
  let x := v <<< 1
  let carry := x &&& high
  (x ^^^ carry) ^^^ (carry >>> 6) ^^^ (carry >>> 5)

def scale (v a : Nat) : Nat := Id.run do
  let mut p := v
  let mut z := 0
  for i in [:6] do
    if a.testBit i then z := z ^^^ p
    p := zvec p
  return z

/-- Return original indices in stable order, retaining independent vectors. -/
def indep (n : Nat) (vs : Array Nat) : Array Nat := Id.run do
  let mut piv := zeros n
  let mut keep := #[]
  for h in [:vs.size] do
    let mut v := vs[h]!
    for _ in [:n] do
      if v == 0 then break
      let k := v.log2/8
      let a := slot v k
      if piv[k]! == 0 then
        piv := piv.set! k (scale v (finv a))
        keep := keep.push h
        break
      v := v ^^^ scale piv[k]! a
  return keep

def sparse (v : Nat) : List (Nat × Nat) := Id.run do
  let mut s := []
  let mut w := v
  for _ in [:224] do
    if w == 0 then break
    let i := w.log2/8
    let a := slot w i
    s := (i,a) :: s
    w := w ^^^ (a <<< (8*i))
  return s

def dot (s : List (Nat × Nat)) (v : Nat) : Nat :=
  s.foldl (fun a (i,x) => a ^^^ fmul x (slot v i)) 0

def fullGram (vs : Array Nat) : Array Nat := vs.map fun v => Id.run do
  let s := sparse v
  let mut z := 0
  for j in [:vs.size] do z := z ||| (dot s vs[j]! <<< (8*j))
  return z

structure Col where
  deg : Int
  x : Nat
  y : Nat
deriving Inhabited, Repr

abbrev Family := Array Col
abbrev Samples := Array Family
abbrev Maps := Array Bits

def pick (ws : Family) (n : Nat) : Family :=
  (indep n (ws.map Col.y)).map fun i => ws[i]!

/-- h[k] is the Euler increment for the surface omitting k.
The field point has 63 nonzero values, so square root is the 32nd power. -/
def weight (p : Array Nat) (h : Array Int) (slots : Array Nat) (ds : List Nat) : Nat := Id.run do
  let mut e : Int := 0
  for k in [:3] do
    let sum := p[(k+1)%3]! ^^^ p[(k+2)%3]!
    e := e - 32 * h[k]! * (logTab[sum]! : Int)
  for a in slots, d in ds do
    e := e + (d * logTab[p[a]!]! : Nat)
  return expTab[(e % 63).toNat]!

def signature (p : Path) (c : Paint) : Option (Array Int × Array Nat) := do
  let mut h : Array Int := #[0,0,0]
  let mut slots := #[]
  for z in p do
    let a := c[z.x[0]!]!
    match z.r with
    | [e] =>
      let b := c[z.x[2]!]!
      guard (a != b && a == c[z.x[1]!]! && b == c[z.x[3]!]! && c[e]! == 3-a-b)
      h := h.modify c[e]! (· - 1)
    | [e,_] =>
      guard (a == c[z.x[1]!]!)
      slots := slots.push c[e]!
      h := h.modify a (· + 1)
    | [_,_,_] => guard (distinct3 a c[z.x[1]!]! c[z.x[2]!]!)
    | [e,f,g,i] =>
      let b := c[z.x[2]!]!
      guard (a == c[z.x[1]!]! && b == c[z.x[3]!]! && c[f]! == c[i]!)
      if a == b then
        guard (c[e]! == c[g]!)
        h := (h.modify a (· + 1)).modify c[e]! (· - 1)
      else guard (distinct3 c[e]! c[f]! c[g]!)
    | _ => none
    if z.cap != 0 then
      let b := c[z.cap]!
      slots := slots.push b
      for k in [:3] do
        if k != b then h := h.modify k (· + 1)
  return (h,slots)

def dots : Nat → List (List Nat)
  | 0 => [[0],[1],[2]]
  | k+1 => [0,1].flatMap fun i => (dots k).map (i :: ·)

def evaluate (pp : List Path) (cs : Array Paint) : Option Family := do
  guard (cs.size ≤ 224)
  let mut words := #[]
  for p in pp do
    let big := p.countP fun z => z.r.length == 2
    let base := (-2 : Int) + (p.countP fun z => z.r.length == 1) - big
    let mut terms := #[]
    for c in cs, j in [:cs.size] do
      if let some (h,slots) := signature p c then
        guard (h.toList.sum == -base && slots.size == big+1)
        terms := terms.push (j,h,slots)
    for ds in dots big do
      let mut x := 0
      let mut y := 0
      for (j,h,slots) in terms do
        x := x ||| (weight ptX h slots ds <<< (8*j))
        y := y ||| (weight ptY h slots ds <<< (8*j))
      words := words.push (Col.mk (base + 2 * (ds.sum : Int)) x y)
  return (words.toList.mergeSort fun a b => a.deg ≤ b.deg).toArray

end JFlat
