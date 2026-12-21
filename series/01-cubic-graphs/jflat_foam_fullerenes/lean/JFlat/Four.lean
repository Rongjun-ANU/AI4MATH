/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Facets
import JFlat.Enlargement

/-! Second evaluation using the roots 1, w, w² in F4. Each nonzero
denominator for a two-color surface is the missing root. In exponents
modulo 3, -1/2 = 1. No GF64 vector or earlier map is used for the
pairings. We reuse the ordering and the indices of the sampled words. -/
namespace JFlat.Disk

/-- Encoding 0, 1, w, w² with w² = 1 + w. Addition is xor. -/
def prod4 (x y : Nat) : Nat :=
  if x == 0 || y == 0 then 0 else 1 + (x + y + 1) % 3

def root (i : Int) : Nat := 1 + (i % 3).toNat

structure Word where
  path : Path
  dots : List Nat
deriving Inhabited

def Word.deg (u : Word) : Int :=
  -2 + (u.path.countP fun z => z.r.length == 1) -
    (u.path.countP fun z => z.r.length == 2) + 2 * (u.dots.sum : Int)

def Word.value (u : Word) (c : Paint) : Nat :=
  if !accepts u.path c then 0 else
  let colors := ((u.path.flatMap dotLabels).map (hue c))
  let dotsExp := ((colors.zip u.dots).map (fun (i,d) => i*d)).sum
  root (euler u.path c 1 + 2 * euler u.path c 2 + (dotsExp : Int))

def decorated (w : Web) (b : Bool) : Array Word :=
  let ws := (paths w b).flatMap fun p =>
    (dots (p.countP fun z => z.r.length == 2)).map (Word.mk p)
  (ws.mergeSort fun u v => u.deg ≤ v.deg).toArray

/-- The numerator is a binary sum of dotted disks. A denominator is
permitted only for the corresponding integral extension. -/
structure Expression where
  terms : List Word
  divide : Bool
deriving Inhabited

def Expression.deg (r : Expression) : Int :=
  r.terms.head!.deg - (if r.divide then 6 else 0)

def Expression.value (r : Expression) (c : Paint) : Nat :=
  r.terms.foldl (fun v a => v ^^^ a.value c) 0

def Word.valid (w : Web) (b : Bool) (u : Word) : Bool :=
  checked w b u.path && activeCheck w u.path &&
    (JFlat.dots (u.path.countP fun z => z.r.length == 2)).contains u.dots

def Expression.valid (w : Web) (b : Bool) (r : Expression) : Bool :=
  !r.terms.isEmpty && r.terms.all fun t => t.deg == r.terms.head!.deg && t.valid w b

theorem valid_terms {w : Web} {b : Bool} {r : Expression}
    (h : r.valid w b = true) {u : Word} (hu : u ∈ r.terms) :
    Movie w b u.path ∧ u.dots ∈ dots (u.path.countP fun z => z.r.length == 2) ∧
    u.deg = r.terms.head!.deg := by
  have t := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ hu
  simp only [Word.valid, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at t
  exact ⟨sound t.2.1.1,t.2.2,t.1⟩

abbrev Sample := Array Expression

def choose (w : Web) (b : Bool) (n : Nat) (sample : Family) : Option Sample := do
  let ws := decorated w b
  guard (ws.size == sample.size)
  let keep := indep n (sample.map Col.y)
  guard (keep.size == n)
  let mut out := #[]
  for i in keep do
    guard (ws[i]!.deg == sample[i]!.deg)
    out := out.push (Expression.mk [ws[i]!] false)
  return out

/-- The ordered disk sample. The radical directions are binary sums of
the indicated columns before division. -/
def adapted (a : Sample) (divide : Bool) : Sample :=
  let line := [110,111,114,115,117,119,123,126,127].flatMap fun j => a[j]!.terms
  a.set! 127 ⟨line,divide⟩

/-- Middle foam interfaces in the original edge labels. For the two
smoothings we expand both merged strands before matching exteriors.
This comparison uses explicit color lists, without packing them. -/
def portsAt (legs : List Nat) (i : Nat) : List Nat :=
  match legs with
  | [a,b,c,d] =>
    if i == 2 then [min a b,min a b,min c d,min c d]
    else if i == 3 then [min a d,min b c,min b c,min a d]
    else legs
  | _ => []

def middleEuler (l : List Nat) (k : Nat) : Int :=
  let m := l.countP fun a => a != k
  if m == 0 then 0 else 1 - ((m/2 : Nat) : Int)

/-- Use a disk for every nonempty two-color middle section and remove
one interval for every pair of exterior ends. -/
def middle (i : Nat) (l : List Nat) : Option Nat := do
  let [a,b,c,d] := l | none
  let fits : Bool := match i with
    | 0 => a == c && b == d && a != b
    | 1 => a == b && c == d && a != c
    | 2 => a == b && b == c && c == d
    | 3 => a == d && b == c && a != b
    | _ => false
  guard fits
  guard ([0,1,2].all fun k => (l.countP fun x => x != k) % 2 == 0)
  guard (middleEuler l 0 + middleEuler l 1 + middleEuler l 2 == -shift[i]!)
  return root (middleEuler l 1 + 2 * middleEuler l 2)

structure Match where
  src : Nat
  dst : Nat
  factor : Nat
deriving Inhabited, DecidableEq

def transitions (a : Input) (j : Nat) : Option (Array Match) := do
  let k := (j+1)%4
  let legs := a.ports.toList
  guard (legs.length == 4 && legs.Nodup)
  let outer := (edges a.web[0]!).filter (fun e => e != a.mark && !legs.contains e)
  let keys := fun i => a.colors[i]!.map (fun c => (portsAt legs i ++ outer).map (hue c))
  let s := keys j
  let t := keys k
  guard (s.toList.Nodup && t.toList.Nodup && (s ++ t).all (fun l => l.all (· < 3)))
  let mut links := #[]
  for l in s, i in [:s.size] do
    let q := t.idxOf l
    if q < t.size then
      let m ← middle j (l.take 4)
      links := links.push ⟨i,q,m⟩
  return links

structure Column where
  degree : Int
  entries : Bits
  support : List (Nat × Nat)
deriving Inhabited, DecidableEq

def column (d : Int) (v : Bits) : Column :=
  ⟨d,v,v.toList.zipIdx.filterMap fun (a,i) => if a == 0 then none else some (i,a)⟩

def move (ts : Array Match) (n : Nat) (s : Int) (v : Column) : Column := Id.run do
  let mut out := zeros n
  for t in ts do
    out := out.set! t.dst (prod4 t.factor v.entries[t.src]!)
  return column (v.degree+s) out

def pairing (a b : Column) : Nat :=
  a.support.foldl (fun v t => v ^^^ prod4 t.2 b.entries[t.1]!) 0

/-- An evaluated family and its four adjoining saddle images. -/
structure Frame where
  input : Input
  links : Array (Array Match)
  words : Array Sample
  values : Array (Array Column)
  images : Array (Array Column)
deriving Inhabited

def frame (a : Input) (w : Array Sample) : Option Frame := do
  let mut vs := #[]
  let mut ms := #[]
  let mut ls := #[]
  for j in [:4] do
    guard (w[j]!.all (Expression.valid a.web[j]! (j == 0)))
    let ts ← transitions a j
    ls := ls.push ts
    let expected := if a.mark == 15 then cGenericCounts else wGeneric.arr
    guard (ts.size == expected[j]!)
    let v := w[j]!.map fun r => column r.deg (a.colors[j]!.map r.value)
    vs := vs.push v
    ms := ms.push (v.map (move ts a.colors[(j+1)%4]!.size shift[j]!))
  return ⟨a,ls,w,vs,ms⟩
where cGenericCounts : Bits := #[78,144,60,54]

def traced (a : Input) : Option (Array Sample) := do
  let mut w := #[]
  for j in [:4] do
    w := w.push (← choose a.web[j]! (j == 0) a.colors[j]!.size a.samples[j]!)
  return w

def cFrame : Option Frame := do
  let a ← makeInput c30 15
  frame a (← traced a)

def wFrames : Option (Frame × Frame × Frame) := do
  let a ← makeInput w4 4
  let w ← traced a
  let raw ← frame a (w.modify 0 (fun v => adapted v false))
  let small ← frame a (w.modify 0 dropRadical)
  let one ← frame a (w.modify 0 (fun v => adapted v true))
  return (raw,small,one)

end JFlat.Disk
