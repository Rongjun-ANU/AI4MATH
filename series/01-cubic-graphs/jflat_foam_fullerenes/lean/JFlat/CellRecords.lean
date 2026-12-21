/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.FacetMap

/-! Ordinary polygon incidence counts. The wall and panel counts at
every level include the boundary. A cell of the restricted surface
survives when at least one incident sheet survives. -/
namespace JFlat.Disk.Spherical

abbrev Reading := Option (Array Int × Array Nat)
def keep (col : Nat → Nat) (k : Nat) (xs : List Nat) :=
  xs.any fun i => col i != k

def chi (s : Soup) (col : Nat → Nat) (k : Nat) : Int :=
  ((s.sites.countP (keep col k) : Nat) : Int) -
  ((s.lines.countP (keep col k) : Nat) : Int) +
  ((s.faces.countP (fun i => col i != k) : Nat) : Int)

def tricolor (col : Nat → Nat) (v : Vertex) :=
  permutations3.contains (col v.1,col v.2.1,col v.2.2)

def measure (s : Soup) (col : Nat → Nat) : Reading :=
  if s.seams.all (tricolor col) then
    some (#[chi s col 0,chi s col 1,chi s col 2],(s.marks.map col).toArray)
  else none

def shade (s : Soup) (c : Paint) : Nat → Nat :=
  let a := forest (raw s).bound s.bonds
  fun i => hue c (root a i - 64)

def restricts (s : Soup) (c : Paint) (col : Nat → Nat) : Bool :=
  s.top.all fun e => col e.2 == hue c e.1

def scan (s : Soup) (c : Paint) (col : Nat → Nat) : Reading :=
  if restricts s c col then measure s col else none

def read (s : Soup) (c : Paint) := scan s c (shade s c)

def active (s : Soup) :=
  let g := raw s
  let set := s.faces.foldl (fun t i => t.setIfInBounds i true) (Array.replicate g.bound false)
  let ok := fun i => set.getD i false
  (s.lines.all (fun l => l.all ok)) && (s.sites.all (fun l => l.all ok)) &&
    s.marks.all ok && s.seams.all (fun t => (labels t).all ok)

def verify (w : Web) (p : Path) (cs : List Paint) (s : Soup) : Bool :=
  compare w p s && active s &&
  let a := forest (raw s).bound s.bonds
  cs.all fun c => scan s c (fun i => hue c (root a i - 64)) == sewn p c

def construct (w : Web) (p : Path) : Option (Globe × Soup) := do
  let g ← render w p
  let s ← populate g p
  return (g,s)

def allWords (w : Web) (ps : List Path) : Bool :=
  let cs := (enumerate w).toList
  ps.all fun p =>
    match construct w p with
    | none => false
    | some (_,s) => verify w p cs s

def extra : List (Web × List Path) :=
  [(w4,[Dart.markedZip,Dart.firstProbe,Dart.secondProbe])] ++
    match corners w4 4 with
    | some (ws,_) => [(ws[3]!,[Dart.markedZip.tail])]
    | none => []

def allGlobe : Bool :=
  marked.all (fun z => allWords z.1 (paths z.1 z.2)) &&
    extra.length == 2 && extra.all (fun z => allWords z.1 z.2)

end JFlat.Disk.Spherical
