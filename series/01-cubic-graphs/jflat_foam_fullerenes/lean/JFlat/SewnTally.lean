/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnStar

/-! Count directly on the triangulated strip. A regular cell carries
    the class of its page. A singular cell has a boundary vertex whose
    three classes all occur at that cell, and consequently survives
    every single-color deletion. A multiset identity reconciles these
    counts with the exterior, the ports and the local tile at once. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film

abbrev Key := Nat × Nat
abbrev Tag := Option Key

def lists (a : Input) (j : Nat) :=
  [false,true].flatMap fun o =>
    (graph a j o).map fun v => (labels v).map fun i => key a j (o,i)

def witnessed (a : Input) (j : Nat) (tris : List (List Key)) (L : List Cell) :=
  let ks := L.map fun A => key a j A.owner
  !L.isEmpty && (sharp a j L || tris.any fun t => t.all ks.contains)

def markCell (a : Input) (j : Nat) (L : List Cell) : Tag :=
  if sharp a j L then some (key a j L.head!.owner) else none

def markPage (a : Input) (j : Nat) (s : Slot) : Tag := some (key a j s)

def pick (a : Input) (j i : Nat) : Slot :=
  let l := legs a j false
  match j with
  | 0 => if i < 4 then (false,l[i]!) else (i == 4,a.mark)
  | 1 => if i < 2 then (false,l[2*i]!) else (false,a.mark)
  | 2 => (false,l[0]!)
  | _ => if i < 2 then (false,l[i]!) else (true,a.mark)

def portSlots (a : Input) (j : Nat) := (legs a j false).map (Prod.mk false)
def outerSlots (a : Input) := (outside a).map (Prod.mk false)
def localSlots (a : Input) (j : Nat) := (Middle.tile j).pages.map (pick a j)

def verticesOf (S : List Cell) := (pool S).map (atVertex S)
def sidesOf (S : List Cell) := (bars S).map (atBar S)

def plusList (a : Input) (j : Nat) (S : List Cell) (vs : List (List Cell)) :=
  vs.map (markCell a j) ++ S.map (fun A => markPage a j A.owner) ++
    (outerSlots a).map (markPage a j) ++ (portSlots a j).map (markPage a j) ++
      List.replicate (Middle.tile j).ridges.length (none : Tag)

/-- A Tait coloring of a triod retains two pages. In a tetrahedral
    link it retains four. The ordinary disk need not be retained. -/
def localTags (a : Input) (j : Nat) :=
  if j = 2 then (localSlots a j).map (markPage a j)
  else List.replicate (if j = 0 then 4 else 2) (none : Tag)

def minusList (a : Input) (j : Nat) (es : List (List Cell)) :=
  es.map (markCell a j) ++ localTags a j ++
    List.replicate (a.web[0]!.length-2) (none : Tag) ++
    List.replicate (Middle.tile j).center.toNat (none : Tag)

def tallyOn (a : Input) (j : Nat) (S : List Cell) (vs es : List (List Cell)) :=
  let tris := lists a j
  let U := slots a j
  (legs a j false).length == 4 &&
    (localSlots a j ++ outerSlots a ++ portSlots a j).all U.contains &&
    (vs ++ es).all (witnessed a j tris) &&
    decide ((plusList a j S vs).Perm (minusList a j es))

def tally (a : Input) (j : Nat) :=
  let S := scene a j
  tallyOn a j S (verticesOf S) (sidesOf S)

def active (c : Slot → Nat) (k : Nat) (L : List Cell) := L.any fun A => c A.owner != k

def euler (S : List Cell) (c : Slot → Nat) (k : Nat) : Int :=
  (((verticesOf S).countP (active c k) : Nat) : Int) -
    ((sidesOf S).countP (active c k) : Nat) + (S.countP fun A => c A.owner != k : Nat)

def survives (f : Key → Nat) (k : Nat) : Tag → Bool
  | none => true
  | some x => f x != k

def covers (a : Input) (j : Nat) (f : Key → Nat) :=
  ∀ v ∈ lists a j, ∀ k, ∃ x ∈ v, f x ≠ k

end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn.Film
