/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Exhaust
import JFlat.Dart

/-! Page-by-page calculation of the two-color Euler characteristics.
A tile lists a disk for each page, before the seam identifications.
Repeated labels on distinct pages still count separately. -/
namespace JFlat.Disk.Cells

inductive Tile where
  | disk (a : Nat)
  | triod (a b e : Nat)
  | double (a e f g c : Nat)
  | tetra (a b c e f g : Nat)
deriving Inhabited, Repr

def Tile.pages : Tile → List Nat
  | .disk a => [a]
  | .triod a b e => [a,b,e]
  | .double a e f g c => [a,e,f,g,c]
  | .tetra a b c e f g => [a,b,c,e,f,g]

def Tile.ridges : Tile → Web
  | .disk _ => []
  | .triod a b e => [(a,b,e)]
  | .double a e f g c => [(a,e,f),(c,g,f)]
  | .tetra a b c e f g => [(g,a,e),(e,b,f),(f,c,g),(a,b,c)]

def Tile.center : Tile → Int
  | .tetra .. => 1
  | _ => 0

def Tile.chi (t : Tile) (c : Paint) (k : Nat) : Int :=
  ((t.pages.countP fun e => hue c e != k : Nat) : Int) - t.ridges.length + t.center

structure Cell where
  tile : Tile
  same : List (Nat × Nat)
  arcs : List Nat
  branch : Bool
  dots : List Nat
deriving Inhabited, Repr

/-- The lower Y of a triangle has an interval in each two-color slice.
The other lower edges are disjoint intervals with the specified colors. -/
def model (z : Patch) : Option Cell :=
  match z.r,z.x with
  | [e],[a,d,b,c] => some ⟨.triod a b e,[(a,d),(b,c)],[a,b],false,[]⟩
  | [e,f],[a,b] => some ⟨.triod e f a,[(a,b)],[a],false,[e]⟩
  | [e,f,g],[a,b,c] => some ⟨.tetra a b c e f g,[],[],true,[]⟩
  | [e,f,g,h],[a,b,c,d] => some ⟨.double a e f g c,[(a,b),(c,d),(f,h)],[a,c],false,[]⟩
  | _,_ => none

def Cell.fits (q : Cell) (c : Paint) : Bool :=
  (q.same.all fun e => hue c e.1 == hue c e.2) &&
  q.tile.ridges.all (proper c)

def Cell.change (q : Cell) (c : Paint) (k : Nat) : Int :=
  q.tile.chi c k - (if q.branch then 1 else
    ((q.arcs.countP fun e => hue c e != k : Nat) : Int))

def readCells (p : Path) (c : Paint) : Option (Array Int × Array Nat) := do
  let mut u := #[0,0,0]
  let mut tags := #[]
  for z in p do
    let q ← model z
    guard (q.fits c)
    for k in [:3] do
      u := u.modify k (· + q.change c k)
    tags := tags ++ (q.dots.map (hue c)).toArray
    if z.cap != 0 then
      for k in [:3] do
        u := u.modify k (· + (Tile.disk z.cap).chi c k)
      tags := tags.push (hue c z.cap)
  return (u,tags)

def agrees (w : Web) (p : Path) : Bool :=
  (p.all fun z => (model z).isSome) &&
  (enumerate w).toList.all fun c => readCells p c == sewn p c

def allModels : Bool :=
  (marked.all fun wb => (paths wb.1 wb.2).all (agrees wb.1)) &&
  [Dart.markedZip,Dart.firstProbe,Dart.secondProbe].all (agrees w4)

theorem cells_replay : allModels = true := by native_decide

theorem cell_formula {w : Web} {b : Bool} (hw : (w,b) ∈ marked)
    {p : Path} (hp : p ∈ paths w b) {c : Paint} (hc : c ∈ (enumerate w).toList) :
    (∀ z ∈ p, ∃ q, model z = some q) ∧ readCells p c = signature p c := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cells_replay).1 (w,b) hw
  have r : agrees w p = true := List.all_eq_true.mp h p hp
  simp only [agrees,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at r
  refine ⟨fun z hz => Option.isSome_iff_exists.mp (r.1 z hz),?_⟩
  have same : readCells p c = sewn p c := r.2 c hc
  exact same.trans (((all_supports hw hp).2.2 c hc).1)

theorem arbitrary_boundary {w : Web} {b : Bool} (hw : (w,b) ∈ marked)
    {f : Nat → Nat} (hf : Exhaust.Tait w f) :
    ∃ c ∈ (enumerate w).toList, (∀ e ∈ edges w, hue c e = f e) ∧
      ∀ p ∈ paths w b, readCells p c = signature p c ∧
      ((readCells p c).isSome = true ↔ ∃ g, Agrees w p c g ∧ ∀ h, Agrees w p c h → h = g) := by
  obtain ⟨c,hc,eq,ext⟩ := Exhaust.all_extensions hw _ hf
  refine ⟨c,hc,eq,fun p hp => ?_⟩
  have e := (cell_formula hw hp hc).2
  exact ⟨e,by rw [e]; exact ext p hp⟩

end JFlat.Disk.Cells
