/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PointCheck

/-! Reconstruct both rectangular pairing matrices on the dotted
disks. The packed vectors only suggest indices. The dot products,
basis and span checks use the individual cellular field entries. -/
namespace JFlat.Disk.Points.Block
open Matrix

def wordsAt (a : Input) (d : ℤ) :=
  (decorated a.web[0]! true).filter fun u => u.deg == d

structure Lists where
  neg : Fin 324 → Word
  pos : Fin 432 → Word

def lists (a : Input) : Lists :=
  let l := wordsAt a (-1)
  let r := wordsAt a 1
  ⟨fun i => l[i.val]!,fun j => r[j.val]!⟩

structure Pick where
  cols : Fin 30 → Fin 324
  rows : Fin 49 → Fin 432

def propose (a : Input) : Pick :=
  let want := fun d => indep 180 ((a.samples[0]!.filter fun u => u.deg == d).map Col.x)
  let l := want (-1)
  let r := want 1
  ⟨fun i => Fin.ofNat 324 l[i.val]!,fun j => Fin.ofNat 432 r[j.val]!⟩

def cut (s : Pick) (b : Bits) : Bits :=
  let r := Array.ofFn fun i => (s.rows i).val
  Array.ofFn fun j => selectRows r (bitsAt b (s.cols j).val)

def liftBits (m n : ℕ) (b : Bits) : M m n :=
  Matrix.of fun i j => if (bitsAt b j.val).testBit i.val then 1 else 0

/-- Indices in the selected block and in the complete degree lists,
respectively. All indices are zero-based. -/
def source : Fin 19 → Fin 30 := ![0,1,2,3,4,5,7,8,9,10,11,12,13,14,16,18,19,20,21]
def test : Fin 19 → Fin 49 := ![0,1,2,3,4,5,6,7,12,13,14,15,16,17,18,19,24,25,26]
def sourceIndex : Fin 19 → Fin 324 := ![0,1,2,3,4,5,7,9,10,11,12,13,15,16,18,21,22,23,24]
def testIndex : Fin 19 → Fin 432 := ![0,1,2,3,4,5,6,7,12,13,14,15,16,17,20,21,28,29,30]

def extract (s : Pick) (b : Bits) : Bits :=
  let r := Array.ofFn fun i => (s.rows (test i)).val
  Array.ofFn fun j => selectRows r (bitsAt b (s.cols (source j)).val)

def witness (s : Pick) (b : Bits) :=
  let k := extract s b
  ((List.finRange 19).all fun i => s.rows (test i) == testIndex i &&
    s.cols (source i) == sourceIndex i) &&
  rankOK 19 19 19 k &&
  equal ((liftBits 432 324 b).submatrix testIndex sourceIndex) (liftBits 19 19 k)

def spanning {n k : ℕ} (A : M 180 n) (p : Fin k → Fin n) : Bool :=
  let B := A.submatrix id p
  let L := matrix (proposal B)
  let C := matrix (tabulate (times L A))
  equal (times L B) 1 && equal (times B C) A

def compare (p : Point) (cs : Array Paint) (w : Lists) (b : Bits) (pivots : Option Pick) :=
  let A := matrix (tabulate (vectors cs p w.neg))
  let B := matrix (tabulate (vectors cs p w.pos))
  equal (times Bᵀ A) (liftBits 432 324 b) &&
    match pivots with
    | none => true
    | some s => spanning A s.cols && spanning B s.rows

def check (a : Input) (w : Lists) (b : Bits) (s : Pick) :=
  let v := a.web[0]!
  let ps := paths v true
  let cs := a.colors[0]!
  let r := cut s b
  (wordsAt a (-1)).size == 324 && (wordsAt a 1).size == 432 &&
    marked.contains (v,true) &&
    ((List.finRange 324).all fun i => valid v ps (w.neg i) && (w.neg i).deg == -1) &&
    ((List.finRange 432).all fun i => valid v ps (w.pos i) && (w.pos i).deg == 1) &&
    rankOK 49 30 19 r && witness s b &&
    equal ((liftBits 432 324 b).submatrix s.rows s.cols) (liftBits 49 30 r) &&
    compare x cs w b (some s) && compare y cs w b none

def run : Option (Frame × Frame × Frame) → Option WResult → Bool
  | some (t,_,_), some z => check t.input (lists t.input) z.block (propose t.input)
  | _, _ => false

theorem checked : run wFrames w4FromRotation = true := by native_decide

end JFlat.Disk.Points.Block
