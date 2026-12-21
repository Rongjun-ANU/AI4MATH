/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Compare

/-! Cross-check the unfiltered sums in the four-element field against
the E = 1 binary matrices. At a unit entry, polynomiality requires an
integral nonnegative power. All data refer to the undivided frame. -/
namespace JFlat.Disk.W4Index

def degree (t : Frame) (j : Nat) {n : Nat} (i : Fin n) := (t.v j i.val).degree

def allowed (d : Int) : Bool := decide (0 ≤ d ∧ d % 6 = 0)

def unitCheck (t : Frame) (j n : Nat) (s : Int) (g : Bits) :=
  t.words[j]!.size == n && g.size == n &&
  ((List.finRange n).map (degree t j)).sum == s &&
  (List.finRange n).all fun k =>
    !(t.original j k.val).divide &&
    (List.finRange n).all fun i =>
      let b := (bitsAt g k.val).testBit i.val
      pairing (t.v j k.val) (t.v j i.val) == (if b then 1 else 0) &&
        (b == false || allowed (degree t j i + degree t j k))

def first : Fin 180 := ⟨127, by decide⟩
def last : Fin 180 := ⟨178, by decide⟩

def nullColumn (t : Frame) (g : Bits) (k : Fin 180) :=
  (List.finRange 180).all fun i =>
    !((bitsAt g k.val).testBit i.val) || degree t 0 i + degree t 0 k != 0

def minusOne (t : Frame) :=
  (List.finRange 180).filter fun i => degree t 0 i == -1

def check (t : Frame) (z : WResult) :=
  unitCheck t 0 180 6 z.unit.g[0]! && unitCheck t 1 168 0 z.unit.g[1]! &&
  unitCheck t 2 72 0 z.unit.g[2]! && unitCheck t 3 84 0 z.unit.g[3]! &&
  nullColumn t z.unit.g[0]! first && nullColumn t z.unit.g[0]! last &&
  degree t 0 first == 1 && degree t 0 last == 5 && (minusOne t).length == 19

/-- Retain every patch and dot when comparing the two numerators. -/
def encode (u : Word) := (u.path.map fun p => (p.r,p.x,p.cap), u.dots)

def sameNumerator (t u : Frame) :=
  t.input.colors[0]! == u.input.colors[0]! &&
  (t.original 0 first.val).terms.map encode == (u.original 0 first.val).terms.map encode

def run (frames : Option (Frame × Frame × Frame)) (out : Option WResult) : Bool :=
  match frames, out with
  | some (t,_,u), some z => check t z && sameNumerator t u
  | _,_ => false

theorem checked : run wFrames w4FromRotation = true := by native_decide

end JFlat.Disk.W4Index
