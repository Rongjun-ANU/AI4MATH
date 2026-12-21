/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.IndexCheck

/-! Restrict the original W4 matrices to degree one before specializing.
The four incoming columns have no lower terms. Test them against the
whole reduced Gram matrix. The small notebook list is not an input. -/
namespace JFlat.Disk.W4Index.Slice

def slot (j : Fin 20) : Fin 180 := ⟨108 + j.val, by omega⟩

def pick {m n : Nat} (f : Fin m → Fin n) (a : Bits) : Bits :=
  Array.ofFn fun i => bitsAt a (f i).val

def includeOne : Bits := Array.ofFn fun j : Fin 20 => unitBit (slot j).val

def incoming (z : WResult) : Bits :=
  (pick src4 z.unit.d[3]!).map fun v => (v >>> 108) % 2^20

def observed (z : WResult) : Bits :=
  let g := pick slot z.base[0]!
  (incoming z).map fun v => combine g v (List.finRange 20)

def weights (t : Frame) : Bool :=
  (List.finRange 180).all fun i =>
    let d := degree t 0 i
    (allowed (1 - d) == (d == 1)) &&
    ((d == 1) == decide (108 ≤ i.val ∧ i.val < 128))

def check (t : Frame) (z : WResult) : Bool :=
  let a := pick slot z.unit.d[0]!
  let b := pick slot z.raw[0]!
  let g := pick slot z.base[0]!
  let c := incoming z
  weights t &&
  rankOK 168 20 16 a && rankOK 168 20 15 b &&
  rankOK 180 20 19 g &&
  bitsAt g 19 == 0 && bitsAt b 19 == 0 &&
  checkProduct 20 4 includeOne c (bitsAt (pick src4 z.unit.d[3]!)) &&
  checkProduct 20 4 includeOne c (bitsAt (pick src4 z.raw[3]!)) &&
  prodZero 20 4 a c && prodZero 20 4 b c &&
  checkProduct 20 4 g c (bitsAt (observed z)) &&
  rankOK 180 4 4 (observed z)

/-- The degree-one output has only degree two and degree minus four rows.
The latter carry a factor of E and disappear in the special fiber. -/
def shifts (t : Frame) (z : WResult) : Bool :=
  (List.finRange 4).all (fun j => degree t 3 (src4 j) == 0) &&
  (List.finRange 20).all fun j => (List.finRange 168).all fun i =>
    let d := degree t 1 i
    let a := (bitsAt (pick slot z.unit.d[0]!) j.val).testBit i.val
    let b := (bitsAt (pick slot z.raw[0]!) j.val).testBit i.val
    (!a || (d == 2 || d == -4)) && (b == (a && d == 2))

def run (frames : Option (Frame × Frame × Frame)) (out : Option WResult) : Bool :=
  match frames, out with
  | some (t,_,_), some z => check t z && shifts t z
  | _,_ => false

theorem checked : run wFrames w4FromRotation = true := by native_decide

end JFlat.Disk.W4Index.Slice
