/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Four
import JFlat.C30
import JFlat.W4

namespace JFlat.Disk

def agreesBit (x y : Column) (b : Bool) : Bool :=
  let a := pairing x y
  a ≤ 1 && ((x.degree + y.degree == 0 && a == 1) == b)

def compareBlock (m n : Nat) (xs ys : Array Column) (a : Bits) : Bool :=
  xs.size == n && ys.size == m && a.size == n &&
  (List.finRange n).all fun j =>
    (List.finRange m).all fun i =>
      agreesBit xs[j.val]! ys[i.val]! ((bitsAt a j.val).testBit i.val)

def Frame.valid (t : Frame) (n : Quad) (s : Square) : Bool :=
  compareBlock n.a n.a t.values[0]! t.values[0]! s.g[0]! &&
  compareBlock n.b n.b t.values[1]! t.values[1]! s.g[1]! &&
  compareBlock n.c n.c t.values[2]! t.values[2]! s.g[2]! &&
  compareBlock n.d n.d t.values[3]! t.values[3]! s.g[3]! &&
  compareBlock n.b n.a t.images[0]! t.values[1]! s.p[0]! &&
  compareBlock n.c n.b t.images[1]! t.values[2]! s.p[1]! &&
  compareBlock n.d n.c t.images[2]! t.values[3]! s.p[2]! &&
  compareBlock n.a n.d t.images[3]! t.values[0]! s.p[3]!

def Frame.original (t : Frame) (j i : Nat) : Expression := t.words[j]![i]!
def Frame.v (t : Frame) (j i : Nat) : Column := t.values[j]![i]!
def Frame.u (t : Frame) (j i : Nat) : Column := t.images[j]![i]!
def Frame.observe (t : Frame) (j : Nat) (r : Expression) : Column :=
  column r.deg (t.input.colors[j]!.map r.value)
def Frame.saddle (t : Frame) (j : Nat) (c : Column) : Column :=
  move t.links[j]! t.input.colors[(j+1)%4]!.size shift[j]! c

/-- This check keeps the integral lift as an explicit additional input.
Every other selected expression consists of a single regular disk word. -/
def Frame.prepared (t : Frame) (j n : Nat) (lift : Bool) : Bool :=
  let g := t.input.web[j]!
  t.words[j]!.size == n && t.input.colors[j]! == enumerate g &&
  decide (transitions t.input j = some t.links[j]!) &&
  (List.finRange n).all fun i =>
    let r := t.original j i.val
    r.valid g (j == 0) &&
    (if r.divide then lift && j == 0 && i.val == 127 && r.deg == -5
     else r.terms.length == 1) &&
    decide (t.v j i.val = t.observe j r) &&
    decide (t.u j i.val = t.saddle j (t.v j i.val))

def Frame.source (t : Frame) (w : Web) (m : Nat) (n : Quad) (lift : Bool) : Bool :=
  t.input.mark == m && corners w m == some (t.input.web,t.input.ports) &&
  t.prepared 0 n.a lift && t.prepared 1 n.b false &&
  t.prepared 2 n.c false && t.prepared 3 n.d false

def cPass (f : Option Frame) (o : Option Square) : Bool :=
  match f, o with
  | some t, some s => t.source c30 15 cDims false && t.valid cDims s
  | _, _ => false

def src4 (i : Fin 4) : Fin 84 := ⟨40+i.val,by omega⟩

def probe4 (n : Nat) (hn : 60 ≤ n) (i : Fin 4) : Fin n :=
  ⟨if i.val < 2 then 51+i.val else 56+i.val, by split <;> omega⟩

/-- All and only the four displayed sources have degree zero. Check
their actual image pairings again, in both surviving lattices. -/
def minorCase (t : Frame) (a : Bits) : Bool :=
  (List.finRange 84).all (fun j =>
    ((t.v 3 j.val).degree == 0) == ((List.finRange 4).any fun k => src4 k == j)) &&
  (List.finRange 4).all fun j => (List.finRange 4).all fun i =>
    agreesBit (t.u 3 (src4 j).val)
      (t.v 0 (if i.val < 2 then 51+i.val else 56+i.val)) ((bitsAt a j.val).testBit i.val)

def wPass (fs : Option (Frame × Frame × Frame)) (o : Option WResult) : Bool :=
  match fs, o with
  | some (r,t,u), some z =>
    (compareBlock 180 180 r.values[0]! r.values[0]! z.base[0]! &&
     minorCase t z.minor && minorCase u z.minor) &&
    t.source w4 4 wSmall false && t.valid wSmall z.small &&
    u.source w4 4 wDims true && u.valid wDims z.one
  | _, _ => false

def passes : Bool := cPass cFrame c30FromRotation && wPass wFrames w4FromRotation

theorem four_replay : passes = true := by native_decide

end JFlat.Disk
