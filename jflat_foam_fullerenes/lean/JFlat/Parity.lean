/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Interfaces
import JFlat.Cells

/-! Derive one parity per two-color boundary by counting the cycles
after deleting the third color. Check every local movie used in a
frame against this single table, then check every middle interface. -/
namespace JFlat.Disk.Parity

def circles (w : Web) (c : Paint) (k : Nat) : Nat := Id.run do
  let mut rep := Array.range 46
  for v in w do
    let [a,b] := (labels v).filter (fun e => hue c e != k) | return 1000
    let x := rep[a]!
    let y := rep[b]!
    rep := rep.map fun z => if z == x then y else z
  let es := (edges w).filter (fun e => hue c e != k)
  return (es.map fun e => rep[e]!).eraseDups.length

abbrev Tag := Int × Int × Int
abbrev Table := Array Tag

def boundary (w : Web) (c : Paint) : Tag :=
  (circles w c 0,circles w c 1,circles w c 2)

def table (a : Input) (j : Nat) : Table :=
  a.colors[j]!.map (boundary a.web[j]!)

def aligns (u v : Tag) : Bool :=
  (u.1 - v.1) % 2 == 0 && (u.2.1 - v.2.1) % 2 == 0 && (u.2.2 - v.2.2) % 2 == 0

def faces (d : Array Int) : Tag := (d[0]!,d[1]!,d[2]!)

def pathAt (p : Path) (c : Paint) (v : Tag) : Bool :=
  let h := Cells.readCells p c
  h == sewn p c &&
    match h with
    | none => true
    | some (d,_) => d.size == 3 && aligns (faces d) v

def tested (a : Input) (j : Nat) (s : Table) (e : Expression) : Bool :=
  e.terms.all fun u =>
    u.valid a.web[j]! (j == 0) &&
    (List.finRange a.colors[j]!.size).all fun i =>
      pathAt u.path (a.colors[j]!)[i.val]! s[i.val]!

def delta (e : Interface.Link) (v : Tag) : Tag :=
  (middleEuler e.ends 0 + v.1,middleEuler e.ends 1 + v.2.1,middleEuler e.ends 2 + v.2.2)

def edge (a : Input) (j : Nat) (s t : Table) : Bool :=
  (Interface.interfaces a j).all fun e =>
    e.src < a.colors[j]!.size && e.dst < a.colors[(j+1)%4]!.size &&
    aligns (delta e s[e.src]!) t[e.dst]!

def side (t : Frame) (j : Nat) : Bool :=
  let s := table t.input j
  let d := table t.input ((j+1)%4)
  (s.all fun v => v.1 < 1000 && v.2.1 < 1000 && v.2.2 < 1000) &&
  (t.words[j]!.toList.all (tested t.input j s)) && edge t.input j s d

def squareOK (t : Frame) : Bool := (List.range 4).all (side t)

def probes (t : Frame) : Bool :=
  let s := table t.input 3
  let d := table t.input 0
  (List.finRange 4).all fun i =>
    tested t.input 3 s ⟨[Dart.src i],false⟩ &&
    tested t.input 0 d ⟨[Dart.test i],false⟩

def rawRows (t : Frame) : Bool :=
  t.words[0]!.size == 180 && (List.finRange 180).all fun i =>
    decide (t.v 0 i.val = t.observe 0 (t.original 0 i.val))

def verified : Bool :=
  (match cFrame with | some t => squareOK t | _ => false) &&
  (match wFrames with
   | some (r,t,u) => squareOK r && squareOK t && squareOK u && probes t && probes u && rawRows r
   | _ => false)

theorem parity_replay : verified = true := by native_decide

theorem c30_ok {t : Frame} (e : cFrame = some t) : squareOK t = true := by
  have h := (Bool.and_eq_true_iff.mp parity_replay).1
  rw [e] at h
  exact h

theorem w4_ok {r t u : Frame} (e : wFrames = some (r,t,u)) :
    squareOK r = true ∧ squareOK t = true ∧ squareOK u = true ∧
    probes t = true ∧ probes u = true := by
  have h := (Bool.and_eq_true_iff.mp parity_replay).2
  rw [e] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2⟩

theorem raw_ok {r t u : Frame} (e : wFrames = some (r,t,u)) : rawRows r = true := by
  have h := (Bool.and_eq_true_iff.mp parity_replay).2
  rw [e] at h
  exact (Bool.and_eq_true_iff.mp h).2

end JFlat.Disk.Parity
