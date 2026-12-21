/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Compare

/-! Test every pair of source and target colorings for equality along
the exterior, with both sides of each smoothing expanded. This construction
does not use the search for a first destination in transitions. -/
namespace JFlat.Disk.Interface

structure Link where
  src : Nat
  dst : Nat
  ends : List Nat
deriving Inhabited

def Link.exponent (e : Link) := middleEuler e.ends 1 + 2 * middleEuler e.ends 2
def Link.encode (e : Link) : Match := ⟨e.src,e.dst,root e.exponent⟩

def signatures (a : Input) (j : Nat) : List (List Nat × List Nat) :=
  let legs := a.ports.toList
  let outer := (edges a.web[0]!).filter fun e => e != a.mark && !legs.contains e
  a.colors[j]!.toList.map fun c => ((portsAt legs j).map (hue c),outer.map (hue c))

def interfaces (a : Input) (j : Nat) : List Link :=
  let src := (signatures a j).zipIdx
  let dst := (signatures a ((j+1)%4)).zipIdx
  src.flatMap fun x => dst.filterMap fun y =>
    if x.1 == y.1 then some ⟨x.2,y.2,x.1.1⟩ else none

def check (t : Frame) (j : Nat) : Bool :=
  let l := interfaces t.input j
  decide (t.links[j]!.toList = l.map Link.encode) &&
  decide (l.map Link.dst).Nodup && decide (l.map Link.src).Nodup &&
  l.all fun e => e.src < t.input.colors[j]!.size && e.dst < t.input.colors[(j+1)%4]!.size &&
    e.ends.length == 4 && middle j e.ends == some (root e.exponent)

def allFour (t : Frame) := check t 0 && check t 1 && check t 2 && check t 3

def verified : Bool :=
  (match cFrame with | some t => allFour t | _ => false) &&
  (match wFrames with | some (r,t,u) => allFour r && allFour t && allFour u | _ => false)

theorem interface_replay : verified = true := by native_decide

theorem c30 {t : Frame} (h : cFrame = some t) : allFour t = true := by
  have p := (Bool.and_eq_true_iff.mp interface_replay).1
  rw [h] at p
  exact p

theorem w4 {r t u : Frame} (h : wFrames = some (r,t,u)) :
    allFour r = true ∧ allFour t = true ∧ allFour u = true := by
  have p := (Bool.and_eq_true_iff.mp interface_replay).2
  rw [h] at p
  simp only [Bool.and_eq_true] at p
  exact ⟨p.1.1,p.1.2,p.2⟩

def step (v : Column) (b : Bits) (t : Match) := b.setIfInBounds t.dst (prod4 t.factor v.entries[t.src]!)
theorem move_eq (ts : Array Match) (n : Nat) (s : Int) (v : Column) :
    move ts n s v = column (v.degree+s) (ts.toList.foldl (step v) (zeros n)) := by
  simp only [move, ← Array.forIn_toList (xs:=ts), Array.set!_eq_setIfInBounds]
  generalize ts.toList = l
  generalize zeros n = z
  induction l generalizing z with
  | nil => rfl
  | cons t l ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (step v z t)

theorem step_size (v : Column) (l : List Match) (z : Bits) :
    (l.foldl (step v) z).size = z.size := by
  induction l generalizing z with
  | nil => rfl
  | cons x l ih => simp [ih,step]

end JFlat.Disk.Interface
