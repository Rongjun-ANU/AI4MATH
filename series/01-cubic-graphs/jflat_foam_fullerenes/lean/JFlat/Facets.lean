/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Disk

namespace JFlat.Disk

/-- A sheet already meeting the top is labeled by its original edge.
Sewing continued ports identifies their sheets. A square also joins
the two transverse rim edges. The three arms of a triangle stay separate. -/
def joins (z : Patch) : List (Nat × Nat) :=
  match z.r, z.x with
  | [_], [a,b,c,d] => [(a,b),(c,d)]
  | [_,_], [a,b] => [(a,b)]
  | [_,f,_,h], [a,b,c,d] => [(a,b),(c,d),(f,h)]
  | _,_ => []

def seams (z : Patch) : Web :=
  match z.r, z.x with
  | [e], [a,_,b,_] => [(a,b,e)]
  | [e,f], [a,_] => [(a,e,f)]
  | [_,_,_], [a,b,c] => [(a,b,c)]
  | [e,f,g,_], [a,_,b,_] => [(a,e,f),(b,g,f)]
  | _,_ => []

def hue (c : Paint) (e : Nat) := c.getD e 3

def proper (c : Paint) (v : Vertex) : Bool :=
  permutations3.contains (hue c v.1,hue c v.2.1,hue c v.2.2)

def accepts (p : Path) (c : Paint) : Bool :=
  ((p.flatMap joins).all fun e => hue c e.1 == hue c e.2) &&
  (p.flatMap seams).all (proper c)

/-- The quotient of active labels only. There are no independently
colored interior generators in this disk model. -/
def Label (w : Web) := {i : Nat // i ∈ edges w}
def linked (w : Web) (p : Path) (a b : Label w) : Prop :=
  (a.val,b.val) ∈ p.flatMap joins
abbrev Facet (w : Web) (p : Path) := Quot (linked w p)
def Agrees (w : Web) (p : Path) (c : Paint) (f : Facet w p → Nat) : Prop :=
  (∀ i : Label w, f (Quot.mk _ i) = hue c i.val) ∧
  ∀ v ∈ p.flatMap seams, proper c v = true

def Active (w : Web) (p : Path) : Prop :=
  ∀ e ∈ p.flatMap joins, e.1 ∈ edges w ∧ e.2 ∈ edges w

/-- Existence is exactly the local test. Uniqueness uses the fact that
every facet in the presentation has a representative on the boundary. -/
theorem extension_iff {w : Web} {p : Path} {c : Paint} (act : Active w p) :
    accepts p c = true ↔ ∃ f, Agrees w p c f := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h,t⟩
    let g : Facet w p → Nat := Quot.lift (fun i : Label w => hue c i.val)
      (fun i j ij => h (i.val,j.val) ij)
    exact ⟨g,fun _ => rfl,t⟩
  · rintro ⟨f,h,t⟩
    refine ⟨?_,t⟩
    intro e he
    obtain ⟨a,b⟩ := act e he
    have q : Quot.mk (linked w p) ⟨e.1,a⟩ = Quot.mk (linked w p) ⟨e.2,b⟩ := Quot.sound he
    exact (h ⟨e.1,a⟩).symm.trans ((congrArg f q).trans (h ⟨e.2,b⟩))

theorem extension_unique {w : Web} {p : Path} {c : Paint} {f g : Facet w p → Nat}
    (hf : Agrees w p c f) (hg : Agrees w p c g) : f = g := by
  funext x
  exact Quot.inductionOn x fun i => (hf.1 i).trans (hg.1 i).symm

/-- The disk pages left over after a continued disk cancels its attaching
arc. A triangle has a disk minus one arc, giving zero. -/
def pages (z : Patch) : List Nat × Int :=
  match z.r with
  | [e] => ([e],1)
  | [e,f] => ([e,f],1)
  | [e,f,g,_] => ([e,g,f],2)
  | _ => ([],0)

def capLabels (z : Patch) := if z.cap == 0 then [] else [z.cap]

def dotLabels (z : Patch) :=
  (match z.r with | [e,_] => [e] | _ => []) ++ capLabels z

def euler (p : Path) (c : Paint) (k : Nat) : Int :=
  p.foldl (fun h z =>
    let (s,n) := pages z
    h + (((s ++ capLabels z).countP fun e => hue c e != k : Nat) : Int) - n) 0

def sewn (p : Path) (c : Paint) : Option (Array Int × Array Nat) :=
  if accepts p c then
    some (#[euler p c 0, euler p c 1, euler p c 2], ((p.flatMap dotLabels).map (hue c)).toArray)
  else none

def activeCheck (w : Web) (p : Path) : Bool :=
  let es := edges w
  (p.flatMap joins).all (fun e => es.contains e.1 && es.contains e.2) &&
    p.all fun z => (z.r ++ z.x ++ capLabels z).all es.contains

def auditPath (w : Web) (b : Bool) (cs : List Paint) (p : Path) : Bool :=
  checked w b p && activeCheck w p &&
    cs.all (fun c => sewn p c == signature p c)

def Supports (w : Web) (b : Bool) (cs : List Paint) (p : Path) : Prop :=
  Movie w b p ∧ Active w p ∧
  ∀ c ∈ cs, sewn p c = signature p c ∧
    ((signature p c).isSome = true ↔ ∃ f, Agrees w p c f)

theorem audit_sound {w : Web} {b : Bool} {cs : List Paint} {p : Path}
    (h : auditPath w b cs p = true) : Supports w b cs p := by
  simp only [auditPath, activeCheck, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, beq_iff_eq] at h
  have a : Active w p := h.1.2.1
  refine ⟨sound h.1.1,a,?_⟩
  intro c hc
  have e := h.2 c hc
  refine ⟨e,?_⟩
  rw [← e, ← extension_iff a]
  unfold sewn
  split <;> simp_all


def cornersOf (w : Web) (m : Nat) : List (Web × Bool) :=
  match corners w m with
  | none => []
  | some (ws,_) => ws.toList.zipIdx.map fun (v,i) => (v,i == 0)

def marked : List (Web × Bool) := cornersOf c30 15 ++ cornersOf w4 4

def webCheck (w : Web) (b : Bool) : Bool :=
  let cs := (enumerate w).toList
  cs.Nodup && cs.all (fun c => w.all (proper c)) &&
    (paths w b).all (auditPath w b cs)

def census : List (Nat × Nat × Nat) :=
  marked.map fun (w,b) =>
    let ps := paths w b
    (ps.length,(enumerate w).size,(ps.map List.length).sum)

def allChecked : Bool :=
  census == [(377,132,4464),(16,222,176),(14,204,142),(8,114,87),
             (294,180,3276),(14,168,142),(8,72,79),(7,84,71)] &&
    marked.all fun z => webCheck z.1 z.2

theorem disk_replay : allChecked = true := by native_decide

theorem all_supports {w : Web} {b : Bool} (hw : (w,b) ∈ marked)
    {p : Path} (hp : p ∈ paths w b) : Supports w b (enumerate w).toList p := by
  have k := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp disk_replay).2) (w,b) hw
  exact audit_sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp k).2 _ hp)

theorem marked_realization {R : Web → Path → Prop} (laws : Collars R)
    {w : Web} {b : Bool} (hw : (w,b) ∈ marked) {p : Path} (hp : p ∈ paths w b) :
    R w p ∧ p.countP (fun z => z.cap != 0) = 1 :=
  ⟨realize (all_supports hw hp).1 laws, one_circle (all_supports hw hp).1⟩

theorem marked_coloring {w : Web} {b : Bool} (hw : (w,b) ∈ marked)
    {p : Path} (hp : p ∈ paths w b) {c : Paint} (hc : c ∈ (enumerate w).toList) :
    (signature p c).isSome = true ↔
      ∃ f, Agrees w p c f ∧ ∀ g, Agrees w p c g → g = f := by
  rw [((all_supports hw hp).2.2 c hc).2]
  exact ⟨fun ⟨f,h⟩ => ⟨f,h,fun _ hg => extension_unique hg h⟩,
    fun ⟨f,h,_⟩ => ⟨f,h⟩⟩

end JFlat.Disk
