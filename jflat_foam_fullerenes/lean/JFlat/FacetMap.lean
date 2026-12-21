/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Components

/-! No boundary identification is put in the sheet graph. Its only
edges are the two-page lines in the constructed polygon complex. Test
the restriction and extension maps against that graph independently. -/
namespace JFlat.Disk.Spherical

def raw (s : Soup) : Graph :=
  ⟨s.faces,s.bonds,s.faces.foldl max 0 + 1⟩
def words (w : Web) (p : Path) : Graph :=
  ⟨edges w,p.flatMap joins,46⟩

def along (s : Soup) (i : Nat) := (raw s).name i - 64
abbrev Sheet (s : Soup) := (raw s).Site
abbrev Region (s : Soup) := (raw s).Component

def compare (w : Web) (p : Path) (s : Soup) : Bool :=
  let a := raw s
  let b := words w p
  let x := forest a.bound a.bonds
  let y := forest b.bound b.bonds
  let es := edges w
  a.valid && b.valid && s.faces.Nodup &&
  es.all (fun e => s.faces.contains (wall 0 e) && s.top.contains (e,wall 0 e) &&
    root x (wall 0 e) == wall 0 (root y e)) &&
  s.top.all (fun (e,i) => es.contains e && s.faces.contains i && root x i == root x (wall 0 e)) &&
  s.faces.all (fun i =>
    let e := root x i - 64
    es.contains e && root x (wall 0 e) == root x i)

structure Matched (w : Web) (p : Path) (s : Soup) : Prop where
  physical : (raw s).certified
  formal : (words w p).certified
  lift : ∀ e ∈ edges w, wall 0 e ∈ s.faces ∧ (e,wall 0 e) ∈ s.top ∧
    (raw s).name (wall 0 e) = wall 0 ((words w p).name e)
  extra : ∀ v ∈ s.top, v.1 ∈ edges w ∧ v.2 ∈ s.faces ∧
    (raw s).name v.2 = (raw s).name (wall 0 v.1)
  reach : ∀ i ∈ s.faces, along s i ∈ edges w ∧ (raw s).name (wall 0 (along s i)) = (raw s).name i

variable {w : Web} {p : Path} {s : Soup}

theorem match_of_check (h : compare w p s = true) : Matched w p s := by
  simp only [compare,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,_⟩,l⟩,t⟩,r⟩ := h
  exact ⟨Graph.sound a,Graph.sound b,
    fun i hi => ⟨(l i hi).1.1,(l i hi).1.2,(l i hi).2⟩,
    fun i hi => ⟨(t i hi).1.1,(t i hi).1.2,(t i hi).2⟩,r⟩

namespace Matched
variable (d : Matched w p s)

def pick (d : Matched w p s) (x : Label w) : Sheet s := ⟨wall 0 x.val,(d.lift _ x.property).1⟩
def label (d : Matched w p s) (x : Sheet s) : Label w := ⟨along s x.val,(d.reach _ x.property).1⟩

def place (d : Matched w p s) : Facet w p → Region s :=
  Quot.lift (fun x => Quot.mk _ (d.pick x)) (by
    intro x y e
    apply Graph.connected d.physical
    change (raw s).name (wall 0 x.val) = (raw s).name (wall 0 y.val)
    rw [(d.lift _ x.property).2.2,(d.lift _ y.property).2.2,
        (d.formal (x.val,y.val) e).2.2])

def read (d : Matched w p s) : Region s → Facet w p :=
  Quot.lift (fun x => Quot.mk _ (d.label x)) (by
    intro x y e
    have h : d.label x = d.label y := Subtype.ext (congrArg (· - 64)
      (Graph.constant d.physical x y e))
    rw [h])

theorem left (x : Facet w p) : d.read (d.place x) = x := by
  induction x using Quot.inductionOn with
  | _ a =>
    change Quot.mk (words w p).related (d.label (d.pick a)) = Quot.mk _ a
    apply Graph.connected d.formal
    have k := (d.reach _ (d.pick a).property).2
    change (raw s).name (wall 0 (d.label (d.pick a)).val) = (raw s).name (wall 0 a.val) at k
    rw [(d.lift _ (d.label (d.pick a)).property).2.2,(d.lift _ a.property).2.2] at k
    exact Nat.add_left_cancel k

theorem right (x : Region s) : d.place (d.read x) = x := by
  induction x using Quot.inductionOn with
  | _ a => exact Graph.connected d.physical (x:=d.pick (d.label a)) (y:=a) (d.reach _ a.property).2

theorem top (v : Pair) (hv : v ∈ s.top) :
    d.place (Quot.mk _ ⟨v.1,(d.extra v hv).1⟩) =
    Quot.mk (raw s).related ⟨v.2,(d.extra v hv).2.1⟩ :=
  Graph.connected d.physical (x:=d.pick ⟨v.1,(d.extra v hv).1⟩)
    (y:=⟨v.2,(d.extra v hv).2.1⟩) (d.extra v hv).2.2.symm

end Matched
end JFlat.Disk.Spherical
