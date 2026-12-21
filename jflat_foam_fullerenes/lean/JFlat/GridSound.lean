/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Radial
namespace JFlat.Disk.Spherical.Radial

variable {s : Soup} {d : Grid} {ts : Web}

structure Sound (d : Grid) (ts : Web) (s : Soup) : Prop where
  links : d.graph.certified
  shape : ∀ i ∈ d.graph.nodes, (d.cell i).sane ts = true
  tags : ∀ i ∈ d.graph.nodes, d.index (d.cell i) = [i]
  owners : ∀ i ∈ d.graph.nodes, d.owner i ∈ s.faces
  forward : ∀ i ∈ d.graph.nodes, (raw s).name (d.owner (d.graph.name i)) = (raw s).name (d.owner i)
  backward : ∀ i ∈ d.graph.nodes, d.graph.name (d.pick ((raw s).name (d.owner i))) = d.graph.name i
  side : ∀ i ∈ d.graph.nodes, ∀ e ∈ (d.cell i).sides,
    i ∈ d.index e ∧ (d.index e).length ≤ 3 ∧ (d.index e).Nodup ∧
    ∀ j ∈ d.index e, j ∈ d.graph.nodes ∧ e.incl (d.cell j) = true ∧
      ((d.index e).length = 3 ∨ d.graph.name j = d.graph.name i)
  pick : ∀ k ∈ s.faces, d.pick k ∈ d.graph.nodes ∧ d.owner (d.pick k) = k
  adjacent : ∀ p ∈ d.graph.bonds, ∃ e, e.side = true ∧ e.incl (d.cell p.1) = true ∧
    e.incl (d.cell p.2) = true ∧ d.index e = [p.1,p.2] ∧ e.keys.Pairwise (· < ·)

theorem sound (h : d.valid ts s = true) : Sound d ts s := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,k⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨a,l⟩ := Bool.and_eq_true_iff.mp a
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.contains_iff_mem,Bool.or_eq_true] at b k l
  refine ⟨Graph.sound a,fun i u => (l i u).1.1.1.1.1,fun i u => (l i u).1.1.1.1.2,
    ?_,fun i u => (l i u).1.1.2,fun i u => (l i u).1.2,?_,?_,?_⟩
  · intro i u
    exact (Graph.flag s.faces _ _ (l i u).1.1.1.2).resolve_right (by simp [Array.getD])
  · intro i u e he
    have m := (l i u).2 e he
    exact ⟨m.1.1.1,m.1.1.2,m.1.2,fun j hj =>
      ⟨List.mem_range.mpr (m.2 j hj).1.1,(m.2 j hj).1.2,(m.2 j hj).2⟩⟩
  · exact fun i u => ⟨List.mem_range.mpr (k i u).1,(k i u).2⟩
  · intro p hp
    obtain ⟨⟨e,i,j⟩,he,rfl⟩ := List.mem_map.mp hp
    have m := b _ he
    exact ⟨e,m.1.1.1.1,m.1.1.1.2,m.1.1.2,m.1.2,m.2⟩

namespace Sound
variable (h : Sound d ts s) (m : (raw s).certified)

def project (h : Sound d ts s) (i : d.graph.Site) : Sheet s := ⟨_,h.owners i.val i.property⟩
def select (h : Sound d ts s) (k : Sheet s) : d.graph.Site := ⟨_,(h.pick k.val k.property).1⟩

theorem down (h : Sound d ts s) (m : (raw s).certified) (i j : d.graph.Site)
    (e : d.graph.name i.val = d.graph.name j.val) :
    Quot.mk (raw s).related (h.project i) = Quot.mk _ (h.project j) := by
  apply Graph.connected m
  change (raw s).name (d.owner i.val) = (raw s).name (d.owner j.val)
  rw [← h.forward _ i.property,← h.forward _ j.property,e]

theorem up (h : Sound d ts s) (i j : d.graph.Site)
    (e : (raw s).name (d.owner i.val) = (raw s).name (d.owner j.val)) :
    Quot.mk d.graph.related i = Quot.mk _ j := by
  apply Graph.connected h.links
  rw [← h.backward _ i.property,← h.backward _ j.property,e]

def descend (h : Sound d ts s) (m : (raw s).certified) : d.graph.Component → Region s :=
  Quot.lift (fun i => Quot.mk _ (h.project i))
    (fun i j e => h.down m i j (Graph.constant h.links i j e))

def lift (h : Sound d ts s) (m : (raw s).certified) : Region s → d.graph.Component :=
  Quot.lift (fun i => Quot.mk _ (h.select i)) (by
    intro i j e
    apply h.up
    change (raw s).name (d.owner (d.pick i.val)) = (raw s).name (d.owner (d.pick j.val))
    rw [(h.pick _ i.property).2,(h.pick _ j.property).2,Graph.constant m i j e])

theorem left (x : Region s) : h.descend m (h.lift m x) = x := by
  induction x using Quot.inductionOn with
  | _ i =>
    have e : h.project (h.select i) = i := Subtype.ext (h.pick _ i.property).2
    exact congrArg (Quot.mk _) e

theorem right (x : d.graph.Component) : h.lift m (h.descend m x) = x := by
  induction x using Quot.inductionOn with
  | _ i =>
    apply h.up (h.select (h.project i)) i
    exact congrArg (raw s).name (h.pick _ (h.project i).property).2

end Sound
end JFlat.Disk.Spherical.Radial
