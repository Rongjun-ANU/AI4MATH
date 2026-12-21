/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnBody

/-! Match ordinary boundary labels on the two ends to the directed
    interface list. This step uses the verified distinctness of both
    endpoint projections, with no injectivity of the open testers. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
noncomputable section
open Roots Interface

def position (o : Bool) (e : Interface.Link) := if o then e.dst else e.src

abbrev lengthAt (a : Input) (j : Nat) (o : Bool) := (enumerate (graph a j o)).size
abbrev tag (a : Input) (j : Nat) (o : Bool) (i : Nat) := (enumerate (graph a j o))[i]!
def carry (a : Input) (j : Nat) (o : Bool) (X : Fibers) : Fibers :=
  fun i => (interfaces a j).flatMap fun e =>
    if position (!o) e = i then (X (position o e)).map (elbow e).attach else []

variable {a : Input} {j i : Nat} {o : Bool} {e : Interface.Link} {t : Frame}

theorem tag_mem (hi : i < lengthAt a j o) : tag a j o i ∈ (enumerate (graph a j o)).toList := by
  unfold tag
  rw [getElem!_pos (enumerate (graph a j o)) i hi]
  exact Array.getElem_mem_toList hi

theorem tag_exists (c : Stack.Label (graph a j o)) :
    ∃ i, i < lengthAt a j o ∧ tag a j o i = c.val := by
  obtain ⟨i,h,u⟩ := List.mem_iff_getElem.mp c.property
  rw [Array.length_toList] at h
  refine ⟨i,h,?_⟩
  rw [Array.getElem_toList] at u
  rw [tag,getElem!_pos (enumerate (graph a j o)) i h,u]

theorem pos_unique {es : List Interface.Link} (nd : (es.map (position o)).Nodup)
    (he : e ∈ es) {f : Interface.Link} (hf : f ∈ es) (eq : position o e = position o f) :
    e = f := List.inj_on_of_nodup_map nd he hf eq

theorem absent {es : List Interface.Link} {g : Interface.Link → List Term}
    (h : ¬∃ e ∈ es, position o e = i) :
    (es.flatMap fun e => if position o e = i then g e else []) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro e he
  rw [ite_eq_right (show position o e ≠ i from fun u => h ⟨e,he,u⟩)]

theorem located {es : List Interface.Link} (g : Interface.Link → List Term)
    (nd : (es.map (position o)).Nodup) (he : e ∈ es) :
    (es.flatMap fun f => if position o f = position o e then g f else []) = g e := by
  induction es with
  | nil => contradiction
  | cons f l ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp he with rfl|h
    · have none : ¬∃ f ∈ l, position o f = position o e := fun k => nd.1 (List.mem_map.mpr k)
      rw [ite_eq_left rfl,absent none,List.append_nil]
    · have neq : position o f ≠ position o e := fun eq => nd.1 (List.mem_map.mpr ⟨e,h,eq.symm⟩)
      rw [ite_eq_right neq,List.nil_append,ih nd.2 h]

/-- The labels, uniqueness and tile hypotheses are extracted once
from the same interface check in both directions. -/
structure Ready (a : Input) (j : Nat) : Prop where
  side : j < 4
  labels : ∀ o, listing a j o = enumerate (graph a j o)
  distinct : ∀ o, ((interfaces a j).map (position o)).Nodup
  bounds : ∀ e ∈ interfaces a j, ∀ o, position o e < lengthAt a j o
  middle : ∀ e ∈ interfaces a j, ∃ p, Middle.valid j p = true ∧ Middle.trace j p = e.ends

theorem ready (src : t.input.colors[j]! = enumerate t.input.web[j]!)
    (dst : t.input.colors[(j+1)%4]! = enumerate t.input.web[(j+1)%4]!)
    (hj : j < 4) (ok : Interface.check t j = true) : Ready t.input j := by
  refine ⟨hj,?_,?_,?_,fun e he => (Middle.link t hj ok he).exists⟩
  · rintro (_|_)
    · exact src
    · exact dst
  · simp only [Interface.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rintro (_|_)
    · exact ok.1.2
    · exact ok.1.1.2
  · intro e he b
    have g := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e he
    simp only [Bool.and_eq_true,decide_eq_true_eq,src,dst] at g
    cases b
    · exact g.1.1.1
    · exact g.1.1.2

namespace Ready
variable (R : Ready a j)
include R

theorem sig (hi : i < lengthAt a j o) :
    (signatures a (corner j o))[i]? = some (Strip.signature a j o (tag a j o i)) := by
  change ((listing a j o).toList.map (Strip.signature a j o))[i]? = _
  rw [R.labels,List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi)]
  simp only [Array.getElem_toList,Option.map_some,tag,
    getElem!_pos (enumerate (graph a j o)) i hi]

theorem found {k : Nat} (hi : i < lengthAt a j o) (hk : k < lengthAt a j (!o))
    (h : Strip.signature a j o (tag a j o i) =
      Strip.signature a j (!o) (tag a j (!o) k)) :
    ∃ e ∈ interfaces a j, position o e = i ∧ position (!o) e = k := by
  have u := R.sig hi
  have v := R.sig hk
  rw [h] at u
  let d := Strip.signature a j (!o) (tag a j (!o) k)
  cases o
  · exact ⟨⟨i,k,d.1⟩,Middle.matching.mpr ⟨d.2,u,v⟩,rfl,rfl⟩
  · exact ⟨⟨k,i,d.1⟩,Middle.matching.mpr ⟨d.2,v,u⟩,rfl,rfl⟩

theorem both (he : e ∈ interfaces a j) : ∃ tail, ∀ o,
    Strip.signature a j o (tag a j o (position o e)) = (e.ends,tail) := by
  obtain ⟨tail,u,v⟩ := Middle.matching.mp he
  refine ⟨tail,fun o => Option.some.inj ((R.sig (R.bounds _ he o)).symm.trans ?_)⟩
  cases o
  · exact u
  · exact v

theorem match_ends (he : e ∈ interfaces a j) (o : Bool) :
    Strip.signature a j o (tag a j o (position o e)) =
      Strip.signature a j (!o) (tag a j (!o) (position (!o) e)) := by
  obtain ⟨l,h⟩ := R.both he
  exact (h _).trans (h _).symm

theorem tile (he : e ∈ interfaces a j) (o : Bool) :
    let p := Strip.fill (a:=a) (j:=j) o (tag a j (!o) (position (!o) e))
    Middle.valid j p = true ∧ Middle.trace j p = e.ends ∧
    (∀ k < 3, change j o p k = middleEuler e.ends k) ∧
    (elbow e).weight = JFlat.shift[j]! := by
  obtain ⟨_,h⟩ := R.both he
  obtain ⟨p,v,w⟩ := R.middle _ he
  have checked := Middle.counts R.side v
  simp only [Middle.facts,Bool.and_eq_true,beq_iff_eq] at checked
  have eq : Strip.fill (a:=a) (j:=j) o (tag a j (!o) (position (!o) e)) = p := by
    rw [Strip.fill,h]
    exact (congrArg (Middle.fill j) w.symm).trans checked.1.1.1.2
  dsimp only
  rw [eq]
  refine ⟨v,w,fun k hk => ?_,?_⟩
  · rw [change_eq R.side o v hk,Middle.delta R.side v hk,w]
  · rw [← Middle.link_record R.side v w]
    have s := (Middle.accepted R.side v).2
    simp only [Term.weight,Term.mass,Middle.record,List.map_nil,List.sum_nil]
    omega

end Ready
end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
