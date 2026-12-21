/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SewnLinks

/-! A matching exterior determines the entire middle coloring, but
    need not determine a unique extension into an incoming body.
    The bijection below is on colors before reading their terms. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
noncomputable section
open Roots Interface

variable {a : Input} {j i : Nat} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  {e : Interface.Link}

namespace Strip
variable (P : Strip a j V W) (o : Bool) (D : Body (diagram (a:=a) (j:=j) V W o))
  (h : D.Traced) (R : Ready a j)

include R in
theorem hit (hi : i < lengthAt a j (!o)) (F : P.Color o D (tag a j (!o) i)) :
    ∃ e ∈ interfaces a j, position (!o) e = i ∧
      tag a j o (position o e) = (P.restrict o D F).1.val := by
  obtain ⟨k,hk,q⟩ := tag_exists (P.restrict o D F).1
  obtain ⟨e,he,l,r⟩ := R.found hk hi (by
    rw [q]
    exact P.equal_at o F.property.2.2.choose_spec.2 F.property.2.1)
  exact ⟨e,he,r,by rw [l,q]⟩

include R in
theorem source (he : e ∈ interfaces a j) (F : P.Color o D (tag a j (!o) (position (!o) e))) :
    tag a j o (position o e) = (P.restrict o D F).1.val := by
  obtain ⟨f,hf,k,q⟩ := P.hit o D R (R.bounds _ he _) F
  exact (pos_unique (R.distinct _) hf he k) ▸ q

variable (he : e ∈ interfaces a j)

def down (R : Ready a j) (he : e ∈ interfaces a j)
    (F : P.Color o D (tag a j (!o) (position (!o) e))) :
    D.Color (tag a j o (position o e)) :=
  ⟨P.base o D F.val,by rw [P.source o D R he F]; exact F.property.2.2.choose_spec.1⟩

include R he h in
theorem bijective : Function.Bijective (P.down o D R he) := by
  constructor
  · intro F G u
    have l : P.base o D F.val = P.base o D G.val := congrArg Subtype.val u
    exact Subtype.ext (P.ext o D h l (P.determined o (P.forced o D h (P.down o D R he F).property)
      F.property.2.1 (P.forced o D h (P.down o D R he G).property) G.property.2.1))
  · intro f
    obtain ⟨g,hg,hg'⟩ := P.extended o (R.match_ends he o)
    obtain ⟨F,l,r⟩ := P.paste o D h f hg
    refine ⟨⟨F,tag_mem (R.bounds _ he _),r.symm ▸ hg',⟨_,tag_mem (R.bounds _ he _)⟩,?_,?_⟩,
      Subtype.ext l⟩
    · rw [l]
      exact f.property
    · rw [r]
      exact hg

theorem term_of_eq {b c : Paint} (f : D.Color b) (g : D.Color c)
    (q : b = c) (v : f.val = g.val) : D.term f = D.term g := by
  subst c
  exact congrArg _ (Subtype.ext v)

include R he in
theorem read (F : P.Color o D (tag a j (!o) (position (!o) e))) :
    (P.attach o D h).term F = (elbow e).attach (D.term (P.down o D R he F)) := by
  rw [term_of_eq o D (P.down o D R he F) (P.restrict o D F).2 (P.source o D R he F) rfl]
  have k := (R.tile he o).2.2.1
  change Roots.Term.mk (P.count o D _ F 0) (P.count o D _ F 1) (P.count o D _ F 2)
    (D.groups (P.base o D F.val)) = _
  rw [count,count,count,k 0 (by decide),k 1 (by decide),k 2 (by decide)]
  rfl

include R he in
theorem matched :
    ((P.attach o D h).entries (position (!o) e)).Perm
      ((D.entries (position o e)).map (elbow e).attach) := by
  let c : Stack.Label (graph a j o) := ⟨_,tag_mem (R.bounds _ he o)⟩
  let d : Stack.Label (graph a j (!o)) := ⟨_,tag_mem (R.bounds _ he (!o))⟩
  let out := P.attach o D h
  have l : ((Stack.choices out d).map (P.down o D R he)).Perm (Stack.choices D c) := by
    apply (List.perm_ext_iff_of_nodup
      ((Stack.single out d).map (P.bijective o D h R he).injective) (Stack.single D c)).mpr
    intro f
    obtain ⟨F,v⟩ := (P.bijective o D h R he).surjective f
    exact ⟨fun _ => Stack.every D c f,fun _ => List.mem_map.mpr ⟨F,Stack.every out d F,v⟩⟩
  rw [Stack.paint_eq _ (R.bounds _ he (!o)),Stack.paint_eq _ (R.bounds _ he o),
    Stack.choices_eq out d,Stack.choices_eq D c]
  rw [List.map_map]
  refine List.Perm.trans (List.Perm.of_eq ?_) (l.map _)
  erw [List.map_map]
  exact List.map_congr_left fun F _ => P.read o D h R he F

include R in
theorem records (hi : i < lengthAt a j (!o)) :
    ((P.attach o D h).entries i).Perm (carry a j o D.entries i) := by
  by_cases m : ∃ e ∈ interfaces a j, position (!o) e = i
  · obtain ⟨e,he,rfl⟩ := m
    rw [carry,located (fun e => (D.entries (position o e)).map (elbow e).attach)
      (R.distinct _) he]
    exact P.matched o D h R he
  · rw [carry,absent m]
    apply List.Perm.of_eq
    let d : Stack.Label (graph a j (!o)) := ⟨_,tag_mem hi⟩
    rw [Stack.paint_eq _ hi,Stack.choices_eq _ d]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨F,_,_⟩ := List.mem_map.mp ht
    obtain ⟨e,he,k,_⟩ := P.hit o D R hi F
    exact m ⟨e,he,k⟩

include R in
theorem graded (g : D.Graded) : (P.attach o D h).Graded := by
  intro i hi b hb
  have mem := (P.records o D h R hi).mem_iff.mp hb
  obtain ⟨e,he,u⟩ := List.mem_flatMap.mp mem
  split at u
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp u
    rw [Term.add_weight,(R.tile he o).2.2.2,g _ (R.bounds _ he _) f hf,P.degree,add_comm]
  · contradiction

end Strip

/-- Closure of the two ordinary families under physical attachment
of this strip and its time reflection. There are no hypotheses about
the colors, multiplicities, Euler terms or pairings of the outputs. -/
structure Closed (P : Strip a j V W) (C : Family V) (D : Family W) : Prop where
  glue : ∀ x : C.Generator, D.included (P.attach false x.val (C.trace _ x.property))
  reflect : ∀ y : D.Generator, C.included (P.attach true y.val (D.trace _ y.property))

variable {K : Type} [Field K] {r : Roots K} {t : Frame} {X : View t.input.web[j]!}
  {Y : View t.input.web[(j+1)%4]!} {C : Family X} {D : Family Y}

def sewing (P : Strip t.input j X Y) (L : C.ClosedLaw r) (M : D.ClosedLaw r)
    (src : t.input.colors[j]! = enumerate t.input.web[j]!)
    (dst : t.input.colors[(j+1)%4]! = enumerate t.input.web[(j+1)%4]!)
    (hj : j < 4) (ok : Interface.check t j = true) (h : Closed P C D) :
    Sewing (t:=t) (j:=j) (L.form (congrArg Array.size src)) (M.form (congrArg Array.size dst)) where
  glue x := (⟨_,h.glue x⟩ : D.Generator)
  reflect y := (⟨_,h.reflect y⟩ : C.Generator)
  out := by
    intro x i hi
    rw [Middle.advance_eq (Y:=(L.form (congrArg Array.size src)).cards x) hj ok (fun _ _ => rfl)]
    rw [size,dst] at hi
    exact P.records false (x : C.Generator).val (C.trace _ x.property) (ready src dst hj ok) hi
  back := by
    intro y i hi
    rw [size,src] at hi
    exact P.records true (y : D.Generator).val (D.trace _ y.property) (ready src dst hj ok) hi

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Sewn
