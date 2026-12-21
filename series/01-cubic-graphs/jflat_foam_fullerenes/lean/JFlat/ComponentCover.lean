/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.HalfComponents

/-! Pasting a finite family of component colors through a relatively
closed cover. Connectedness is taken in the actual subspaces. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set

variable {X Y : Type} [TopologicalSpace X] {s t u : Set X}

def atom {x : X} (hx : x ∈ s) : Components s := ⟨_,x,hx,rfl⟩

theorem components_induction {P : Components s → Prop}
    (h : ∀ x, ∀ hx : x ∈ s, P (atom hx)) (C : Components s) : P C := by
  obtain ⟨_,x,hx,rfl⟩ := C
  exact h x hx

def push (h : s ⊆ u) (C : Components s) : Components u :=
  atom (h C.property.choose_spec.1)

theorem push_atom (h : s ⊆ u) {x : X} (hx : x ∈ s) : push h (atom hx) = atom (h hx) := by
  let C := atom hx
  have m : x ∈ connectedComponentIn s C.property.choose := by
    rw [C.property.choose_spec.2]
    exact mem_connectedComponentIn hx
  exact Subtype.ext (connectedComponentIn_eq (connectedComponentIn_mono _ h m))

structure Cover (s t u : Set X) : Prop where
  union : u = s ∪ t
  left : u ∩ closure s ⊆ s
  right : u ∩ closure t ⊆ t

theorem component_closed (h : u ∩ closure s ⊆ s) (C : Components s) :
    u ∩ closure C.val ⊆ C.val := by
  obtain ⟨_,x,hx,rfl⟩ := C
  let D := connectedComponentIn s x
  have k : D ⊆ s := connectedComponentIn_subset _ _
  have m : IsPreconnected (s ∩ closure D) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_inter k subset_closure)
      inter_subset_right
  exact (show u ∩ closure D ⊆ s ∩ closure D from fun _ p =>
    ⟨h ⟨p.1,closure_mono k p.2⟩,p.2⟩).trans
      (m.subset_connectedComponentIn ⟨hx,subset_closure (mem_connectedComponentIn hx)⟩
        inter_subset_left)

def band (f : Components s → Y) (P : Y → Prop) : Set X :=
  ⋃ C : {C : Components s // P (f C)}, closure C.val.val

theorem closed_band [Finite (Components s)] (f : Components s → Y) (P : Y → Prop) :
    IsClosed (band f P) := isClosed_iUnion_of_finite fun _ => isClosed_closure

theorem mem_band {x : X} (hx : x ∈ u) (h : u ∩ closure s ⊆ s)
    (f : Components s → Y) (P : Y → Prop) :
    x ∈ band f P ↔ ∃ hs : x ∈ s, P (f (atom hs)) := by
  constructor
  · intro m
    obtain ⟨⟨C,hC⟩,hm⟩ := mem_iUnion.mp m
    have hxC := component_closed h C ⟨hx,hm⟩
    obtain ⟨_,z,hz,rfl⟩ := C
    have hs : x ∈ s := connectedComponentIn_subset s z hxC
    have e : (⟨_,z,hz,rfl⟩ : Components s) = atom hs :=
      Subtype.ext (connectedComponentIn_eq hxC)
    exact ⟨hs,e ▸ hC⟩
  · rintro ⟨hs,k⟩
    exact mem_iUnion.mpr ⟨⟨atom hs,k⟩,subset_closure (mem_connectedComponentIn hs)⟩

namespace Cover
variable (H : Cover s t u)
include H
theorem inl : s ⊆ u := H.union.symm ▸ subset_union_left
theorem inr : t ⊆ u := H.union.symm ▸ subset_union_right

theorem same {F G : Components u → Y}
    (a : F ∘ push H.inl = G ∘ push H.inl) (b : F ∘ push H.inr = G ∘ push H.inr) :
    F = G := by
  funext C
  obtain ⟨_,x,hx,rfl⟩ := C
  change F (atom hx) = G (atom hx)
  rcases (H.union.subset hx) with hs|ht
  · simpa only [Function.comp_apply,push_atom] using congrFun a (atom hs)
  · simpa only [Function.comp_apply,push_atom] using congrFun b (atom ht)

theorem paste [Finite (Components s)] [Finite (Components t)]
    (f : Components s → Y) (g : Components t → Y)
    (eq : ∀ x, ∀ hs : x ∈ s, ∀ ht : x ∈ t, f (atom hs) = g (atom ht)) :
    ∃! F : Components u → Y, F ∘ push H.inl = f ∧ F ∘ push H.inr = g := by
  classical
  have existsAt (x : X) (hx : x ∈ u) : ∃ y : Y,
      (∀ hs : x ∈ s, f (atom hs) = y) ∧ (∀ ht : x ∈ t, g (atom ht) = y) := by
    rcases H.union.subset hx with hs|ht
    · exact ⟨_,fun _ => rfl,fun k => (eq x hs k).symm⟩
    · exact ⟨_,fun k => eq x k ht,fun _ => rfl⟩
  choose color valid using existsAt
  let D := fun P : Y → Prop => band f P ∪ band g P
  have cl (P) : IsClosed (D P) := (closed_band f P).union (closed_band g P)
  have mem (P) (x : X) (hx : x ∈ u) : x ∈ D P ↔ P (color x hx) := by
    rw [show D P = _ ∪ _ from rfl,mem_union,mem_band hx H.left,mem_band hx H.right]
    constructor
    · rintro (⟨hs,hp⟩|⟨ht,hp⟩)
      · rwa [← (valid x hx).1 hs]
      · rwa [← (valid x hx).2 ht]
    · intro hp
      rcases H.union.subset hx with hs|ht
      · exact Or.inl ⟨hs,by rwa [(valid x hx).1]⟩
      · exact Or.inr ⟨ht,by rwa [(valid x hx).2]⟩
  have constant (C : Components u) : ∃ y, ∀ x ∈ C.val, ∀ hx : x ∈ u, color x hx = y := by
    obtain ⟨_,z,hz,rfl⟩ := C
    let a := color z hz
    let E := connectedComponentIn u z
    have sub : E ⊆ u := connectedComponentIn_subset _ _
    have cover : E ⊆ D (· = a) ∪ D (· ≠ a) := by
      intro x hx
      rw [mem_union,mem _ _ (sub hx),mem _ _ (sub hx)]
      exact em _
    refine ⟨a,fun x hx hu => ?_⟩
    by_contra ne
    obtain ⟨v,hv,r,k⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn
      _ _ (cl _) (cl _) cover ⟨z,mem_connectedComponentIn hz,(mem _ z hz).mpr rfl⟩
        ⟨x,hx,(mem _ x hu).mpr ne⟩
    exact (mem _ v (sub hv)).mp k ((mem _ v (sub hv)).mp r)
  choose F spec using constant
  have atX {x} (hx : x ∈ u) : F (atom hx) = color x hx :=
    (spec (atom hx) x (mem_connectedComponentIn hx) hx).symm
  have l : F ∘ push H.inl = f := by
    funext C
    obtain ⟨_,x,hx,rfl⟩ := C
    change (F ∘ push H.inl) (atom hx) = f (atom hx)
    rw [Function.comp_apply,push_atom,atX]
    exact ((valid _ _).1 hx).symm
  have r : F ∘ push H.inr = g := by
    funext C
    obtain ⟨_,x,hx,rfl⟩ := C
    change (F ∘ push H.inr) (atom hx) = g (atom hx)
    rw [Function.comp_apply,push_atom,atX]
    exact ((valid _ _).2 hx).symm
  exact ⟨F,⟨l,r⟩,fun _ e => H.same (e.1.trans l.symm) (e.2.trans r.symm)⟩

end Cover
end
end JFlat.Disk.Spherical.Fixed
