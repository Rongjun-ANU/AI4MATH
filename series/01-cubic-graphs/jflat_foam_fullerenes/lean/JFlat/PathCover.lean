/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PathResult
import JFlat.ComponentCover

/-! Recover the connected components of a regular locus from a finite
cover by connected page and edge tracks. Triple lines are omitted from
the locus, so closedness is required only relative to the locus. -/
namespace JFlat.Disk.Unbounded
noncomputable section
open Set Spherical.Fixed Cells Exhaust Roots

variable {X : Type} [TopologicalSpace X] {s : Set X}
  {w : Web} {p : Path} {b : Bool} {c : Paint}

structure TrackCover (w : Web) (p : Path) (s : Set X) where
  part : Track w p → Set X
  cover : s = ⋃ i, part i
  connected : ∀ i, IsConnected (part i)
  closed : ∀ i, s ∩ closure (part i) ⊆ part i
  contacts : ∀ i j, Touches w p i j → (part i ∩ part j).Nonempty
  overlaps : ∀ i j, (part i ∩ part j).Nonempty →
    Quot.mk (Touches w p) i = Quot.mk _ j

namespace TrackCover
variable (H : TrackCover w p s)

theorem track_finite (w : Web) (p : Path) : Finite (Track w p) := by
  let _ : Finite (Label w) := (List.finite_toSet (edges w)).to_subtype
  infer_instance

theorem inside (i) : H.part i ⊆ s := (subset_iUnion H.part i).trans H.cover.symm.subset

def node (i : Track w p) : Components s :=
  atom (H.inside i (H.connected i).nonempty.choose_spec)

theorem node_eq (i) {x} (h : x ∈ H.part i) : H.node i = atom (H.inside i h) :=
  Subtype.ext (connectedComponentIn_eq ((H.connected i).isPreconnected.subset_connectedComponentIn
    (H.connected i).nonempty.choose_spec (H.inside i) h))

def realize : Piece w p → Components s :=
  Quot.lift H.node (by
    intro i j e
    obtain ⟨x,hi,hj⟩ := H.contacts _ _ e
    exact (H.node_eq i hi).trans (H.node_eq j hj).symm)

def region (P : Piece w p → Prop) : Set X :=
  ⋃ i : {i : Track w p // P (Quot.mk _ i)}, closure (H.part i.val)

theorem closed_region (P) : IsClosed (H.region P) := by
  let _ := track_finite w p
  exact isClosed_iUnion_of_finite fun _ => isClosed_closure

theorem in_region (P) (i) {x} (hi : x ∈ H.part i) :
    x ∈ H.region P ↔ P (Quot.mk _ i) := by
  constructor
  · intro h
    obtain ⟨⟨j,hj⟩,k⟩ := mem_iUnion.mp h
    rw [H.overlaps i j ⟨x,hi,H.closed j ⟨H.inside i hi,k⟩⟩]
    exact hj
  · intro h
    exact mem_iUnion.mpr ⟨⟨i,h⟩,subset_closure hi⟩

theorem injective : Function.Injective H.realize := by
  classical
  intro u v
  induction u using Quot.inductionOn with
  | _ i =>
    induction v using Quot.inductionOn with
    | _ j =>
      intro e
      let P : Piece w p → Prop := (· = Quot.mk _ i)
      let Q : Piece w p → Prop := fun z => ¬ P z
      let D := (H.node i).val
      have sub : D ⊆ s := connectedComponentIn_subset _ _
      have pre : IsPreconnected D := isPreconnected_connectedComponentIn
      have cv : D ⊆ H.region P ∪ H.region Q := by
        intro x hx
        obtain ⟨k,hk⟩ := mem_iUnion.mp (H.cover.subset (sub hx))
        rw [mem_union,H.in_region _ k hk,H.in_region _ k hk]
        exact em _
      by_contra ne
      obtain ⟨x,hx⟩ := (H.connected i).nonempty
      obtain ⟨y,hy⟩ := (H.connected j).nonempty
      have a : x ∈ D := by
        unfold D
        rw [H.node_eq i hx]
        exact mem_connectedComponentIn (H.inside i hx)
      have d : y ∈ D := by
        change H.node i = H.node j at e
        unfold D
        rw [e,H.node_eq j hy]
        exact mem_connectedComponentIn (H.inside j hy)
      obtain ⟨z,hz,pz,qz⟩ := isPreconnected_closed_iff.mp pre _ _
        (H.closed_region P) (H.closed_region Q) cv
        ⟨x,a,(H.in_region _ i hx).mpr rfl⟩ ⟨y,d,(H.in_region _ j hy).mpr (Ne.symm ne)⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp (H.cover.subset (sub hz))
      exact (H.in_region Q k hk).mp qz ((H.in_region P k hk).mp pz)

theorem surjective : Function.Surjective H.realize := by
  rintro ⟨_,x,hx,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (H.cover.subset hx)
  exact ⟨Quot.mk _ i,H.node_eq _ hi⟩

def components : Piece w p ≃ Components s :=
  Equiv.ofBijective H.realize ⟨H.injective,H.surjective⟩

theorem components_at (i) {x} (h : x ∈ H.part i) :
    H.components (Quot.mk _ i) = atom (H.inside i h) := H.node_eq i h

def Matches (c : Paint) (g : Components s → ℕ) :=
  ∀ i : Label w, g (H.node (.inl i)) = hue c i.val

def colorings (c : Paint) : Coloring w p c ≃ {g // H.Matches c g} where
  toFun f := ⟨f.val ∘ H.components.symm,by
    intro i
    change f.val (H.components.symm (H.components (outer p i))) = _
    rw [H.components.symm_apply_apply]
    exact f.property i⟩
  invFun g := ⟨g.val ∘ H.components,g.property⟩
  left_inv f := Subtype.ext (funext fun u => congrArg f.val (H.components.symm_apply_apply u))
  right_inv g := Subtype.ext (funext fun u => congrArg g.val (H.components.apply_symm_apply u))

def index (a : Complete w b p) (t : Tait w (hue c)) (ds : List ℕ) :
    Fin (record ds (readCells p c)).length ≃ {g // H.Matches c g} :=
  (a.index t ds).trans (H.colorings c)

theorem boundary (a : Complete w b p) (C : Components s) :
    ∃ i : Label w, H.node (.inl i) = C := by
  obtain ⟨u,rfl⟩ := H.components.surjective C
  obtain ⟨i,rfl⟩ := a.all_outer u
  exact ⟨i,rfl⟩

theorem extension (a : Complete w b p) (t : Tait w (hue c)) :
    Passes p (hue c) ↔ ∃! g, H.Matches c g := by
  rw [a.page_extension t]
  constructor
  · rintro ⟨f,hf,_⟩
    refine ⟨_,(H.colorings c ⟨f,hf⟩).property,?_⟩
    intro g hg
    funext C
    obtain ⟨i,rfl⟩ := H.boundary a C
    exact (hg i).trans ((H.colorings c ⟨f,hf⟩).property i).symm
  · rintro ⟨g,hg,_⟩
    refine ⟨g ∘ H.components,hg,?_⟩
    intro f hf
    funext C
    obtain ⟨i,rfl⟩ := a.all_outer C
    exact (hf i).trans (hg i).symm

end TrackCover

/-! An abstract realization by a separate real plane for each page
and track. Weld their origins along the generating contacts. -/
namespace Weld

abbrev Plane := ℝ × ℝ
abbrev Loose (w : Web) (p : Path) := Σ _ : Track w p, Plane

inductive Join (w : Web) (p : Path) : Loose w p → Loose w p → Prop
  | origin (i j) (e : Touches w p i j) : Join w p ⟨i,0⟩ ⟨j,0⟩

abbrev Space (w : Web) (p : Path) := Quot (Join w p)

def sheet (i : Track w p) (v : Plane) : Space w p := Quot.mk _ ⟨i,v⟩

def component : Space w p → Piece w p :=
  Quot.lift (fun a => Quot.mk _ a.1) (by
    intro a b h
    cases h with
    | origin i j e => exact Quot.sound e)

def mark : Space w p → Option (Track w p) :=
  Quot.lift (fun a => if a.2 = 0 then none else some a.1) (by
    intro a b h
    cases h
    simp)

theorem closed (i : Track w p) : IsClosed (range (sheet i)) := by
  apply (isQuotientMap_quot_mk (r := Join w p)).isCoinducing.isClosed_preimage.mp
  apply isClosed_sigma_iff.mpr
  intro j
  change IsClosed (sheet j ⁻¹' range (sheet i))
  by_cases h : i = j
  · subst j
    rw [show sheet i ⁻¹' range (sheet i) = univ from
      eq_univ_of_forall fun v => ⟨v,rfl⟩]
    exact isClosed_univ
  · apply Set.Finite.isClosed
    apply (finite_singleton (0 : Plane)).subset
    rintro v ⟨u,eq⟩
    by_contra ne
    change v ≠ 0 at ne
    have m := congrArg mark eq
    change (if u = 0 then none else some i) = (if v = 0 then none else some j) at m
    rw [ite_eq_right ne] at m
    split at m <;> simp [h] at m

def cover (w : Web) (p : Path) : TrackCover w p (univ : Set (Space w p)) where
  part i := range (sheet i)
  cover := by
    apply Subset.antisymm _ (subset_univ _)
    intro z _
    exact Quot.inductionOn z fun a => mem_iUnion.mpr ⟨a.1,a.2,rfl⟩
  connected i := by
    let _ : ConnectedSpace ℝ := ⟨⟨0⟩⟩
    exact isConnected_range ((continuous_quot_mk (r := Join w p)).comp
      (continuous_sigmaMk (i := i)))
  closed i := inter_subset_right.trans (closed i).closure_subset
  contacts i j h := ⟨sheet j 0,⟨0,Quot.sound (Join.origin i j h)⟩,⟨0,rfl⟩⟩
  overlaps i j := by
    rintro ⟨x,⟨u,rfl⟩,⟨v,e⟩⟩
    exact congrArg component e.symm

end Weld

end
end JFlat.Disk.Unbounded
