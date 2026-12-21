/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.IndexSupport
import JFlat.RimPoints
import JFlat.BorderSpec
import JFlat.CollaredSum

/-! A point in the open part of a polygon side detects its incident
pages in three-space, including pages meeting it from other floors.
Three incident pages can be tested without the index. -/
namespace JFlat.Disk.Spherical
noncomputable section
open Set Rays Radial

namespace Radial

def sidePoint (a : Table) (d : Grid) (q : XYZ) :=
  ∃ i : Page d, ∃ u ∈ (face i).sides, ∃ x, Inner a u x ∧ Rays.collapse a x = q

def touches (a : Table) (d : Grid) (q : XYZ) : Set Nat :=
  {r | ∃ i : Page d, i.val = r ∧ q ∈ polygon a i}

def junction (a : Table) (d : Grid) (q : XYZ) : Prop :=
  sidePoint a d q ∧ ∃ l : List Nat, l.length = 3 ∧ l.Nodup ∧ ∀ i, i ∈ l ↔ i ∈ touches a d q

def lawful (a : Table) (d : Grid) (f : Nat → Nat) :=
  ∀ q, junction a d q → InjOn f (touches a d q) ∧ ∀ i ∈ touches a d q, f i < 3

namespace Spatial
variable {a : Table} {d : Grid} {s : Soup} {ts : Web} {u : Block} {x : Coeff}
  (H : Spatial a ts d s) {i : Page d}

include H in
theorem edge_ready (hu : u ∈ (face i).sides) : Ready a u := by
  have m := H.grid.side _ i.property u hu
  exact side_ready (H.admissible i) (List.mem_filter.mp (List.mem_eraseDups.mp hu)).2
    (m.2.2.2 _ m.1).2.1

include H in
theorem open_edge (hu : u ∈ (face i).sides) (hx : Inner a u x) (r : Nat) :
    r ∈ d.index u ↔ r ∈ touches a d (Rays.collapse a x) := by
  have m := H.grid.side _ i.property u hu
  constructor
  · intro hr
    have v := m.2.2.2 _ hr
    exact ⟨⟨r,v.1⟩,rfl,x,Radial.mono v.2.1 hx.1,rfl⟩
  · rintro ⟨j,rfl,y,hy,e⟩
    have inc := (m.2.2.2 _ m.1).2.1
    have eq := faithful H.rays (closed_in_cone (H.grid.shape _ j.property) hy)
      (closed_in_cone (H.grid.shape _ i.property) (Radial.mono inc hx.1)) e
    subst y
    exact H.contacts (i:=j) (List.mem_filter.mp (List.mem_eraseDups.mp hu)).2
      (side_sorted (sizes (H.grid.shape _ i.property)).1 hu) (contact (H.edge_ready hu) hx hy)

include H in
theorem three_at (hu : u ∈ (face i).sides) (hx : Inner a u x) :
    junction a d (Rays.collapse a x) ↔ (d.index u).length = 3 := by
  have nd := (H.grid.side _ i.property u hu).2.2.1
  constructor
  · rintro ⟨_,l,le,nd',m⟩
    have perm : (d.index u).Perm l := (List.perm_ext_iff_of_nodup nd nd').mpr
      fun r => (H.open_edge hu hx r).trans (m r).symm
    exact perm.length_eq.trans le
  · intro le
    exact ⟨⟨i,u,hu,x,hx,rfl⟩,_,le,nd,H.open_edge hu hx⟩

include H in
theorem junction_stratum {q : XYZ} (t : junction a d q) : q ∈ singular a d := by
  obtain ⟨i,u,hu,x,hx,rfl⟩ := t.1
  exact ⟨i,u,hu,(H.three_at hu hx).mp t,x,hx.1,rfl⟩

include H in
theorem unique_page {j : Page d} (hx : Inner a (face i) x)
    (p : Rays.collapse a x ∈ polygon a j) : i = j := by
  obtain ⟨y,hy,e⟩ := p
  have eq := faithful H.rays (closed_in_cone (H.grid.shape _ j.property) hy)
    (closed_in_cone (H.grid.shape _ i.property) hx.1) e
  subst y
  have f := face_eq (H.grid.shape _ j.property) (H.grid.shape _ i.property)
    (contact (H.admissible i) hx hy)
  have z := congrArg d.index f
  rw [H.grid.tags _ i.property,H.grid.tags _ j.property] at z
  exact Subtype.ext (List.singleton_inj.mp z)

include H in
theorem transversal {r : Nat} (hu : u ∈ (face i).sides) (hx : Inner a u x)
    (hr : r ∈ touches a d (Rays.collapse a x)) :
    ∃ j : Page d, j.val = r ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      let z := Rays.collapse a (Radial.mix x (center (face j)) t)
      Part a j z ∧ ∀ k : Page d, z ∈ polygon a k → k = j := by
  have m := H.grid.side _ i.property u hu
  have v := m.2.2.2 r ((H.open_edge hu hx r).mpr hr)
  let j : Page d := ⟨r,v.1⟩
  refine ⟨j,rfl,fun t l b => ?_⟩
  have z := internal (Radial.mono v.2.1 hx.1) (central (H.admissible j)) l b
  exact ⟨⟨_,rfl,Or.inl z⟩,fun _ k => (H.unique_page (i:=j) z k).symm⟩

end Spatial
end Radial
end
end JFlat.Disk.Spherical

/-! The singular locus is determined by the three-page points
in the open edges, including their endpoints by closure. -/
namespace JFlat.Disk.Spherical.Radial
noncomputable section
open Set Rays

variable {d : Grid} {a : Table} {s : Soup} {ts : Web}

theorem closed_triples (a : Table) (d : Grid) : IsClosed (singular a d) := by
  let I := (i : Page d) × {u : Block // u ∈ (face i).sides ∧ (d.index u).length = 3}
  let inst (i : Page d) : Finite {u : Block // u ∈ (face i).sides ∧ (d.index u).length = 3} :=
    (Set.Finite.subset (List.finite_toSet (face i).sides)
      (show {u : Block | u ∈ (face i).sides ∧ (d.index u).length = 3} ⊆
        {u : Block | u ∈ (face i).sides} from fun _ h => h.1)).to_subtype
  have e : singular a d = ⋃ j : I, Rays.collapse a '' Closed a j.2.val := by
    ext z
    constructor
    · rintro ⟨i,u,h,k,r⟩
      exact mem_iUnion.mpr ⟨⟨i,u,h,k⟩,r⟩
    · intro hz
      obtain ⟨⟨i,u,h,k⟩,r⟩ := mem_iUnion.mp hz
      exact ⟨i,u,h,k,r⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun j =>
    ((compact a j.2.val).image (continuous_collapse a)).isClosed

theorem Spatial.recover_seams (H : Spatial a ts d s) :
    closure {q | junction a d q} = singular a d := by
  refine Subset.antisymm (closure_minimal (fun _ h => H.junction_stratum h)
    (closed_triples a d)) ?_
  rintro _ ⟨i,u,hu,k,x,hx,rfl⟩
  let path := Rays.collapse a ∘ mix x (center u)
  have cont : Continuous path := by
    apply (continuous_collapse a).comp
    unfold mix
    fun_prop
  have sub : path '' Ioc (0:ℝ) 1 ⊆ {q | junction a d q} := by
    rintro _ ⟨t,⟨l,r⟩,rfl⟩
    exact (H.three_at hu (internal hx (central (H.edge_ready hu)) l r)).mpr k
  have z : (0:ℝ) ∈ closure (Ioc (0:ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact ⟨le_rfl,zero_le_one⟩
  have e : path 0 = Rays.collapse a x := by
    exact congrArg (Rays.collapse a) (show mix x (center u) 0 = x by funext j; simp [mix])
  rw [← e]
  exact closure_mono sub (image_closure_subset_closure_image cont (mem_image_of_mem _ z))

end
end JFlat.Disk.Spherical.Radial

/-! A rainbow check at every point of a three-page side. The first
test only uses containment in the closed subsets of three-space. -/
namespace JFlat.Disk.Spherical
noncomputable section
open Set Radial Rays

namespace Radial.Spatial
variable {a : Table} {d : Grid} {s : Soup} {ts : Web} {u : Block} {x : Coeff}
  (H : Spatial a ts d s) {i : Page d}

include H in
theorem values_at (hu : u ∈ (face i).sides) (hx : Inner a u x) (f : Nat → Nat) :
    rainbow f (d.ownersAt u) ↔
      InjOn (f ∘ d.owner) (touches a d (Rays.collapse a x)) ∧
      ∀ j ∈ touches a d (Rays.collapse a x), f (d.owner j) < 3 := by
  have t : ((d.ownersAt u).map f).Perm ((d.index u).map (f ∘ d.owner)) := by
    rw [Grid.ownersAt,← List.map_map]
    exact (List.mergeSort_perm _ _).map f
  have nd := (H.grid.side _ i.property _ hu).2.2.1
  rw [Fixed.tint t,rainbow,List.nodup_map_iff_inj_on nd]
  simp only [H.open_edge hu hx,InjOn,Function.comp_apply]

theorem all_junctions {g : Globe} (K : Spatial a ts (build g) s) (f : Nat → Nat) :
    (∀ l ∈ (build g).seams, rainbow f l) ↔
      lawful a (build g) (f ∘ (build g).owner) := by
  constructor
  · intro k q hq
    obtain ⟨i,u,hu,x,hx,rfl⟩ := hq.1
    have tri := (K.three_at hu hx).mp hq
    exact (K.values_at hu hx f).mp
      (k _ (Grid.seam_of_triple (d:=build g) (u:=u) ⟨⟨i,hu⟩,tri⟩))
  · intro k l hl
    obtain ⟨e,⟨⟨i,he⟩,tri⟩,rfl⟩ := Grid.triple_of_seam K.grid hl
    have hx := central (K.edge_ready he)
    exact (K.values_at he hx f).mpr (k _ ((K.three_at he hx).mpr tri))

theorem same_colors {f g : Nat → Nat}
    (E : ∀ j : Page d, f j.val = g j.val) : lawful a d f → lawful a d g := by
  intro h q hq
  have e : EqOn f g (touches a d q) := by rintro _ ⟨j,rfl,_⟩; exact E j
  obtain ⟨inj,bound⟩ := h q hq
  refine ⟨fun _ hi _ hj v => inj hi hj ((e hi).trans (v.trans (e hj).symm)),?_⟩
  exact fun j hj => (e hj) ▸ bound j hj

end Radial.Spatial

namespace Fixed.Aligned
variable {w : Web} {p : Path} {A : Atlas w p} (h : Aligned A) (o : Bool)

def pageTint (f : h.Parts o → Nat) := h.inks o #[] f ∘ A.grid.owner

theorem actual_legal (f : h.Parts o → Nat) :
    h.legal o f ↔ lawful (coords A) A.grid (h.pageTint o f) :=
  Spatial.all_junctions (g:=A.globe) h.common.spatial _

theorem pressed_part (i : Page A.grid) (x : h.common.spatial.surface.Dom)
    (v : Part (coords A) i (h.common.spatial.surface.pt x)) :
    (h.common.half o).pt x ∈ h.common.regularAt o :=
  (h.common.regular_image o).subset ⟨x,⟨i,v⟩,rfl⟩

theorem page_color (i : Page A.grid) (x : h.common.spatial.surface.Dom)
    (v : Part (coords A) i (h.common.spatial.surface.pt x)) (f : h.Parts o → Nat) :
    h.pageTint o f i.val = f (atom (h.pressed_part o i x v)) := by
  simp only [pageTint,Function.comp_apply,inks,paint,
    dite_eq_left (h.placed.cells.owners _ i.property)]
  exact congrArg f (Subtype.ext (h.at_point o i x v))

include h in
theorem inhabited_part (i : Page A.grid) :
    ∃ x : h.common.spatial.surface.Dom, Part (coords A) i (h.common.spatial.surface.pt x) := by
  have c := central (h.common.spatial.admissible i)
  exact ⟨⟨_,mem_iUnion.mpr ⟨i,c.1⟩⟩,_,rfl,Or.inl c⟩

end Fixed.Aligned
end
end JFlat.Disk.Spherical

/-! Test a coloring of the planar double by reading its values on
actual regular points over each incident polygon. Membership in
the three-page test is defined by geometric incidence in the
original radial coordinates. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Radial Rays

namespace Common
variable {w : Web} {a a' : Table} {ts ts' : Web} {d d' : Grid} {s s' : Soup} {n n' : Nat}
  (H : Common w a ts d s n) (G : Common w a' ts' d' s' n') (V : View w)

theorem counterpart (q : (H.glued G).Dom) (hq : (H.glued G).pt q ∈ H.joinedRegular G) :
    (∃ y : ↥(H.collaredRegular G V),
      Crush.squash (H.baseHeight V) y.val = (H.pressed G V).pt q) ∧
    ∀ y : ↥(H.collaredRegular G V),
      Crush.squash (H.baseHeight V) y.val = (H.pressed G V).pt q →
      H.changeOfParts G V (atom hq) = atom y.property := by
  have pre : q ∉ H.omitted G := by
    intro k
    exact hq.2 ((H.old_omit G).subset (mem_image_of_mem _ k))
  have r : (H.pressed G V).pt q ∈ H.planarRegular G V :=
    (H.after G V).subset (mem_image_of_mem _ pre)
  constructor
  · obtain ⟨x,hx,e⟩ := (H.contract G V).onto.symm.subset r.1
    have v := (H.regular_eq G V).symm.subset ⟨hx,show Crush.squash (H.baseHeight V) x ∈
      H.planarRegular G V from e.symm ▸ r⟩
    exact ⟨⟨x,v⟩,e⟩
  · intro y e
    have hy : Crush.squash (H.baseHeight V) y.val ∈ H.planarRegular G V :=
      ((H.regular_eq G V).subset y.property).2
    have k : atom hy = atom r := Subtype.ext (congrArg (connectedComponentIn _) e)
    rw [changeOfParts,Equiv.trans_apply,H.project_at G V q pre hq r,← k]
    exact H.added_at G V y.property hy

end Common

variable {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q}
  {h : Aligned A} {g : Aligned B}

def readOn {X : Type} (a : Table) (d : Grid) (before image : X → XYZ)
    (S : Set XYZ) (shrink : XYZ → XYZ) (F : Components S → Nat) :=
  ∃ c : Nat → Nat, lawful a d c ∧ ∀ (i : Page d) (x : X), Part a i (before x) →
    (∃ y : ↥S, shrink y.val = image x) ∧
    ∀ y : ↥S, shrink y.val = image x → c i.val = F (atom y.property)

namespace Aligned
variable (h : Aligned A) (o : Bool)

theorem reads_iff (image : h.common.spatial.surface.Dom → XYZ) (S : Set XYZ)
    (shrink : XYZ → XYZ) (F : Components S → Nat) (f : h.Parts o → Nat)
    (k : ∀ (i : Page A.grid) (x : h.common.spatial.surface.Dom)
        (v : Part (coords A) i (h.common.spatial.surface.pt x)),
        (∃ y : ↥S, shrink y.val = image x) ∧
        ∀ y : ↥S, shrink y.val = image x → f (atom (h.pressed_part o i x v)) = F (atom y.property)) :
    readOn (coords A) A.grid h.common.spatial.surface.pt image S shrink F ↔ h.legal o f := by
  rw [h.actual_legal]
  constructor
  · rintro ⟨c,t,r⟩
    refine Spatial.same_colors ?_ t
    intro i
    obtain ⟨x,v⟩ := h.inhabited_part i
    obtain ⟨y,e⟩ := (r i x v).1
    exact ((r i x v).2 y e).trans ((h.page_color o i x v f).trans ((k i x v).2 y e)).symm
  · intro t
    refine ⟨_,t,fun i x v => ⟨(k i x v).1,fun y e => ?_⟩⟩
    exact (h.page_color o i x v f).trans ((k i x v).2 y e)

end Aligned

namespace Cut
variable (M : Cut h g) (V : View w)

def incidentTests (h : Aligned A) (g : Aligned B) (V : View w)
    (F : Components (h.common.collaredRegular g.common V) → Nat) :=
  readOn (coords A) A.grid h.common.spatial.surface.pt (h.common.belowPlane V).pt
    _ (Crush.squash (h.common.baseHeight V)) F ∧
  readOn (coords B) B.grid g.common.spatial.surface.pt ((g.common.belowPlane V).mirror 0).pt
    _ (Crush.squash (h.common.baseHeight V)) F

theorem incident_iff (F : Components (h.common.collaredRegular g.common V) → Nat) :
    incidentTests h g V F ↔ M.valid (F ∘ h.common.changeOfParts g.common V) := by
  unfold incidentTests valid
  apply and_congr
  · apply h.reads_iff
    intro i x v
    have k := h.common.counterpart g.common V (Quot.mk _ (.inl x))
      (M.cover.inl (h.pressed_part false i x v))
    refine ⟨k.1,fun y e => ?_⟩
    simp only [left,Function.comp_apply,push_atom]
    exact congrArg F (k.2 y e)
  · apply g.reads_iff
    intro i x v
    have k := h.common.counterpart g.common V (Quot.mk _ (.inr x))
      (M.cover.inr (g.pressed_part true i x v))
    refine ⟨k.1,fun y e => ?_⟩
    simp only [right,Function.comp_apply,push_atom]
    exact congrArg F (k.2 y e)

def byIncidence : {F // incidentTests h g V F} ≃ M.PlaneColor V where
  toFun F := ⟨F.val,(M.incident_iff V _).mp F.property⟩
  invFun F := ⟨F.val,(M.incident_iff V _).mpr F.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Cut
end
end JFlat.Disk.Spherical.Fixed
