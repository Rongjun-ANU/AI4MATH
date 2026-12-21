/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.PlanarHalf
import JFlat.SelectedDescent

/-! A presentation of incoming data on an actual polyhedral set.
Local incidence tests, retained cell counts and the ordinary foam
condition are separate. Finite fibers can have any cardinality. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial Roots
namespace Ordinary

variable {w : Web}
structure Body (V : View w) where
  height : ℝ
  positive : 0 < height
  support : Set XYZ
  compact : IsCompact support
  polyhedral : PL.Polyhedral support
  limits : ∀ x ∈ support, 0 < PL.up x ∧ PL.up x ≤ height + 1
  product : ∀ u z, height ≤ z → z ≤ height + 1 →
    (PL.atLevel u z ∈ support ↔ u ∈ V.diagram)
  regular : Set XYZ
  subset : regular ⊆ support
  finite : Finite (Components regular)
  marks : List (↥regular)
  distinct : marks.Nodup
  interior : ∀ x ∈ marks, PL.up x.val < height + 1
  groups : (Components regular → Nat) → List (Nat × Nat)
  grouped : ∀ f, marks.map (fun x => f (atom x.property)) =
    (groups f).flatMap fun a => List.replicate a.2 a.1
  legal : Paint → (Components regular → Nat) → Prop
  count : ∀ c, {F // legal c F} → Nat → Int
  labels : ∀ c, c ∈ (enumerate w).toList → Σ n : Nat, Fin n ≃ {F // legal c F}
  degree : Int

namespace Body
variable {V : View w} (D : Body V)

abbrev Color (c : Paint) := {F // D.legal c F}

def term {c : Paint} (f : D.Color c) : Term :=
  ⟨D.count c f 0,D.count c f 1,D.count c f 2,D.groups f.val⟩

def over (c : Paint) (hc : c ∈ (enumerate w).toList) :=
  List.ofFn fun i => D.term ((D.labels c hc).2 i)

def entries : Fibers := fun i =>
  if hi : i < (enumerate w).size then
    D.over (enumerate w)[i]! (by
      rw [getElem!_pos (enumerate w) i hi]
      exact Array.getElem_mem_toList hi)
  else []

def Graded := ∀ i < (enumerate w).size, ∀ a ∈ D.entries i, a.weight = D.degree

theorem expanded (f : D.Color c) :
    D.marks.map (fun x => f.val (atom x.property)) =
      (D.term f).dots.flatMap fun a => List.replicate a.2 a.1 := D.grouped _

end Body
end Ordinary

theorem owners_map (a d : List Nat) (f : Nat → Nat) :
    (owners a d).map f = owners (a.map f) d := by
  induction a generalizing d with
  | nil => simp [owners]
  | cons i a ih =>
    cases d with
    | nil => simp [owners]
    | cons n d =>
      change (List.replicate n i ++ owners a d).map f = List.replicate n (f i) ++ owners (a.map f) d
      rw [List.map_append,List.map_replicate,ih]

namespace Aligned
variable {w : Web} {p : Path} {A : Atlas w p} (h : Aligned A) (V : View w)
  (b : Bordered A)

theorem half_grouped (ds : List Nat) (F : h.FlatParts V → Nat) :
    (List.ofFn (h.halfSpot V b ds)).map (fun x => F (atom x.property)) =
      owners (A.sheets.marks.map (h.markedColor V b F)) ds := by
  let a := owners A.sheets.marks ds
  have m : (fun x => F (atom x.property)) ∘ h.halfSpot V b ds =
      h.markedColor V b F ∘ a.get := by
    funext n
    have v := owner_in (List.get_mem (owners A.sheets.marks ds) n)
    change F _ = h.markedColor V b F ((owners A.sheets.marks ds).get n)
    rw [h.mark_ink V b (c:=#[]) F v]
    exact (h.point_mark V b _ v n.val).choose_spec F
  rw [List.map_ofFn,m,← List.map_ofFn,List.ofFn_get,owners_map]

def body (b : Bordered A) (ds : List Nat) : Ordinary.Body V where
  height := h.common.baseHeight V
  positive := (h.common.raise V).choose_spec.1
  support := h.common.sheet V
  compact := isCompact_range (h.common.slab V).straighten.cont
  polyhedral := h.common.collar_flat V
  limits := by
    rintro _ ⟨x,rfl⟩
    have t := (h.common.slab V).straighten.level x
    refine ⟨t.1.lt_of_ne ?_,t.2⟩
    intro a
    let B := (h.common.slab V).straighten
    have k : PL.xy (B.pt x) ∈ B.toSurface.slice (PL.up (B.pt x)) := ⟨x,rfl⟩
    change 0 = PL.up (B.pt x) at a
    rw [← a,B.bottom] at k
    exact k
  product := by
    intro u z l r
    change u ∈ (h.common.slab V).straighten.toSurface.slice z ↔ _
    rw [Crush.new_slice _ l r]
  regular := h.common.planarHalf V
  subset := inter_subset_left
  finite := by
    let := h.finite_parts false
    exact Finite.of_surjective _ (h.common.halfParts V).surjective
  marks := List.ofFn (h.halfSpot V b ds)
  distinct := h.separate_marks V b ds
  interior := by
    intro x hx
    obtain ⟨n,rfl⟩ := List.mem_ofFn.mp hx
    exact (h.marked_interior V b ds n).2
  groups := fun F => (A.sheets.marks.map (h.markedColor V b F)).zip ds
  grouped := h.half_grouped V b ds
  legal := h.incoming V
  count := fun _ F => Retain.pageEuler A.grid F.property.1.choose
  labels := fun c hc => ⟨_,h.incomingTerms V b hc ds⟩
  degree := degree A.grid ds

theorem body_over (ds : List Nat) {c : Paint} (hc : c ∈ (enumerate w).toList) :
    (h.body V b ds).over c hc = h.cellsOf false hc ds :=
  h.halfCards_eq V b hc ds

end Aligned
end
end JFlat.Disk.Spherical.Fixed

/-! Recognize the regular part of the top intrinsically. Removing
the web vertices leaves exactly the projected open edges. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial Roots
variable {w : Web} {V : View w} {p : Path} {A : Atlas w p}

namespace Ordinary
def rim (V : View w) (e : Nat) (u : PL.Plane) :=
  ∃ z ∈ line (endpoints w e), (¬ ∃ v ∈ knots w, z = point v) ∧
    PL.xy (V.project ((64:ℝ) • z)) = u

def Body.lid (D : Body V) (u : PL.Plane) := PL.atLevel u (D.height + 1)

structure Body.Traced (D : Body V) : Prop where
  top : ∀ u, D.lid u ∈ D.regular ↔ ∃ e ∈ edges w, rim V e u
  nonempty : ∀ e ∈ edges w, ∃ u, rim V e u
  agrees : ∀ {c} (F : D.Color c) e, e ∈ edges w → ∀ u, rim V e u →
    ∀ m : D.lid u ∈ D.regular, F.val (atom m) = hue c e
  three : ∀ {c} (F : D.Color c) i, F.val i < 3
end Ordinary

open Ordinary
namespace Aligned
variable (h : Aligned A) (V : View w) (b : Bordered A)

include b in
theorem edge_open {e : Nat} (he : e ∈ edges w) {z : XYZ} (hz : z ∈ line (endpoints w e)) :
    (64:ℝ) • z ∈ h.common.regularAt false ↔ ¬ ∃ v ∈ knots w, z = point v := by
  have t := h.common.vertices false b (show z ∈ drawing w from ⟨_,he,hz⟩)
  obtain ⟨x,hx,_⟩ := h.common.hit false he hz
  exact ⟨fun k m => k.2 (t.mpr m),fun k => ⟨⟨x,hx⟩,fun m => k (t.mp m)⟩⟩

theorem body_top (ds : List Nat) (u : PL.Plane) :
    (h.body V b ds).lid u ∈ (h.body V b ds).regular ↔ ∃ e ∈ edges w, rim V e u := by
  let H := h.common
  constructor
  · intro m
    have v : Crush.squash (H.baseHeight V) (PL.atLevel u (H.baseHeight V + 1)) ∈
        H.faceRegion V := m.2
    change PL.atLevel u (Crush.level (H.baseHeight V) (H.baseHeight V + 1)) ∈ H.faceRegion V at v
    rw [Crush.mid (by linarith) (by linarith)] at v
    obtain ⟨x,k,t⟩ := v
    have y : (H.half false).pt x ∈ H.regularAt false :=
      (H.regular_image false).subset ⟨_,k,rfl⟩
    have g := (H.plane_top V x).mp (congrArg PL.up t)
    obtain ⟨z,⟨e,he,hz⟩,a⟩ := g
    rw [← a] at y
    exact ⟨e,he,z,hz,(h.edge_open b he hz).mp y,
      (congrArg (PL.xy ∘ V.project) a).trans (congrArg PL.xy t)⟩
  · rintro ⟨e,he,z,hz,k,rfl⟩
    have t : (64:ℝ) • z ∈ dilate 64 (drawing w) := ⟨_,⟨e,he,hz⟩,rfl⟩
    exact (H.half_interval V t ((h.edge_open b he hz).mpr k) (u:=1) (by norm_num) le_rfl).choose

theorem body_traced (ds : List Nat) : (h.body V b ds).Traced := by
  refine ⟨h.body_top V b ds,?_,?_,?_⟩
  · intro e he
    exact ⟨_,_,middle_mem _,(h.edge_open b he (middle_mem _)).mp
      (h.common.midpoint false b he),rfl⟩
  · rintro c F e he _ ⟨z,hz,v,rfl⟩ m
    have L : h.incoming V c F.val := F.property
    exact L.2 _ he _ hz ((h.edge_open b he hz).mpr v) m
  · intro c F i
    have k := ((h.legal_iff false _ b c).mp ((h.incoming_iff V b _).mp
      (show h.incoming V c F.val from F.property))).1
    obtain ⟨x,rfl⟩ := (h.common.halfParts V).surjective i
    exact h.three false b k x

end Aligned
end
end JFlat.Disk.Spherical.Fixed
