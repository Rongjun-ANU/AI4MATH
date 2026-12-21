/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.DirectGram
import JFlat.TileTransfer

/-! The actual single half after perspective projection and attachment
of its top product collar. Only the one-unit collar is present here. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial
namespace Common
open Crush

variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : Nat}
  (H : Common w a ts d s n) (V : View w)

def sheet := range (H.slab V).straighten.pt
def faceRegion := (H.belowPlane V).pt '' H.smooth
def planarHalf := H.sheet V ∩ squash (H.baseHeight V) ⁻¹' H.faceRegion V

theorem sheet_iff (x : XYZ) :
    x ∈ H.sheet V ↔ PL.up x ≤ H.baseHeight V + 1 ∧
      squash (H.baseHeight V) x ∈ range (H.belowPlane V).pt := by
  let h := H.baseHeight V
  let B := H.slab V
  have cut (u : PL.up x ≤ h + 1) : B.straighten.toSurface.slice (PL.up x) =
      (H.belowPlane V).slice (level h (PL.up x)) := by
    rcases lt_or_ge (PL.up x) h with l|l
    · rw [old_slice B l,low l.le]
      exact shifted _ _ _
    · rw [new_slice B l u,mid l (by linarith),H.plane_slice]
  have test : x ∈ H.sheet V ↔ PL.xy x ∈ B.straighten.toSurface.slice (PL.up x) := Iff.rfl
  rw [test]
  constructor
  · intro k
    have u : PL.up x ≤ h + 1 := by
      obtain ⟨v,e⟩ := k
      have bound := (B.straighten.level v).2
      rw [e] at bound
      exact bound
    rw [cut u] at k
    exact ⟨u,k⟩
  · rintro ⟨u,t⟩
    rw [cut u]
    exact t

theorem cut_fiber {y : XYZ} (hy : y ∈ range (H.belowPlane V).pt) :
    IsConnected (H.sheet V ∩ squash (H.baseHeight V) ⁻¹' {y}) := by
  let h := H.baseHeight V
  have side : PL.up y ≤ 0 := by
    obtain ⟨v,rfl⟩ := hy
    exact H.plane_side V v
  have eq : H.sheet V ∩ squash h ⁻¹' {y} = {x | PL.up x ≤ h + 1} ∩ squash h ⁻¹' {y} := by
    ext x
    change (x ∈ H.sheet V ∧ squash h x = y) ↔ (PL.up x ≤ h + 1 ∧ squash h x = y)
    rw [H.sheet_iff]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,t.2.symm ▸ hy⟩,t.2⟩⟩
  rw [eq]
  obtain ⟨u,v,z⟩ := y
  change z ≤ 0 at side
  rcases side.eq_or_lt with rfl|l
  · have e : {x | PL.up x ≤ h + 1} ∩ squash h ⁻¹' {(u,v,0)} =
        (fun k => (u,v,k)) '' Icc h (h+1) := by
      ext x
      obtain ⟨p,q,z⟩ := x
      simp [squash,PL.atLevel,PL.xy,PL.up,interval_iff,Prod.ext_iff]
      constructor
      · grind
      · rintro ⟨i,⟨a,b⟩,e⟩
        grind
    rw [e]
    exact (isConnected_Icc (by linarith : h ≤ h+1)).image _ (by fun_prop)
  · have e : {x | PL.up x ≤ h + 1} ∩ squash h ⁻¹' {(u,v,z)} = {(u,v,h+z)} := by
      ext x
      obtain ⟨p,q,k⟩ := x
      simp [squash,PL.atLevel,PL.xy,PL.up,Prod.ext_iff,inverse_neg l]
      grind
    rw [e]
    exact isConnected_singleton

theorem half_contract : Collapse (H.sheet V) (squash (H.baseHeight V))
    (range (H.belowPlane V).pt) := by
  refine ⟨isCompact_range (H.slab V).straighten.cont,Crush.continuous _,?_,
    fun _ hy => (H.cut_fiber V hy).isPreconnected⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ((H.sheet_iff V x).mp hx).2
  · intro hy
    obtain ⟨x,hx,e⟩ := (H.cut_fiber V hy).nonempty
    exact ⟨x,hx,e⟩

theorem face_subset : H.faceRegion V ⊆ range (H.belowPlane V).pt := image_subset_range _ _

def halfParts : Components (H.regularAt false) ≃ Components (H.planarHalf V) :=
  ((transfer (H.half false).embedded.isEmbedding (H.regular_image false)).symm.trans
    (transfer (H.belowPlane V).embedded.isEmbedding (show (H.belowPlane V).pt '' H.smooth =
      H.faceRegion V from rfl))).trans ((H.half_contract V).components (H.face_subset V))

theorem half_point (x : H.spatial.surface.Dom)
    (hx : (H.half false).pt x ∈ H.regularAt false) :
    (∃ y : ↥(H.planarHalf V), squash (H.baseHeight V) y.val = (H.belowPlane V).pt x) ∧
    ∀ y : ↥(H.planarHalf V), squash (H.baseHeight V) y.val = (H.belowPlane V).pt x →
      H.halfParts V (atom hx) = atom y.property := by
  have h : x ∈ H.smooth := by
    rw [← H.regular_image false] at hx
    obtain ⟨v,k,e⟩ := hx
    exact (H.half false).inj e ▸ k
  have a := transfer_at (H.half false).embedded.isEmbedding (H.regular_image false) h hx
  have hx' : (H.belowPlane V).pt x ∈ H.faceRegion V := ⟨_,h,rfl⟩
  have b := transfer_at (H.belowPlane V).embedded.isEmbedding
    (show (H.belowPlane V).pt '' H.smooth = H.faceRegion V from rfl) h hx'
  constructor
  · obtain ⟨y,k,e⟩ := (H.half_contract V).onto.symm.subset (H.face_subset V hx')
    exact ⟨⟨y,k,show squash _ y ∈ H.faceRegion V from e.symm ▸ hx'⟩,e⟩
  · intro y e
    have f := (H.half_contract V).at_point (H.face_subset V) y.property
    change (H.half_contract V).components (H.face_subset V)
      (transfer (H.belowPlane V).embedded.isEmbedding
        (show (H.belowPlane V).pt '' H.smooth = H.faceRegion V from rfl)
        ((transfer (H.half false).embedded.isEmbedding (H.regular_image false)).symm (atom hx))) = _
    simp only [atom,← a,Equiv.symm_apply_apply]
    have eq : atom hx' = atom (show squash (H.baseHeight V) y.val ∈ H.faceRegion V from y.property.2) := by
      apply Subtype.ext
      simp [atom,e]
    exact (congrArg ((H.half_contract V).components (H.face_subset V)) (b.trans eq)).trans f

end Common
end
end JFlat.Disk.Spherical.Fixed

/-! Boundary colors on the projected incoming half can be tested
directly at the top of its collar. Every regular point of a boundary
edge has the same trace. Its midpoint ensures the test is nonempty. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial Roots
namespace Common
open Crush
variable {w : Web} {a : Table} {ts : Web} {d : Grid} {s : Soup} {n : Nat}
  (H : Common w a ts d s n) (V : View w)

theorem half_interval {z : XYZ} (k : z ∈ dilate 64 (drawing w))
    (hz : z ∈ H.regularAt false) {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 1) :
    ∃ m : H.place V z u ∈ H.planarHalf V, H.halfParts V (atom hz) = atom m := by
  obtain ⟨x,hx⟩ := hz.1
  subst z
  have p := H.half_point V x hz
  have eq : squash (H.baseHeight V) (H.place V ((H.half false).pt x) u) = (H.belowPlane V).pt x := by
    change PL.atLevel (PL.xy ((H.belowPlane V).pt x))
      (level (H.baseHeight V) (H.baseHeight V + u)) = _
    rw [mid (by linarith) (by linarith),← (H.plane_top V x).mpr k]
    rfl
  obtain ⟨y,e⟩ := p.1
  have t : (H.belowPlane V).pt x ∈ H.faceRegion V := e ▸ (show
    squash (H.baseHeight V) y.val ∈ H.faceRegion V from y.property.2)
  have a : H.place V ((H.half false).pt x) u ∈ H.sheet V :=
    (H.sheet_iff V _).mpr ⟨add_le_add_right hi _,_,eq.symm⟩
  have m : H.place V ((H.half false).pt x) u ∈ H.planarHalf V :=
    ⟨a,show squash (H.baseHeight V) _ ∈ H.faceRegion V from eq.symm ▸ t⟩
  exact ⟨m,p.2 ⟨_,m⟩ eq⟩
end Common

namespace Aligned
variable {w : Web} {p : Path} {A : Atlas w p} (h : Aligned A) (V : View w)
  {c : Paint}

abbrev FlatParts := Components (h.common.planarHalf V)
def incoming (c : Paint) (F : h.FlatParts V → Nat) :=
  readOn (coords A) A.grid h.common.spatial.surface.pt (h.common.belowPlane V).pt
    (h.common.planarHalf V) (Crush.squash (h.common.baseHeight V)) F ∧
  ∀ e ∈ edges w, ∀ z ∈ line (endpoints w e),
    (64:ℝ) • z ∈ h.common.regularAt false →
    ∀ m : h.common.place V ((64:ℝ) • z) 1 ∈ h.common.planarHalf V, F (atom m) = hue c e

theorem incoming_iff (b : Bordered A) (F : h.FlatParts V → Nat) :
    h.incoming V c F ↔ h.Admissible false c (F ∘ h.common.halfParts V) := by
  rw [incoming,h.legal_iff false _ b]
  refine and_congr (h.reads_iff false _ _ _ _ _ ?_) ?_
  · intro i x v
    have q := h.common.half_point V x (h.pressed_part false i x v)
    exact ⟨q.1,fun y u => congrArg F (q.2 y u)⟩
  · constructor
    · intro r e he
      have v := h.common.midpoint false b he
      have k : (64:ℝ) • middle (endpoints w e) ∈ dilate 64 (drawing w) :=
        ⟨_,⟨_,he,middle_mem _⟩,rfl⟩
      obtain ⟨m,t⟩ := h.common.half_interval V k v (u:=1) (by norm_num) le_rfl
      rw [← h.on_edge false he (middle_mem _) v,Function.comp_apply,t]
      exact r e he _ (middle_mem _) v m
    · intro r e he z hz v m
      have k : (64:ℝ) • z ∈ dilate 64 (drawing w) := ⟨_,⟨_,he,hz⟩,rfl⟩
      obtain ⟨_,t⟩ := h.common.half_interval V k v (u:=1) (by norm_num) le_rfl
      exact (congrArg F t.symm).trans ((h.on_edge false he hz v _).trans (r e he))

abbrev Incoming (c : Paint) := {F // h.incoming V c F}

def restriction (b : Bordered A) :
    h.Incoming V c ≃ {f // h.Admissible false c f} where
  toFun F := ⟨_,(h.incoming_iff V b _).mp F.property⟩
  invFun f := ⟨f.val ∘ (h.common.halfParts V).symm,(h.incoming_iff V b _).mpr (by
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using f.property)⟩
  left_inv F := by
    apply Subtype.ext
    funext x
    exact congrArg F.val ((h.common.halfParts V).apply_symm_apply x)
  right_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg f.val ((h.common.halfParts V).symm_apply_apply x)

def incomingTerms (b : Bordered A) (hc : c ∈ (enumerate w).toList) (ds : List Nat) :
    Fin (record ds (read A.sheets c)).length ≃ h.Incoming V c :=
  (h.terms false hc ds).trans (h.restriction V b).symm

end Aligned
end
end JFlat.Disk.Spherical.Fixed

/-! Read the three retained Euler counts from the regular half and
the marked colors from its collar, before choosing a second half. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial Roots
namespace Aligned
variable {w : Web} {p : Path} {A : Atlas w p} (h : Aligned A) (V : View w)
  (b : Bordered A) {c : Paint}

theorem half_read (F : h.Incoming V c) (i : Page A.grid) :
    F.property.1.choose i.val =
      h.pageTint false (F.val ∘ h.common.halfParts V) i.val := by
  obtain ⟨x,v⟩ := h.inhabited_part i
  obtain ⟨⟨y,e⟩,k⟩ := F.property.1.choose_spec.2 i x v
  have a := h.common.half_point V x (h.pressed_part false i x v)
  rw [h.page_color false i x v,Function.comp_apply]
  exact (k y e).trans (congrArg F.val (a.2 y e)).symm

theorem half_count (F : h.Incoming V c) (k : Nat) :
    Retain.pageEuler A.grid F.property.1.choose k =
      subEuler A.grid (h.inks false c (F.val ∘ h.common.halfParts V)) k := by
  apply Retain.read_pages
  intro i
  rw [h.half_read V F i,h.ink_change false _ c (h.placed.cells.owners _ i.property)]
  rfl

include b in
theorem point_mark (i : Nat) (hi : i ∈ A.sheets.marks) (n : Nat) :
    ∃ m : h.common.place V (onRim w A.sheets i) (intervalSlot n) ∈ h.common.planarHalf V,
      ∀ F : h.FlatParts V → Nat, F (atom m) = h.inks false #[] (F ∘ h.common.halfParts V) i := by
  obtain ⟨x,l⟩ := h.marked_edge false b i hi
  have r := (A.checked.components.reach i ((entries A.checked.domain).2.2 i hi)).1
  have k : onRim w A.sheets i ∈ dilate 64 (drawing w) := ⟨_,⟨_,r,middle_mem _⟩,rfl⟩
  obtain ⟨m,e⟩ := h.common.half_interval V k x (slot n).1.le (slot n).2.le
  exact ⟨m,fun F => (congrArg F e.symm).trans (l (F ∘ h.common.halfParts V))⟩

def markedColor (b : Bordered A) (F : h.FlatParts V → Nat) (i : Nat) : Nat :=
  if hi : i ∈ A.sheets.marks then F (atom (h.point_mark V b i hi 0).choose) else 0

theorem mark_ink (F : h.FlatParts V → Nat) {i : Nat} (hi : i ∈ A.sheets.marks) :
    h.markedColor V b F i = h.inks false c (F ∘ h.common.halfParts V) i := by
  rw [markedColor,dite_eq_left hi,h.ink_change false _ c ((entries A.checked.domain).2.2 i hi)]
  exact (h.point_mark V b i hi 0).choose_spec F

def halfSpot (b : Bordered A) (ds : List Nat) (n : Fin (owners A.sheets.marks ds).length) :
    ↥(h.common.planarHalf V) :=
  ⟨_,(h.point_mark V b _ (owner_in (List.get_mem _ n)) n.val).choose⟩

theorem marked_interior (ds : List Nat) (n : Fin (owners A.sheets.marks ds).length) :
    h.common.baseHeight V < PL.up (h.halfSpot V b ds n).val ∧
    PL.up (h.halfSpot V b ds n).val < h.common.baseHeight V + 1 := by
  change _ < h.common.baseHeight V + intervalSlot n.val ∧
    h.common.baseHeight V + intervalSlot n.val < _
  constructor <;> linarith [(slot n.val).1,(slot n.val).2]

theorem separate_marks (ds : List Nat) : (List.ofFn (h.halfSpot V b ds)).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j eq
  have t : h.common.baseHeight V + intervalSlot i.val =
      h.common.baseHeight V + intervalSlot j.val := congrArg PL.up (congrArg Subtype.val eq)
  exact Fin.ext (different (add_left_cancel t))

theorem all_marks {ds : List Nat} (len : A.sheets.marks.length = ds.length) :
    (List.ofFn (h.halfSpot V b ds)).length = ds.sum := by
  rw [List.length_ofFn,owner_count len]

def readHalf (b : Bordered A) (ds : List Nat) (F : h.Incoming V c) : Term :=
  let e := Retain.pageEuler A.grid F.property.1.choose
  ⟨e 0,e 1,e 2,(A.sheets.marks.map (h.markedColor V b F.val)).zip ds⟩

theorem readHalf_dots {K : Type} [Field K] (r : Roots K) (ds : List Nat) (F : h.Incoming V c) :
    ((List.ofFn (h.halfSpot V b ds)).map fun x => r.w ^ F.val (atom x.property)).prod =
      r.dotsValue (h.readHalf V b ds F).dots := by
  refine dot_product r A.sheets.marks ds (h.markedColor V b F.val) (h.halfSpot V b ds)
    (fun x => F.val (atom x.property)) ?_
  intro n
  have m := owner_in (List.get_mem (owners A.sheets.marks ds) n)
  rw [h.mark_ink V b (c:=#[]) F.val m]
  exact (h.point_mark V b _ m n.val).choose_spec F.val

theorem readHalf_eq (ds : List Nat) (F : h.Incoming V c) :
    h.readHalf V b ds F = h.cellTerm false c ds ((h.restriction V b) F).val := by
  have e := List.map_congr_left (l:=A.sheets.marks)
    (fun _ hi => h.mark_ink V b (c:=c) F.val hi)
  simp only [readHalf,cellTerm,h.half_count,e]
  rfl

def halfCards (b : Bordered A) (hc : c ∈ (enumerate w).toList) (ds : List Nat) :=
  List.ofFn fun i => h.readHalf V b ds (h.incomingTerms V b hc ds i)

theorem halfCards_eq (hc : c ∈ (enumerate w).toList) (ds : List Nat) :
    h.halfCards V b hc ds = h.cellsOf false hc ds := by
  simp only [halfCards,cellsOf,h.readHalf_eq,incomingTerms,Equiv.trans_apply,Equiv.apply_symm_apply]

end Aligned
end
end JFlat.Disk.Spherical.Fixed
