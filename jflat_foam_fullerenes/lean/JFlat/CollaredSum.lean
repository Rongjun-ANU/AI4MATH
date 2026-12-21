/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.CollarMarks
import JFlat.CutList

/-! The full list over component assignments on a reflected, collared
planar double, with seam legality and Euler incidence transported from
the original pages. The dot colors are read at regular collar points. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Roots

variable {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q}
  {h : Aligned A} {g : Aligned B} {b : Bool} {K : Type} [Field K]

namespace Cut
variable (M : Cut h g) (V : View w)

theorem separate_left (i : Nat → Nat) :
    Function.Injective (fun n => dotLeft (h:=h) V (i n) n) := by
  intro n m e
  exact different (add_left_cancel (show h.common.baseHeight V + intervalSlot n =
    h.common.baseHeight V + intervalSlot m from congrArg PL.up e))

theorem separate_right (i : Nat → Nat) :
    Function.Injective (fun n => dotRight (h:=h) (B:=B) V (i n) n) := by
  intro n m e
  have t : h.common.baseHeight V + (2-intervalSlot n) =
    h.common.baseHeight V + (2-intervalSlot m) := congrArg PL.up e
  exact different (by linarith)

theorem separate_sides (i j n m : Nat) :
    dotLeft (h:=h) V i n ≠ dotRight (h:=h) (B:=B) V j m := by
  intro e
  have t : h.common.baseHeight V + intervalSlot n =
    h.common.baseHeight V + (2-intervalSlot m) := congrArg PL.up e
  linarith [(slot n).2,(slot m).2]

abbrev PlaneColor (M : Cut h g) (V : View w) :=
  {F : Components (h.common.collaredRegular g.common V) → Nat //
    M.valid (F ∘ h.common.changeOfParts g.common V)}

def dress : M.Coloring ≃ M.PlaneColor V where
  toFun F := ⟨carried V F.val,by
    simpa only [carried,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
      using F.property⟩
  invFun G := ⟨G.val ∘ h.common.changeOfParts g.common V,G.property⟩
  left_inv F := by
    apply Subtype.ext
    funext x
    exact congrArg F.val ((h.common.changeOfParts g.common V).symm_apply_apply x)
  right_inv G := by
    apply Subtype.ext
    funext x
    exact congrArg G.val ((h.common.changeOfParts g.common V).apply_symm_apply x)

def painted := M.colors.map (M.dress V).toEmbedding

theorem exhaustive (G : M.PlaneColor V) : G ∈ M.painted V :=
  Finset.mem_map.mpr ⟨_,M.all _,(M.dress V).apply_symm_apply G⟩

def firstSample (G : M.PlaneColor V) (i : Nat) : Nat :=
  if hi : i ∈ A.sheets.marks then G.val (atom (M.first_dot V i hi i).choose) else 0

def secondSample (G : M.PlaneColor V) (i : Nat) : Nat :=
  if hi : i ∈ B.sheets.marks then G.val (atom (M.second_dot V i hi i).choose) else 0

def readPlane (ds es : List Nat) (G : M.PlaneColor V) : Term :=
  let F := (M.dress V).symm G
  ⟨M.joinedEuler F 0,M.joinedEuler F 1,M.joinedEuler F 2,
    (A.sheets.marks.map (M.firstSample V G)).zip ds ++
    (B.sheets.marks.map (M.secondSample V G)).zip es⟩

theorem record_eq (ds es : List Nat) (F : M.Coloring) :
    M.readPlane V ds es (M.dress V F) = M.closedCells ds es F := by
  have a : A.sheets.marks.map (M.firstSample V (M.dress V F)) =
      A.sheets.marks.map (h.inks false #[] (M.left F.val)) := by
    apply List.map_congr_left
    intro i hi
    rw [firstSample,dite_eq_left hi]
    exact (M.first_dot V i hi i).choose_spec F.val
  have b : B.sheets.marks.map (M.secondSample V (M.dress V F)) =
      B.sheets.marks.map (g.inks true #[] (M.right F.val)) := by
    apply List.map_congr_left
    intro i hi
    rw [secondSample,dite_eq_left hi]
    exact (M.second_dot V i hi i).choose_spec F.val
  simp only [readPlane,Equiv.symm_apply_apply,a,b,closedCells]

def planeList (ds es : List Nat) :=
  (M.painted V).toList.map (M.readPlane V ds es)

theorem permutation (ds es : List Nat) :
    (M.planeList V ds es).Perm (M.closedList ds es) := by
  have k : (M.painted V).toList.Perm (M.colors.toList.map (M.dress V)) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList _).map (M.dress V).injective)).mpr
    intro x
    exact iff_of_true (Finset.mem_toList.mpr (M.exhaustive V x))
      (List.mem_map.mpr ⟨_,Finset.mem_toList.mpr (M.all _),(M.dress V).apply_symm_apply x⟩)
  unfold planeList closedList
  have u := k.map (M.readPlane V ds es)
  simpa only [List.map_map,Function.comp_def,M.record_eq] using u

theorem plane_split (d : (w.flatMap labels).Perm (edges w ++ edges w)) (ds es : List Nat) :
    (M.planeList V ds es).Perm
      (Roots.cut (enumerate w).size (inventory A ds) (inventory B es)) :=
  (M.permutation V ds es).trans (M.split d ds es)

theorem plane_sum (r : Roots K) (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (hq : q ∈ paths w b) (ds es : List Nat) :
    ∑ F ∈ M.painted V, r.closedTerm (M.readPlane V ds es F) =
    ((enumerate w).toList.map fun c =>
      r.val ((Word.mk p ds).value c) * r.val ((Word.mk q es).value c)).sum := by
  rw [← M.evaluation r hw hp hq ds es,painted,Finset.sum_map]
  exact Finset.sum_congr rfl fun F _ => congrArg r.closedTerm (M.record_eq V ds es F)

end Cut

theorem marked_collared_sum (r : Roots K) (hw : (w,b) ∈ marked) :
    ∃ V : View w, ∀ p ∈ paths w b, ∀ q ∈ paths w b,
      ∃ (A : Atlas w p) (B : Atlas w q) (h : Aligned A) (g : Aligned B) (M : Cut h g),
        let C := h.common.stacked g.common V
        PL.Polygonal V.diagram ∧ C.toSurface.flat ∧ IsClosedEmbedding C.pt ∧
        (∀ G, G ∈ M.painted V) ∧ ∀ ds es : List Nat,
        (M.planeList V ds es).Perm
          (Roots.cut (enumerate w).size (inventory A ds) (inventory B es)) ∧
        ∑ F ∈ M.painted V, r.closedTerm (M.readPlane V ds es F) =
          ((enumerate w).toList.map fun c =>
            r.val ((Word.mk p ds).value c) * r.val ((Word.mk q es).value c)).sum := by
  obtain ⟨V⟩ := View.marked_view hw
  refine ⟨V,fun p hp q hq => ?_⟩
  obtain ⟨A,h⟩ := marked_aligned hw hp
  obtain ⟨B,g⟩ := marked_aligned hw hq
  let M := marked_cut hw hp hq h g
  exact ⟨A,B,h,g,M,h.common.polygonal V,PL.Band.stack_flat (h.common.collar_flat V)
    (PL.Surface.flip (g.common.collar_flat V) _),PL.Surface.embedded _,M.exhaustive V,
    fun ds es => ⟨M.plane_split V (edge_twice hw) ds es,M.plane_sum V r hw hp hq ds es⟩⟩

end
end JFlat.Disk.Spherical.Fixed
