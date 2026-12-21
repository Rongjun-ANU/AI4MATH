/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.ClosedCells

/-! The list identity required by the closing argument, preserving
multiplicities before summing or evaluating in a field. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Roots

theorem enumerate_indices {α : Type} [Inhabited α] (cs : Array α) :
    (List.range cs.size).map (fun i => cs[i]!) = cs.toList := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have u : i < cs.size := by simpa using hj
  rw [List.getElem_map,List.getElem_range,Array.getElem_toList,getElem!_pos cs i u]

theorem skip_empty {α β : Type} (ys : List β) (test : β → Bool) (f : β → List α)
    (zero : ∀ y ∈ ys, test y = false → f y = []) :
    (ys.filter test).flatMap f = ys.flatMap f := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have r := ih fun z h => zero z (List.mem_cons_of_mem _ h)
    cases t : test y with
    | true => simp [t,r]
    | false => simp [t,r,zero _ List.mem_cons_self t]

theorem split_index {α β γ : Type} {xs : List α} {ys : List β}
    (a : xs.Nodup) (b : ys.Nodup) {f : α → β} (inj : Function.Injective f)
    (mem : ∀ x, f x ∈ ys) (onto : ∀ x, x ∈ xs)
    (v : α → γ) (u : β → List γ) (one : ∀ x, u (f x) = [v x])
    (zero : ∀ y ∈ ys, y ∉ range f → u y = []) :
    (xs.map v).Perm (ys.flatMap u) := by
  classical
  let test := fun y => decide (y ∈ range f)
  have k : (xs.map f).Perm (ys.filter test) := by
    apply (List.perm_ext_iff_of_nodup (a.map inj) (b.filter _)).mpr
    intro y
    constructor
    · intro m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact List.mem_filter.mpr ⟨mem x,decide_eq_true ⟨x,rfl⟩⟩
    · intro h
      obtain ⟨x,rfl⟩ := of_decide_eq_true (List.mem_filter.mp h).2
      exact List.mem_map.mpr ⟨x,onto x,rfl⟩
  have e := k.flatMap_right u
  have no (y) (hy : y ∈ ys) (ht : test y = false) := zero y hy (of_decide_eq_false ht)
  rw [skip_empty ys test u no,List.flatMap_map] at e
  have r : xs.flatMap (fun a => u (f a)) = xs.map v := by
    rw [List.map_eq_flatMap]
    exact List.flatMap_congr fun x _ => one x
  rwa [r] at e

variable {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q}
  {h : Aligned A} {g : Aligned B} {b : Bool} {K : Type} [Field K]

def sheetList (A : Atlas w p) (ds : List Nat) (c : Paint) := record ds (read A.sheets c)

def inventory (A : Atlas w p) (ds : List Nat) : Fibers :=
  fun i => sheetList A ds (enumerate w)[i]!

def overColor (A : Atlas w p) (B : Atlas w q) (ds es : List Nat) (c : Paint) :=
  (sheetList A ds c).flatMap fun x => (sheetList B es c).map x.attach

theorem inventory_cut (A : Atlas w p) (B : Atlas w q) (ds es : List Nat) :
    Roots.cut (enumerate w).size (inventory A ds) (inventory B es) =
      (enumerate w).toList.flatMap (overColor A B ds es) := by
  rw [← enumerate_indices,List.flatMap_map]
  rfl

theorem overColor_eq (h : Aligned A) (g : Aligned B) {c : Paint}
    (hc : c ∈ (enumerate w).toList) (ds es : List Nat) :
    overColor A B ds es c = paired h g hc ds es := by
  rw [overColor,sheetList,sheetList,A.checked.agrees _ hc,B.checked.agrees _ hc,
    paired,physical_eq,physical_eq]

namespace Cut
variable (M : Cut h g)

def closedList (ds es : List Nat) := M.colors.toList.map (M.closedCells ds es)

theorem split (d : (w.flatMap labels).Perm (edges w ++ edges w)) (ds es : List Nat) :
    (M.closedList ds es).Perm
      (Roots.cut (enumerate w).size (inventory A ds) (inventory B es)) := by
  rw [inventory_cut]
  apply split_index M.colors.nodup_toList (List.Nodup.of_map _ M.full.distinct)
    M.code_injective (fun x => (M.boundary x).property) (fun x => Finset.mem_toList.mpr (M.all x))
  · intro F
    rw [M.cellular d,code,overColor_eq h g (M.boundary F).property,M.once]
  · intro c hc hn
    rw [overColor_eq h g hc,M.empty ds es hc hn]

theorem closed_even (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) (hq : q ∈ paths w b)
    (ds es : List Nat) : ∀ z ∈ M.closedList ds es, z.even := by
  intro z hz
  obtain ⟨F,_,rfl⟩ := List.mem_map.mp hz
  rw [M.cellular (edge_twice hw)]
  exact M.even hw hp hq ds es F

theorem scalar_evaluation (r : Roots K) (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (hq : q ∈ paths w b) (ds es : List Nat) :
    ((M.closedList ds es).map r.closedTerm).sum =
      scalar (enumerate w).size (r.entriesOf (inventory A ds)) (r.entriesOf (inventory B es)) :=
  r.cut_formula (M.split (edge_twice hw) ds es) (M.closed_even hw hp hq ds es)

end Cut
end
end JFlat.Disk.Spherical.Fixed
