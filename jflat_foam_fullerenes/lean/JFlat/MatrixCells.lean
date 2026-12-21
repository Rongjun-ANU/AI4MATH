/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.CutList
import JFlat.Measured

/-! A homogeneous sum can have many disk words with repeated
records. Expand before cutting and keep each occurrence. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Roots

theorem swap_lists {α β γ : Type} (a : List α) (b : List β) (f : α → β → List γ) :
    (a.flatMap fun x => b.flatMap (f x)).Perm (b.flatMap fun y => a.flatMap fun x => f x y) := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact ((List.Perm.refl _).append ih).trans (List.flatMap_append_perm _ _ _)

def combined {α : Type} (l : List α) (f : α → Fibers) : Fibers :=
  fun i => l.flatMap fun x => f x i

theorem distribute_cut {α β : Type} (n : Nat) (a : List α) (b : List β)
    (f : α → Fibers) (g : β → Fibers) :
    (a.flatMap fun x => b.flatMap fun y => Roots.cut n (f x) (g y)).Perm
      (Roots.cut n (combined a f) (combined b g)) := by
  let U := fun x y i => (f x i).flatMap fun z => (g y i).map z.attach
  let is := List.range n
  have e := List.Perm.flatMap_left a (fun x _ => swap_lists b is (U x))
  refine e.trans ((swap_lists a is (fun x i => b.flatMap fun y => U x y i)).trans ?_)
  apply List.Perm.flatMap_left
  intro i _
  simp only [combined,List.flatMap_assoc,List.map_flatMap]
  apply List.Perm.flatMap_left
  intro x _
  exact swap_lists b (f x i) (fun y z => (g y i).map z.attach)

variable {w : Web} {b : Bool} {t : Frame} {j : Nat} {e l : Expression}

structure Supported (w : Web) (b : Bool) (e : Expression) : Prop where
  marked : (w,b) ∈ Disk.marked
  paths : ∀ u ∈ e.terms, u.path ∈ JFlat.paths w b
  valid : e.valid w b = true

namespace Supported
variable (P : Supported w b e) (Q : Supported w b l)

abbrev Index (e : Expression) := {u // u ∈ e.terms}

include P in
theorem has_atlas (u : Index e) : ∃ A : Atlas w u.val.path, Aligned A :=
  marked_aligned P.marked (P.paths _ u.property)

def atlas (u : Index e) := (P.has_atlas u).choose
theorem alignment (u : Index e) : Aligned (P.atlas u) := (P.has_atlas u).choose_spec

theorem grading (u : Index e) :
    degree (P.atlas u).grid u.val.dots = e.deg + (if e.divide then 6 else 0) ∧
    u.val.dots ∈ dots (u.val.path.countP fun z => z.r.length == 2) := by
  have k := valid_terms P.valid u.property
  refine ⟨?_,k.2.1⟩
  rw [graded (P.alignment u).incidence]
  change u.val.deg = _
  rw [k.2.2,Expression.deg,sub_add_cancel]

def tableOf (u : Index e) := inventory (P.atlas u) u.val.dots

theorem table_entry (u : Index e) {i} (hi : i < (enumerate w).size) :
    P.tableOf u i = record u.val.dots (Cells.readCells u.val.path (enumerate w)[i]!) := by
  have hc : (enumerate w)[i]! ∈ (enumerate w).toList := by
    rw [getElem!_pos (enumerate w) i hi]
    exact Array.getElem_mem_toList hi
  have hp := P.paths _ u.property
  rw [tableOf,inventory,sheetList,(P.atlas u).checked.agrees _ hc,
    (Cells.cell_formula P.marked hp hc).2,((all_supports P.marked hp).2.2 _ hc).1]

theorem table_book (a : Input) (j : Nat) (h : a.colors[j]! = enumerate w)
    {i} (hi : i < (enumerate w).size) :
    combined e.terms.attach P.tableOf i = book a j e i := by
  rw [combined,book,h,pagesOf]
  simp_rw [P.table_entry _ hi]
  simp

theorem cutAt (u : Index e) (v : Index l) : Cut (P.alignment u) (Q.alignment v) :=
  marked_cut P.marked (P.paths _ u.property) (Q.paths _ v.property) _ _

def closed (u : Index e) (v : Index l) :=
  (P.cutAt Q u v).closedList u.val.dots v.val.dots

def records := e.terms.attach.flatMap fun u => l.terms.attach.flatMap fun v => P.closed Q u v

theorem records_perm (a : Input) (j : Nat) (h : a.colors[j]! = enumerate w) :
    (P.records Q).Perm (Roots.cut a.colors[j]!.size (book a j e) (book a j l)) := by
  rw [h]
  have x := List.Perm.flatMap_left e.terms.attach fun u _ =>
    List.Perm.flatMap_left l.terms.attach fun v _ =>
      (P.cutAt Q u v).split (edge_twice P.marked) u.val.dots v.val.dots
  refine x.trans ((distribute_cut (enumerate w).size _ _ P.tableOf Q.tableOf).trans ?_)
  apply List.Perm.flatMap_left
  intro i hi
  rw [P.table_book a j h (List.mem_range.mp hi),Q.table_book a j h (List.mem_range.mp hi)]

end Supported
end
end JFlat.Disk.Spherical.Fixed
