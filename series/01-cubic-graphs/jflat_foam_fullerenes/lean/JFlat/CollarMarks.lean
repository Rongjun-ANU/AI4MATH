/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.CollaredParts
import JFlat.ClosedCells

/-! Every dot owner reaches the web. The corresponding vertical
interval in the product collar supplies regular interior points
with exactly the recorded color for every assignment. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial

namespace Common
variable {w : Web} {a a' : Table} {ts ts' : Web} {d d' : Grid} {s s' : Soup} {n n' : Nat}
  (H : Common w a ts d s n) (G : Common w a' ts' d' s' n') (V : View w)

def place (V : View w) (z : XYZ) (u : ℝ) :=
  PL.atLevel (PL.xy (V.project z)) (H.baseHeight V + u)

theorem on_interval {z : XYZ} (k : z ∈ dilate 64 (drawing w)) (hz : z ∈ H.joinedRegular G)
    {u : ℝ} (lo : 0 ≤ u) (hi : u ≤ 2) :
    ∃ m : H.place V z u ∈ H.collaredRegular G V, H.changeOfParts G V (atom hz) = atom m := by
  have b := k
  rw [← H.boundary false] at b
  obtain ⟨x,hx⟩ := b.1
  let q : (H.glued G).Dom := Quot.mk _ (.inl x)
  have old : (H.glued G).pt q = z := hx
  have pre : q ∉ H.omitted G := by
    intro t
    have r : (H.glued G).pt q ∈ H.seamsAt false ∪ G.seamsAt true :=
      (H.old_omit G).subset (mem_image_of_mem _ t)
    exact hz.2 (old ▸ r)
  have image : (H.pressed G V).pt q ∈ H.planarRegular G V :=
    (H.after G V).subset (mem_image_of_mem _ pre)
  have zero : PL.up (V.project z) = 0 := by
    rw [← hx] at k ⊢
    exact (H.plane_top V x).mpr k
  have same : Crush.squash (H.baseHeight V) (H.place V z u) = (H.pressed G V).pt q := by
    change PL.atLevel (PL.xy (V.project z))
      (Crush.level (H.baseHeight V) (H.baseHeight V + u)) = V.project ((H.half false).pt x)
    rw [Crush.mid (by linarith) (by linarith),hx,← zero]
    rfl
  have a : H.place V z u ∈ range (H.stacked G V).pt := by
    change PL.xy (V.project z) ∈ (H.stacked G V).toSurface.slice (H.baseHeight V + u)
    rw [stacked,Crush.join_plane _ _ (by linarith) (by linarith)]
    exact ⟨z,k,rfl⟩
  have v : Crush.squash (H.baseHeight V) (H.place V z u) ∈ H.planarRegular G V :=
    same.symm ▸ image
  have m := (H.regular_eq G V).symm.subset ⟨a,v⟩
  refine ⟨m,?_⟩
  have t : (H.glued G).pt q ∈ H.joinedRegular G := old.symm ▸ hz
  have e : atom t = atom hz := Subtype.ext (congrArg (connectedComponentIn _) old)
  have f : atom v = atom image := Subtype.ext (congrArg (connectedComponentIn _) same)
  rw [changeOfParts,Equiv.trans_apply,← e,H.project_at G V q pre t image,← f]
  exact H.added_at G V m v

end Common

variable {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q} {h : Aligned A} {g : Aligned B}

def onRim (w : Web) (s : Soup) (i : Nat) :=
  (64:ℝ) • middle (endpoints w (along s i))

theorem Aligned.marked_edge (h : Aligned A) (o : Bool) (b : Bordered A) (i : Nat)
    (hi : i ∈ A.sheets.marks) :
    ∃ x : onRim w A.sheets i ∈ h.common.regularAt o, ∀ f : h.Parts o → Nat,
      f (atom x) = h.inks o #[] f i := by
  have a := (entries A.checked.domain).2.2 i hi
  have r := A.checked.components.reach i a
  have t := h.common.midpoint o b r.1
  refine ⟨t,fun f => ?_⟩
  erw [h.on_edge o r.1 (middle_mem _) t f]
  have u := (A.checked.components.lift _ r.1).1
  simp only [Aligned.trace,Aligned.inks,paint,dite_eq_left u,dite_eq_left a]
  exact congrArg (f ∘ h.regions o) (Graph.connected A.checked.components.physical r.2)

def intervalSlot (n : Nat) : ℝ := 1 / ((n:ℝ)+2)

theorem slot (n : Nat) : 0 < intervalSlot n ∧ intervalSlot n < 1 := by
  have h : (0:ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
  have p : 0 < (n:ℝ)+2 := by linarith
  exact ⟨one_div_pos.mpr p,(div_lt_one p).mpr (by linarith)⟩

theorem different : Function.Injective intervalSlot := by
  intro n m eq
  simp only [intervalSlot,one_div,inv_inj,add_left_inj] at eq
  exact_mod_cast eq

namespace Cut
variable (M : Cut h g) (V : View w)

def carried (F : IsColor h g) : Components (h.common.collaredRegular g.common V) → Nat :=
  F ∘ (h.common.changeOfParts g.common V).symm

def dotLeft (i n : Nat) := h.common.place V (onRim w A.sheets i) (intervalSlot n)
def dotRight (i n : Nat) := h.common.place V (onRim w B.sheets i) (2-intervalSlot n)

theorem first_dot (i : Nat) (hi : i ∈ A.sheets.marks) (n : Nat) :
    ∃ x : dotLeft (h:=h) V i n ∈ h.common.collaredRegular g.common V, ∀ F : IsColor h g,
      carried V F (atom x) = h.inks false #[] (M.left F) i := by
  obtain ⟨x,m⟩ := h.marked_edge false M.first i hi
  have r := (A.checked.components.reach i ((entries A.checked.domain).2.2 i hi)).1
  have k : onRim w A.sheets i ∈ dilate 64 (drawing w) := ⟨_,⟨_,r,middle_mem _⟩,rfl⟩
  obtain ⟨y,e⟩ := h.common.on_interval g.common V k (M.cover.inl x) (slot n).1.le
    (by linarith [(slot n).2])
  refine ⟨y,fun F => ?_⟩
  change F ((h.common.changeOfParts g.common V).symm (atom y)) = _
  rw [← e,Equiv.symm_apply_apply,← m]
  simp only [left,Function.comp_apply,push_atom]

theorem second_dot (i : Nat) (hi : i ∈ B.sheets.marks) (n : Nat) :
    ∃ x : dotRight (h:=h) (B:=B) V i n ∈ h.common.collaredRegular g.common V, ∀ F : IsColor h g,
      carried V F (atom x) = g.inks true #[] (M.right F) i := by
  obtain ⟨x,m⟩ := g.marked_edge true M.second i hi
  have r := (B.checked.components.reach i ((entries B.checked.domain).2.2 i hi)).1
  have k : onRim w B.sheets i ∈ dilate 64 (drawing w) := ⟨_,⟨_,r,middle_mem _⟩,rfl⟩
  obtain ⟨y,e⟩ := h.common.on_interval g.common V k (M.cover.inr x)
    (u:=2-intervalSlot n) (by linarith [(slot n).2]) (by linarith [(slot n).1])
  refine ⟨y,fun F => ?_⟩
  change F ((h.common.changeOfParts g.common V).symm (atom y)) = _
  rw [← e,Equiv.symm_apply_apply,← m]
  simp only [right,Function.comp_apply,push_atom]

end Cut
end
end JFlat.Disk.Spherical.Fixed
