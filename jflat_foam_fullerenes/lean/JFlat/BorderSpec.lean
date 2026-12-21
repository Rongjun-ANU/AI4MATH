/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.BorderCheck
import JFlat.HalfColors

namespace JFlat.Disk.Spherical.Fixed
open Radial Rays

structure Border (w : Web) (a : Table) (d : Grid) (s : Soup) (n : Nat) : Prop where
  single : ∀ u ∈ tips d n, u.keys = [u.keys.head!]
  ends : ∀ u ∈ tips d n, ray a u.keys.head! ∈ knots w
  reaches : ∀ v ∈ knots w, ∃ u ∈ tips d n, ray a u.keys.head! = v
  active : ∀ l ∈ d.seams, ∀ i ∈ l, i ∈ s.faces
  seen : ∀ v ∈ w, ∃ l ∈ d.seams, (∀ i ∈ l, (tagOf s i,i) ∈ s.top) ∧
    (l.map (tagOf s)).Perm (labels v)
  clear : ∀ e ∈ edges w, ∀ v ∈ knots w,
    mul 2 v ≠ plus (endpoints w e).1 (endpoints w e).2

variable {w : Web} {p : Path} {a : Table} {d : Grid} {s : Soup} {n : Nat}
  {b : Bool} {A : Atlas w p}

theorem border_of_test (ok : traceTest w a d s n = true) : Border w a d s n := by
  simp only [traceTest,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨k,j⟩,r⟩,m⟩,t⟩,q⟩ := ok
  refine ⟨k,fun u h => j _ (List.mem_map.mpr ⟨u,h,rfl⟩),
    fun v h => List.mem_map.mp (r v h),m,?_,q⟩
  intro v hv
  obtain ⟨l,hl,he⟩ := List.mem_filterMap.mp (t v hv)
  split at he
  · rename_i tags
    simp only [List.all_eq_true,List.contains_iff_mem] at tags
    have e := Option.some.inj he
    refine ⟨l,hl,tags,(List.mergeSort_perm _ (· ≤ ·)).symm.trans ?_⟩
    rw [e]
    exact List.mergeSort_perm _ _
  · contradiction

abbrev Bordered (A : Atlas w p) := Border w (coords A) A.grid A.sheets (top A)

theorem marked_border (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) (A : Atlas w p) :
    Bordered A := by
  have mem : (w,paths w b) ∈ jobs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨(w,b),hw,rfl⟩)
  have t : borderTest w p = true :=
    List.all_eq_true.mp (List.all_eq_true.mp border_replay _ mem) p hp
  rw [borderTest,A.checked.made] at t
  exact border_of_test t

theorem tint {f g : Nat → Nat} {l k : List Nat} (e : (l.map f).Perm (k.map g)) :
    rainbow f l ↔ rainbow g k := by
  refine and_congr e.nodup_iff ⟨?_,?_⟩
  · intro h i hi
    obtain ⟨j,hj,t⟩ := List.mem_map.mp (e.mem_iff.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩))
    exact t ▸ h j hj
  · intro h i hi
    obtain ⟨j,hj,t⟩ := List.mem_map.mp (e.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩))
    exact t ▸ h j hj

namespace Aligned
noncomputable section
variable (h : Aligned A) (o : Bool) (f : h.Parts o → Nat)

theorem finite_parts : Finite (h.Parts o) := by
  let : Finite (Sheet A.sheets) := (List.finite_toSet A.sheets.faces).to_subtype
  let : Finite (Region A.sheets) :=
    Finite.of_surjective (Quot.mk (raw A.sheets).related) Quot.mk_surjective
  exact Finite.of_surjective _ (h.regions o).surjective

def trace (e : Nat) := h.inks o #[] f (wall 0 e)

def legal := ∀ l ∈ A.grid.seams, rainbow (h.inks o #[] f) l

theorem ink_change (c : Paint) {i : Nat} (hi : i ∈ A.sheets.faces) :
    h.inks o c f i = h.inks o #[] f i := by
  simp only [inks,paint,dite_eq_left hi]

theorem ink_trace (v : Pair) (hv : v ∈ A.sheets.top) :
    h.inks o #[] f v.2 = h.trace o f v.1 := by
  have t := A.checked.components.extra _ hv
  have s := A.checked.components.lift _ t.1
  simp only [trace,inks,paint,dite_eq_left t.2.1,dite_eq_left s.1]
  exact congrArg (f ∘ h.regions o) (Graph.connected A.checked.components.physical t.2.2)

theorem traced (m : Bordered A) (k : h.legal o f) : Exhaust.Tait w (h.trace o f) := by
  apply (Exhaust.local_iff _ _).mpr
  intro v hv
  apply List.contains_iff_mem.mp
  apply (sorted_colors (h.trace o f) v).mp
  obtain ⟨l,hl,t,e⟩ := m.seen _ hv
  refine (tint ?_).mp (k l hl)
  have r := (e.trans (List.mergeSort_perm _ (· ≤ ·)).symm).map (h.trace o f)
  rw [List.map_map] at r
  exact (List.map_congr_left (l:=l) (fun i hi => h.ink_trace o f (tagOf A.sheets i,i)
    (t _ hi))) ▸ r

theorem legal_iff (m : Bordered A) (c : Paint) :
    h.Admissible o c f ↔ h.legal o f ∧ ∀ e ∈ edges w, h.trace o f e = hue c e := by
  have eq (l) (hl : l ∈ A.grid.seams) :
      rainbow (h.inks o c f) l ↔ rainbow (h.inks o #[] f) l :=
    tint (List.Perm.of_eq (List.map_congr_left (fun i u => h.ink_change o f c (m.active l hl i u))))
  constructor
  · rintro ⟨t,k⟩
    refine ⟨fun l hl => (eq l hl).mp (k l hl),fun e he => ?_⟩
    have em := A.checked.components.lift _ he
    rw [trace,← h.ink_change o f c em.1]
    exact t _ em.2.1
  · rintro ⟨k,t⟩
    refine ⟨fun v hv => ?_,fun l hl => (eq l hl).mpr (k l hl)⟩
    have u := A.checked.components.extra _ hv
    rw [h.ink_change o f c u.2.1,h.ink_trace o f v hv,t _ u.1]

end
end Aligned
end JFlat.Disk.Spherical.Fixed
