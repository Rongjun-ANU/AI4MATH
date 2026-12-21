/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.ColorSum
import JFlat.CountLaw
import JFlat.WebCount

/-! Closed cellular records at the cubic-root specialization. The
inclusion-exclusion term is computed on the common, unsplit web. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Roots

variable {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q}
  {h : Aligned A} {g : Aligned B} {b : Bool} {K : Type} [Field K]

theorem bounded_edge {f : Nat → Nat} (t : Exhaust.Tait w f) {e} (he : e ∈ edges w) : f e < 3 := by
  have m : e ∈ w.flatMap labels := List.mem_eraseDups.mp
    ((List.mergeSort_perm (w.flatMap labels).eraseDups (· ≤ ·)).mem_iff.mp he)
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp m
  have a := t v hv
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1

theorem Aligned.three (h : Aligned A) (o : Bool) (m : Bordered A)
    {f : h.Parts o → Nat} (l : h.legal o f) (C : h.Parts o) : f C < 3 := by
  obtain ⟨Q,rfl⟩ := (h.facets o).surjective C
  induction Q using Quot.inductionOn with
  | _ i =>
    have k := bounded_edge (h.traced o f m l) i.property
    simp only [Aligned.trace,Aligned.inks,paint,
      dite_eq_left (A.checked.components.lift _ i.property).1] at k
    exact k

namespace Cut
variable (M : Cut h g)

theorem three (F : M.Coloring) (C : Whole h g) : F.val C < 3 := by
  obtain ⟨_,x,hx,rfl⟩ := C
  change F.val (atom hx) < 3
  rcases M.cover.union.subset hx with hs|ht
  · have k := h.three false M.first F.property.1 (atom hs)
    rwa [left,Function.comp_apply,push_atom] at k
  · have k := g.three true M.second F.property.2 (atom ht)
    rwa [right,Function.comp_apply,push_atom] at k

def joinedEuler (F : M.Coloring) (k : Nat) : Int :=
  subEuler A.grid (h.inks false #[] (M.left F.val)) k +
  subEuler B.grid (g.inks true #[] (M.right F.val)) k -
  webEuler w (h.trace false (M.left F.val)) k

def closedCells (ds es : List Nat) (F : M.Coloring) : Term :=
  ⟨M.joinedEuler F 0,M.joinedEuler F 1,M.joinedEuler F 2,
    ((A.sheets.marks.map (h.inks false #[] (M.left F.val))).zip ds) ++
    ((B.sheets.marks.map (g.inks true #[] (M.right F.val))).zip es)⟩

theorem cellular (d : (w.flatMap labels).Perm (edges w ++ edges w))
    (ds es : List Nat) (F : M.Coloring) : M.closedCells ds es F = M.term ds es F := by
  have t := h.traced false _ M.first F.property.1
  have z (k) (hk : k < 3) := web_zero d t hk
  rw [term,h.cell_independent,g.cell_independent]
  simp only [closedCells,joinedEuler,z 0 (by decide),z 1 (by decide),z 2 (by decide),
    sub_zero,Term.attach,Aligned.cellTerm]

theorem evaluation (r : Roots K) (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (hq : q ∈ paths w b) (ds es : List Nat) :
    ∑ F ∈ M.colors, r.closedTerm (M.closedCells ds es F) =
      ((enumerate w).toList.map fun c =>
        r.val ((Word.mk p ds).value c) * r.val ((Word.mk q es).value c)).sum := by
  simp_rw [M.cellular (edge_twice hw)]
  exact M.geometric_sum r hw hp hq ds es

end Cut

theorem marked_closed_sum (r : Roots K) (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (hq : q ∈ paths w b) :
    ∃ (A : Atlas w p) (B : Atlas w q) (h : Aligned A) (g : Aligned B) (M : Cut h g),
      (h.common.glued g.common).flat ∧
      (∀ F : M.Coloring, F ∈ M.colors ∧ ∀ C, F.val C < 3) ∧
      ∀ ds es : List Nat, (∀ F, (M.closedCells ds es F).even) ∧
        ∑ F ∈ M.colors, r.closedTerm (M.closedCells ds es F) =
          ((enumerate w).toList.map fun c =>
            r.val ((Word.mk p ds).value c) * r.val ((Word.mk q es).value c)).sum := by
  obtain ⟨A,h⟩ := marked_aligned hw hp
  obtain ⟨B,g⟩ := marked_aligned hw hq
  let M := marked_cut hw hp hq h g
  refine ⟨A,B,h,g,M,(h.common.closed_pair g.common).2.1,
    fun F => ⟨M.all F,M.three F⟩,fun ds es => ⟨fun F => ?_,M.evaluation r hw hp hq ds es⟩⟩
  rw [M.cellular (edge_twice hw)]
  exact M.even hw hp hq ds es F

end
end JFlat.Disk.Spherical.Fixed
