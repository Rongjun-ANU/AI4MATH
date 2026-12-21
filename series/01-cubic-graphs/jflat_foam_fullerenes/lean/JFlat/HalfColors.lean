/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.HalfComponents

/-! A term is indexed by an actual coloring of the components on
either side of the common web. Its three Euler entries are computed
on the subdivided pages, edges and vertices. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Radial Roots

variable {w : Web} {p : Path} {b : Bool} {A : Atlas w p} {c : Paint}

namespace Aligned
variable (h : Aligned A) (o : Bool)

abbrev Parts (h : Aligned A) (o : Bool) := Components (h.common.regularAt o)

def regions : Region A.sheets ≃ h.Parts o :=
  (h.common.spatial.facets A.checked.components.physical).trans (h.common.carry o)

def facets : Facet w p ≃ h.Parts o :=
  let m := A.checked.components
  (Equiv.mk m.place m.read m.left m.right).trans (h.regions o)

def inks (c : Paint) (f : h.Parts o → ℕ) :=
  paint A.sheets c (f ∘ h.regions o)

theorem at_point (i : Page A.grid) (x : h.common.spatial.surface.Dom)
    (u : Part (coords A) i (h.common.spatial.surface.pt x)) :
    (h.regions o (Quot.mk _ (h.placed.cells.project i))).val =
      connectedComponentIn (h.common.regularAt o) ((h.common.half o).pt x) := by
  have k := h.common.spatial.on_page A.checked.components.physical u
  have g : h.common.spatial.surface.pt x ∈ regular (coords A) A.grid := ⟨i,u⟩
  have v : h.common.spatial.facets A.checked.components.physical
      (Quot.mk _ (h.placed.cells.project i)) = ⟨_,h.common.spatial.surface.pt x,g,rfl⟩ :=
    Subtype.ext k
  simp only [regions,Equiv.trans_apply,v]
  exact h.common.carry_at o x g

def Admissible (c : Paint) (f : h.Parts o → ℕ) :=
  (∀ v ∈ A.sheets.top, h.inks o c f v.2 = hue c v.1) ∧
  ∀ l ∈ A.grid.seams, rainbow (h.inks o c f) l

theorem extends_iff (f : h.Parts o → ℕ) :
    h.Admissible o c f ↔ Extends A.sheets c (f ∘ h.regions o) := by
  change _ ↔ restricts A.sheets c (h.inks o c f) = true ∧
    A.sheets.seams.all (tricolor (h.inks o c f)) = true
  simp only [Admissible,restricts,List.all_eq_true,beq_iff_eq]
  refine and_congr Iff.rfl ⟨fun r i hi => ?_,fun r l hl => ?_⟩
  · exact (sorted_colors _ _).mp
      (r _ (h.placed.seams.mem_iff.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (h.placed.seams.mem_iff.mp hl)
    exact (sorted_colors _ _).mpr (r v hv)

theorem coloring (hc : c ∈ (enumerate w).toList) (f : h.Parts o → ℕ) :
    h.Admissible o c f ↔ Agrees w p c (f ∘ h.facets o) :=
  (h.extends_iff o f).trans (A.pulls_back hc)

def colorEquiv (hc : c ∈ (enumerate w).toList) :
    {f // h.Admissible o c f} ≃ {g // Agrees w p c g} where
  toFun f := ⟨_,(h.coloring o hc _).mp f.property⟩
  invFun g := ⟨g.val ∘ (h.facets o).symm,(h.coloring o hc _).mpr (by
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using g.property)⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg f.val ((h.facets o).apply_symm_apply x)
  right_inv g := by
    apply Subtype.ext
    funext x
    exact congrArg g.val ((h.facets o).symm_apply_apply x)

def terms (hc : c ∈ (enumerate w).toList) (ds : List ℕ) :
    Fin (record ds (read A.sheets c)).length ≃ {f // h.Admissible o c f} :=
  ((A.index ds c).trans (A.colorEquiv hc)).trans (h.colorEquiv o hc).symm

def cellTerm (c : Paint) (ds : List ℕ) (f : h.Parts o → ℕ) : Term :=
  let col := h.inks o c f
  ⟨subEuler A.grid col 0,subEuler A.grid col 1,subEuler A.grid col 2,
    (A.sheets.marks.map col).zip ds⟩

theorem term_eq (ds : List ℕ) (f : h.Parts o → ℕ) (u : h.Admissible o c f) :
    record ds (read A.sheets c) = [h.cellTerm o c ds f] := by
  rw [value A.checked.components ((h.extends_iff o f).mp u)]
  simp [record,cellTerm,subdivision h.incidence,inks]

theorem indexed (hc : c ∈ (enumerate w).toList) (ds : List ℕ)
    (i : Fin (record ds (read A.sheets c)).length) :
    (record ds (read A.sheets c)).get i =
      h.cellTerm o c ds ((h.terms o hc ds) i).val := by
  have e := h.term_eq o ds _ ((h.terms o hc ds) i).property
  have m := List.get_mem (record ds (read A.sheets c)) i
  exact List.mem_singleton.mp (e ▸ m : (record ds (read A.sheets c)).get i ∈
    [h.cellTerm o c ds ((h.terms o hc ds) i).val])

end Aligned

theorem marked_half_evaluation {K : Type} [Field K] (r : Roots K)
    (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) :
    ∃ (A : Atlas w p) (h : Aligned A), ∀ ds : List ℕ,
      degree A.grid ds = (Word.mk p ds).deg ∧
      ∀ f, Exhaust.Tait w f → ∃ c ∈ (enumerate w).toList,
        (∀ e ∈ edges w, hue c e = f e) ∧
        r.total (record ds (read A.sheets c)) = r.val ((Word.mk p ds).value c) ∧
        ∀ o, ∃ e : Fin (record ds (read A.sheets c)).length ≃ {g // h.Admissible o c g},
          ∀ i, (record ds (read A.sheets c)).get i = h.cellTerm o c ds (e i).val := by
  obtain ⟨A,h⟩ := marked_aligned hw hp
  refine ⟨A,h,fun ds => ⟨graded h.incidence ds,fun f hf => ?_⟩⟩
  obtain ⟨c,hc,k⟩ := (Exhaust.all_eight hw).complete f hf
  exact ⟨c,hc,k,A.evaluation r ds hc,fun o => ⟨h.terms o hc ds,h.indexed o hc ds⟩⟩

end
end JFlat.Disk.Spherical.Fixed
