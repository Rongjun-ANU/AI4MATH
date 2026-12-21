/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.SphereAtlas
import JFlat.TopFacets

namespace JFlat.Disk.Spherical.Atlas
noncomputable section
variable {w : Web} {p : Path} (A : Atlas w p) {c : Paint}

abbrev FacetSpace := RealSheets.Facets A.sheets (positions A.globe).ends
def physical := RealSheets.geometric A.sheets (positions A.globe).ends
def facetEquiv : Facet w p ≃ A.FacetSpace :=
  RealSheets.correspondence A.checked.components (positions A.globe).ends
def Colors (c : Paint) (f : A.FacetSpace → Nat) : Prop :=
  Extends A.sheets c (f ∘ A.physical)

theorem colors_iff (hc : c ∈ (enumerate w).toList) (f : A.FacetSpace → Nat) :
    A.Colors c f ↔ Agrees w p c (f ∘ A.facetEquiv) :=
  A.pulls_back (f:=f ∘ A.physical) hc

def colorEquiv (hc : c ∈ (enumerate w).toList) :
    {f // A.Colors c f} ≃ {f // Agrees w p c f} where
  toFun f := ⟨_,(A.colors_iff hc _).mp f.property⟩
  invFun g := ⟨g.val ∘ A.facetEquiv.symm,(A.colors_iff hc _).mpr (by
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using g.property)⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change f.val (A.facetEquiv (A.facetEquiv.symm x)) = f.val x
    rw [Equiv.apply_symm_apply]
  right_inv g := by
    apply Subtype.ext
    funext x
    change g.val (A.facetEquiv.symm (A.facetEquiv x)) = g.val x
    rw [Equiv.symm_apply_apply]

theorem uniqueness {f g : A.FacetSpace → Nat} (h : A.Colors c f) (k : A.Colors c g) : f = g := by
  have e := unique A.checked.components h k
  funext x
  obtain ⟨i,rfl⟩ := A.physical.surjective x
  exact congrFun e i

theorem exactly_one (hc : c ∈ (enumerate w).toList) :
    accepts p c = true ↔ ∃! f, A.Colors c f := by
  rw [extension_iff A.active_edges]
  constructor
  · rintro ⟨f,hf⟩
    let g := (A.colorEquiv hc).symm ⟨f,hf⟩
    exact ⟨g.val,g.property,fun _ hg => A.uniqueness hg g.property⟩
  · rintro ⟨f,hf,_⟩
    exact ⟨_,(A.colors_iff hc f).mp hf⟩

def onSheets (c : Paint) (f : A.FacetSpace → Nat) :=
  paint A.sheets c (f ∘ A.physical)

theorem counts {f : A.FacetSpace → Nat} (hc : c ∈ (enumerate w).toList)
    (h : A.Colors c f) :
    sewn p c = some (#[chi A.sheets (A.onSheets c f) 0,chi A.sheets (A.onSheets c f) 1,
      chi A.sheets (A.onSheets c f) 2],(A.sheets.marks.map (A.onSheets c f)).toArray) :=
  (A.checked.agrees c hc).symm.trans (value A.checked.components h)

end
end JFlat.Disk.Spherical.Atlas
