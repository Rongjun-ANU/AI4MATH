/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.RadialPlacement
import JFlat.SpatialFacets
import JFlat.Registered

/-! Color the connected components of the regular subset of the
radial realization in three-space. Use each triple line of the
subdivision, with order forgotten, for the admissibility test. -/
namespace JFlat.Disk.Spherical
noncomputable section
open Radial

def rainbow (f : ℕ → ℕ) (l : List ℕ) : Prop := (l.map f).Nodup ∧ ∀ i ∈ l, f i < 3

theorem sorted_colors (f : ℕ → ℕ) (v : Vertex) :
    rainbow f ((labels v).mergeSort (· ≤ ·)) ↔ tricolor f v = true := by
  have k := List.mergeSort_perm (labels v) (· ≤ ·)
  unfold rainbow
  rw [(k.map f).nodup_iff]
  have l : (∀ i ∈ (labels v).mergeSort (· ≤ ·), f i < 3) ↔ (∀ i ∈ labels v, f i < 3) :=
    ⟨fun h i hi => h i (k.mem_iff.mpr hi),fun h i hi => h i (k.mem_iff.mp hi)⟩
  have v3 : (∀ i ∈ labels v, f i < 3) ↔ f v.1 < 3 ∧ f v.2.1 < 3 ∧ f v.2.2 < 3 := by
    simp [labels]
  rw [l,v3]
  clear k l v3
  simp only [labels,List.map_cons,List.map_nil,List.nodup_cons,List.nodup_nil,
    tricolor,List.contains_iff_mem,permutations3,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
  grind

variable {w : Web} {p : Path} {A : Atlas w p} {c : Paint} {b : Bool}
namespace Atlas.Placed

theorem spatial (h : A.Placed) : Spatial A.table A.tiles A.grid A.sheets :=
  ⟨h.separated,h.cells,h.vertices⟩

abbrev Objects (A : Atlas w p) := Spatial.Facets A.table A.grid

def components (h : A.Placed) : Region A.sheets ≃ Objects A :=
  h.spatial.facets A.checked.components.physical

def facets (h : A.Placed) : Facet w p ≃ Objects A :=
  let m := A.checked.components
  (Equiv.mk m.place m.read m.left m.right).trans h.components

theorem facet_at (h : A.Placed) (i : Page A.grid) {x : Rays.XYZ} (u : Part A.table i x) :
    (h.components (Quot.mk _ (h.cells.project i))).val =
      connectedComponentIn (regular A.table A.grid) x :=
  h.spatial.on_page _ u

def inks (h : A.Placed) (c : Paint) (f : Objects A → Nat) :=
  paint A.sheets c (f ∘ h.components)

/-- Read the color where the actual point lies, on any incident page. -/
theorem ink_at (h : A.Placed) (i : Page A.grid) (c : Paint) (f : Objects A → Nat)
    {x : Rays.XYZ} (u : Part A.table i x) :
    h.inks c f (A.grid.owner i.val) =
    f ⟨_,x,⟨i,u⟩,rfl⟩ := by
  unfold inks paint
  rw [dite_eq_left (h.cells.owners i.val i.property)]
  exact congrArg f (Subtype.ext (h.facet_at i u))

def Admissible (h : A.Placed) (c : Paint) (f : Objects A → Nat) :=
  (∀ v ∈ A.sheets.top, h.inks c f v.2 = hue c v.1) ∧
  ∀ l ∈ A.grid.seams, rainbow (h.inks c f) l

theorem extends_iff (h : A.Placed) (f : Objects A → Nat) :
    h.Admissible c f ↔ Extends A.sheets c (f ∘ h.components) := by
  change _ ↔ restricts A.sheets c (h.inks c f) = true ∧
    A.sheets.seams.all (tricolor (h.inks c f)) = true
  simp only [Admissible,restricts,List.all_eq_true,beq_iff_eq]
  refine and_congr Iff.rfl ⟨fun r i hi => ?_,fun r l hl => ?_⟩
  · exact (sorted_colors _ _).mp (r _ (h.seams.mem_iff.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (h.seams.mem_iff.mp hl)
    exact (sorted_colors _ _).mpr (r v hv)

theorem coloring_iff (h : A.Placed) (hc : c ∈ (enumerate w).toList) (f : Objects A → Nat) :
    h.Admissible c f ↔ Agrees w p c (f ∘ h.facets) :=
  (h.extends_iff f).trans (A.pulls_back hc)

def colorEquiv (h : A.Placed) (hc : c ∈ (enumerate w).toList) :
    {f // h.Admissible c f} ≃ {f // Agrees w p c f} where
  toFun f := ⟨_,(h.coloring_iff hc _).mp f.property⟩
  invFun g := ⟨g.val ∘ h.facets.symm,(h.coloring_iff hc _).mpr (by
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using g.property)⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change f.val (h.facets (h.facets.symm x)) = f.val x
    rw [Equiv.apply_symm_apply]
  right_inv g := by
    apply Subtype.ext
    funext x
    change g.val (h.facets.symm (h.facets x)) = g.val x
    rw [Equiv.symm_apply_apply]

theorem exactly_one (h : A.Placed) (hc : c ∈ (enumerate w).toList) :
    accepts p c = true ↔ ∃! f, h.Admissible c f := by
  rw [extension_iff A.active_edges]
  constructor
  · rintro ⟨f,hf⟩
    let g := (h.colorEquiv hc).symm ⟨f,hf⟩
    refine ⟨g.val,g.property,fun z hz => ?_⟩
    have v : (⟨z,hz⟩ : {y // h.Admissible c y}) = g :=
      (h.colorEquiv hc).injective (Subtype.ext (extension_unique
        ((h.colorEquiv hc) ⟨z,hz⟩).property ((h.colorEquiv hc) g).property))
    exact congrArg Subtype.val v
  · rintro ⟨f,hf,_⟩
    exact ⟨_,(h.coloring_iff hc f).mp hf⟩

theorem counts (h : A.Placed) {f : Objects A → Nat} (hc : c ∈ (enumerate w).toList)
    (u : h.Admissible c f) :
    sewn p c = some (#[chi A.sheets (h.inks c f) 0,chi A.sheets (h.inks c f) 1,
      chi A.sheets (h.inks c f) 2],(A.sheets.marks.map (h.inks c f)).toArray) :=
  (A.checked.agrees c hc).symm.trans (value A.checked.components ((h.extends_iff _).mp u))

def terms (h : A.Placed) (hc : c ∈ (enumerate w).toList) (ds : List Nat) :
    Fin (Roots.record ds (read A.sheets c)).length ≃ {f // h.Admissible c f} :=
  ((A.index ds c).trans (A.colorEquiv hc)).trans (h.colorEquiv hc).symm

end Atlas.Placed

theorem spatial_evaluation {K : Type} [Field K] (r : Roots K)
    (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) :
    ∃ (A : Atlas w p) (h : A.Placed), ∀ f, Exhaust.Tait w f →
      ∃ c ∈ (enumerate w).toList, (∀ e ∈ edges w, hue c e = f e) ∧
        (accepts p c = true ↔ ∃! g, h.Admissible c g) ∧
        ∀ ds, Nonempty (Fin (Roots.record ds (read A.sheets c)).length ≃
          {g // h.Admissible c g}) ∧
          r.total (Roots.record ds (read A.sheets c)) = r.val ((Word.mk p ds).value c) := by
  obtain ⟨A,h⟩ := marked_placement hw hp
  refine ⟨A,h,fun f hf => ?_⟩
  obtain ⟨c,hc,eq⟩ := (Exhaust.all_eight hw).complete f hf
  exact ⟨c,hc,eq,h.exactly_one hc,fun ds => ⟨⟨h.terms hc ds⟩,A.evaluation r ds hc⟩⟩

end
end JFlat.Disk.Spherical
