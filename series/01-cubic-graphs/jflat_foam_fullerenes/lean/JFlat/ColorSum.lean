/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.CrossingColors
import JFlat.MatchedPair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Reindex the evaluation by all the colors on the connected
components of the glued regular locus. -/
namespace JFlat.Disk.Spherical.Fixed.Cut
noncomputable section
open Set Roots

variable {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q}
  {h : Aligned A} {g : Aligned B} {b : Bool} {c : Paint} (M : Cut h g)
  {K : Type} [Field K]

def code (F : M.Coloring) : Paint := (M.boundary F).val

theorem code_injective : Function.Injective M.code :=
  Subtype.val_injective.comp M.injective

theorem finite : Finite M.Coloring := by
  let : Finite (Labeling w) := (List.finite_toSet (enumerate w).toList).to_subtype
  exact Finite.of_injective _ M.injective

def colors : Finset M.Coloring :=
  letI := @Fintype.ofFinite M.Coloring M.finite
  Finset.univ

theorem all (F : M.Coloring) : F ∈ M.colors := by
  let _ := @Fintype.ofFinite M.Coloring M.finite
  exact Finset.mem_univ F

theorem occurs (hc : c ∈ (enumerate w).toList) :
    c ∈ range M.code ↔ (∃ f, h.Admissible false c f) ∧ (∃ k, g.Admissible true c k) := by
  constructor
  · rintro ⟨F,rfl⟩
    exact ⟨⟨_,(M.restricts F).1⟩,⟨_,(M.restricts F).2⟩⟩
  · rintro ⟨⟨f,hf⟩,⟨k,hk⟩⟩
    obtain ⟨F,⟨l,r⟩,_⟩ := M.paste hf hk
    have u : M.valid F := by
      rw [valid,l,r]
      exact ⟨((h.legal_iff false f M.first c).mp hf).1,((g.legal_iff true k M.second c).mp hk).1⟩
    have v : M.fits F c := by rw [fits,l,r]; exact ⟨hf,hk⟩
    have e := (M.restriction ⟨F,u⟩).unique (M.restricts ⟨F,u⟩)
      (show M.fits (⟨F,u⟩ : M.Coloring).val (⟨c,hc⟩ : Labeling w).val from v)
    exact ⟨⟨F,u⟩,congrArg Subtype.val e⟩

def term (ds es : List Nat) (F : M.Coloring) :=
  (h.cellTerm false (M.code F) ds (M.left F.val)).attach
    (g.cellTerm true (M.code F) es (M.right F.val))

theorem once (ds es : List Nat) (F : M.Coloring) :
    paired h g (M.boundary F).property ds es = [M.term ds es F] := by
  have v := M.restricts F
  rw [paired,physical_eq,physical_eq,
    ← A.checked.agrees _ (M.boundary F).property,← B.checked.agrees _ (M.boundary F).property,
    h.term_eq false ds _ v.1,g.term_eq true es _ v.2]
  rfl

theorem empty (ds es : List Nat) (hc : c ∈ (enumerate w).toList) (e : c ∉ range M.code) :
    paired h g hc ds es = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp ht
  obtain ⟨j,hj,_⟩ := List.mem_map.mp hv
  obtain ⟨a,_⟩ := List.mem_ofFn.mp hi
  obtain ⟨b,_⟩ := List.mem_ofFn.mp hj
  exact e ((M.occurs hc).mpr
    ⟨⟨_,((h.terms false hc ds) a).property⟩,⟨_,((g.terms true hc es) b).property⟩⟩)

theorem reindex (f : M.Coloring → K) (v : Paint → K)
    (agree : ∀ F, f F = v (M.code F))
    (zero : ∀ c ∈ (enumerate w).toList, c ∉ range M.code → v c = 0) :
    ∑ F ∈ M.colors, f F = ((enumerate w).toList.map v).sum := by
  classical
  have nodup := List.Nodup.of_map _ M.full.distinct
  have sub : M.colors.image M.code ⊆ (enumerate w).toList.toFinset := by
    intro c hc
    obtain ⟨F,_,rfl⟩ := Finset.mem_image.mp hc
    exact List.mem_toFinset.mpr (M.boundary F).property
  rw [← List.sum_toFinset v nodup,← Finset.sum_subset sub,Finset.sum_image M.code_injective.injOn]
  · exact Finset.sum_congr rfl (fun F _ => agree F)
  · intro c hc hn
    apply zero c (List.mem_toFinset.mp hc)
    rintro ⟨F,rfl⟩
    exact hn (Finset.mem_image.mpr ⟨F,M.all F,rfl⟩)

theorem geometric_sum (r : Roots K) (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (hq : q ∈ paths w b) (ds es : List Nat) :
    ∑ F ∈ M.colors, r.closedTerm (M.term ds es F) =
      ((enumerate w).toList.map fun c =>
        r.val ((Word.mk p ds).value c) * r.val ((Word.mk q es).value c)).sum := by
  apply M.reindex
  · intro F
    have k := product r pairs_replay hw hp hq h g (M.boundary F).property ds es
    rw [M.once,List.map_singleton,List.sum_singleton] at k
    exact k
  · intro c hc hn
    have k := product r pairs_replay hw hp hq h g hc ds es
    rw [M.empty ds es hc hn,List.map_nil,List.sum_nil] at k
    exact k.symm

theorem even (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) (hq : q ∈ paths w b)
    (ds es : List Nat) (F : M.Coloring) : (M.term ds es F).even :=
  paired_even pairs_replay hw hp hq h g (M.boundary F).property ds es _
    (by rw [M.once]; exact List.mem_singleton_self _)

end
end JFlat.Disk.Spherical.Fixed.Cut
