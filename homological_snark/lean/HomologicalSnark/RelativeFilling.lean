import HomologicalSnark.FaceDegrees
import HomologicalSnark.GraphRealization

/-! Lifting a vanishing graph cycle and restricting the lift.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits Set AlgebraicTopology TauCeti
noncomputable section
namespace HomologicalSnark.Singular
open SurfaceTopology (supportH res)
open Presentation

variable {X : TopCat.{0}} {G : Presentation m} (J : Incidence G)
  (g : realization J ⟶ X)

def placed {B : Set X} (sub : B ⊆ (range g)ᶜ) :
    realization J ⟶ TopCat.of (Bᶜ : Set X) :=
  TopCat.ofHom ⟨fun a => ⟨g a,fun h => sub h (mem_range_self a)⟩,
    g.hom.continuous.subtype_mk _⟩

abbrev boundaryAt {Y : TopCat.{0}} (B : Set Y) :=
  (TopPair.ofSubset (Bᶜ : Set Y)).singularHomologyδ coeff 2 1

def Lifts (x : G.Cycle) (z : supportH (range g)ᶜ 2) : Prop :=
  boundaryAt (Y := X) (range g)ᶜ z =
    factorClass ((graphDrawing J).map (placed J g (Subset.refl _))) x

theorem lifts_iff (x : G.Cycle) :
    (∃ z, Lifts J g x z) ↔ factorClass ((graphDrawing J).map g) x = 0 := by
  let P := TopPair.ofSubset ((range g)ᶜᶜ : Set X)
  let P₀ := (graphDrawing J).map (placed J g (Subset.refl _))
  let f := ((singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff).map P.map
  have eq : f (factorClass P₀ x) = factorClass ((graphDrawing J).map g) x :=
    factorClass_natural P₀ P.map x
  rw [← eq]
  change factorClass P₀ x ∈ LinearMap.range (P.singularHomologyδ coeff 2 1).hom ↔
    factorClass P₀ x ∈ LinearMap.ker f.hom
  exact iff_of_eq (congrArg (fun p => factorClass P₀ x ∈ p)
    (P.singularHomology_exact_subspace coeff 2 1).moduleCat_range_eq_ker)

theorem restrict_filling [T2Space X] [ChartedSpace SurfaceTopology.Plane X] [CompactSpace X]
    [ConnectedSpace X] {x : G.Cycle} {z : supportH (range g)ᶜ 2} (lift : Lifts J g x z)
    {K : Set X} (sub : K ⊆ (range g)ᶜ) (compact : IsCompact K) (c : F₂)
    (eq : ∀ t y, y ∈ K → y ∈ EmbeddingFaces.region (range g) t →
      SurfaceTopology.faceDegree t z = c) :
    factorClass ((graphDrawing J).map (placed J g sub)) x = 0 := by
  obtain ⟨w,hw⟩ := SurfaceTopology.constant_on_compact sub compact z c eq
  let P := TopPair.ofSubset ((range g)ᶜᶜ : Set X)
  let Q := TopPair.ofSubset (Kᶜ : Set X)
  let R := TopPair.ofSubset ((univ : Set X)ᶜ : Set X)
  let j : P ⟶ Q := TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.mpr sub)
  let i : R ⟶ Q := TopPair.ofSubsetMap (𝟙 X) (compl_subset_compl.mpr (subset_univ K))
  let P₀ := (graphDrawing J).map (placed J g (Subset.refl _))
  have natural : factorClass ((graphDrawing J).map (placed J g sub)) x =
      (Q.singularHomologyδ coeff 2 1 rfl) (res sub 2 z) := by
    have h := ConcreteCategory.congr_hom (TopPair.singularHomologyδ_naturality coeff j 2 1) z
    change (((singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff).map (TopPair.Hom.snd j))
      (boundaryAt (Y := X) (range g)ᶜ z) = _ at h
    rw [show boundaryAt (Y := X) (range g)ᶜ z = factorClass P₀ x from lift] at h
    exact (factorClass_natural P₀ (TopPair.Hom.snd j) x).symm.trans h
  rw [natural,hw]
  obtain ⟨a,ha⟩ := (singularHomologyπ_compl_univ_bijective X coeff 2).2 w
  rw [← ha]
  have h := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality i coeff 2) a
  change (Q.singularHomologyδ coeff 2 1 rfl) ((R.singularHomologyπ coeff 2 ≫
    TopPair.singularHomologyMap i coeff 2) a) = _
  refine (congrArg (Q.singularHomologyδ coeff 2 1 rfl) h.symm).trans ?_
  exact ConcreteCategory.congr_hom (Q.singularHomologyπ_comp_singularHomologyδ coeff 2 1)
    ((SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst i)) coeff 2) a)

end HomologicalSnark.Singular
end
