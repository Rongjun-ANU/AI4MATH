import HomologicalSnark.ArcHomology
import TauCeti.Algebra.Category.ModuleCat.Finrank
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp

/-! Euler counts for singular homology with support on vertices and edges.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits TauCeti Topology Set Module
open scoped unitInterval

noncomputable section
namespace HomologicalSnark.SurfaceTopology

abbrev Binary := ModuleCat.{0} F₂
abbrev dim (A : Binary) := Module.finrank F₂ A

theorem finite_middle {A B C : Binary} {f : A ⟶ B} {g : B ⟶ C}
    {zero : f ≫ g = 0} (ex : (ShortComplex.mk f g zero).Exact)
    [Module.Finite F₂ A] [Module.Finite F₂ C] : Module.Finite F₂ B := by
  have ker : LinearMap.ker g.hom = LinearMap.range f.hom := ex.moduleCat_range_eq_ker.symm
  have eq : Function.Exact f.hom g.hom.rangeRestrict := by
    apply LinearMap.exact_iff.mpr
    rw [← ker]
    ext x
    simp [LinearMap.mem_ker]
  apply Module.Finite.of_exact eq
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem split_rank {A B C : Binary} {f : A ⟶ B} {g : B ⟶ C}
    {zero : f ≫ g = 0} (ex : (ShortComplex.mk f g zero).Exact)
    [Module.Finite F₂ B] :
    finrank F₂ (LinearMap.range g.hom) + finrank F₂ (LinearMap.range f.hom) = dim B := by
  have eq : LinearMap.range f.hom = LinearMap.ker g.hom := ex.moduleCat_range_eq_ker
  rw [eq]
  exact g.hom.finrank_range_add_finrank_ker

theorem mono_rank {A B : Binary} (f : A ⟶ B) [Mono f] :
    finrank F₂ (LinearMap.range f.hom) = dim A :=
  LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective _).mp (inferInstance : Mono f))

theorem epi_rank {A B : Binary} (f : A ⟶ B) [Epi f] :
    finrank F₂ (LinearMap.range f.hom) = dim B := by
  rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi f)),
    finrank_top]

theorem finite_sub {A B : Binary} (f : A ⟶ B) [Mono f] [Module.Finite F₂ B] :
    Module.Finite F₂ A :=
  Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective _).mp (inferInstance : Mono f))

private theorem five_terms {A B C D E : Binary} {f : A ⟶ B} {g : B ⟶ C}
    {h : C ⟶ D} {i : D ⟶ E} {z₁ : f ≫ g = 0} {z₂ : g ≫ h = 0} {z₃ : h ≫ i = 0}
    (e₁ : (ShortComplex.mk f g z₁).Exact) (e₂ : (ShortComplex.mk g h z₂).Exact)
    (e₃ : (ShortComplex.mk h i z₃).Exact) [Mono f] [Epi i]
    [Module.Finite F₂ B] [Module.Finite F₂ C] [Module.Finite F₂ E] :
    Module.Finite F₂ A ∧ Module.Finite F₂ D ∧ dim A + dim C + dim E = dim B + dim D := by
  haveI := finite_middle e₃
  refine ⟨finite_sub f,this,?_⟩
  have x := split_rank e₁
  have y := split_rank e₂
  have z := split_rank e₃
  rw [mono_rank f] at x
  rw [epi_rank i] at z
  omega

variable {M : Type} [TopologicalSpace M]

/-- The two nonvanishing degrees over a compact graph support are finite.
The index is the alternating sum, not a prescribed ambient Betti number. -/
structure SupportCount (S : Set M) (d : ℤ) : Prop where
  low : IsZero (supportH S 0)
  first : Module.Finite F₂ (supportH S 1)
  top : Module.Finite F₂ (supportH S 2)
  count : (dim (supportH S 2) : ℤ) - dim (supportH S 1) = d

theorem support_empty : SupportCount (∅ : Set M) 0 := by
  have z (n : ℕ) : IsZero (supportH (∅ : Set M) n) := isZero_localHomology_empty coeff n
  haveI (n : ℕ) : Subsingleton (supportH (∅ : Set M) n) := ModuleCat.subsingleton_of_isZero (z n)
  exact ⟨z 0,inferInstance,inferInstance,by
    simp only [dim,ModuleCat.finrank_eq_zero_of_isZero (z 1),ModuleCat.finrank_eq_zero_of_isZero (z 2)]
    ring⟩

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace Plane M]

theorem support_singleton (x : M) : SupportCount {x} 1 := by
  let e := localHomologySingletonLinearEquiv coeff plane_dim (LinearEquiv.refl F₂ F₂) x
  haveI := ModuleCat.subsingleton_of_isZero (point_off x 1 (by decide))
  have top : dim (supportH {x} 2) = 1 := e.finrank_eq.trans (finrank_self F₂)
  refine ⟨point_off x 0 (by decide),inferInstance,Module.Finite.of_injective e.toLinearMap e.injective,?_⟩
  rw [top,show dim (supportH {x} 1) = 0 from ModuleCat.finrank_eq_zero_of_isZero
    (point_off x 1 (by decide))]
  norm_num

/-- The long exact sequence of the open complements gives additivity if
the intersection is a finite collection of vertices. -/
theorem support_union {S T : Set M} (cs : IsClosed S) (ct : IsClosed T) {d e r : ℤ}
    (s : SupportCount S d) (t : SupportCount T e) (a : SupportCount (S ∩ T) r)
    (b : IsZero (supportH (S ∩ T) 1)) : SupportCount (S ∪ T) (d + e - r) := by
  have high : IsZero (supportH (S ∩ T) 3) :=
    isZero_localHomology_of_isCompact coeff plane_dim (cs.inter ct).isCompact (by decide)
  have low := isZero_localHomology_union cs ct s.low t.low b
  haveI := s.first
  haveI := s.top
  haveI := t.first
  haveI := t.top
  haveI := a.top
  have h₁ := TopCat.relativeMayerVietoris_exact₂ coeff (X := TopCat.of M)
    cs.isOpen_compl ct.isOpen_compl 2
  have h₂ := TopCat.relativeMayerVietoris_exact₃ coeff (X := TopCat.of M)
    cs.isOpen_compl ct.isOpen_compl 2 1
  have h₃ := TopCat.relativeMayerVietoris_exact₁ coeff (X := TopCat.of M)
    cs.isOpen_compl ct.isOpen_compl 2 1
  have h₄ := TopCat.relativeMayerVietoris_exact₂ coeff (X := TopCat.of M)
    cs.isOpen_compl ct.isOpen_compl 1
  have mono : Mono (TopCat.relativeMayerVietorisToBiprod coeff (X := TopCat.of M) Sᶜ Tᶜ 2) :=
    TopCat.mono_relativeMayerVietorisToBiprod coeff cs.isOpen_compl ct.isOpen_compl
      (by simpa only [supportH,localHomology,compl_inter] using high)
  have epi : Epi (TopCat.relativeMayerVietorisToBiprod coeff (X := TopCat.of M) Sᶜ Tᶜ 1) :=
    h₄.epi_f ((show IsZero ((TopPair.ofSubset (Sᶜ ∪ Tᶜ : Set (TopCat.of M))).singularHomology coeff 1)
      from by simpa only [supportH,localHomology,compl_inter] using b).eq_of_tgt _ _)
  haveI : Module.Finite F₂ ((TopPair.ofSubset (Sᶜ ∪ Tᶜ : Set (TopCat.of M))).singularHomology coeff 2 : Binary) := by
    rw [← compl_inter]
    exact a.top
  haveI finiteBi (n : ℕ) [Module.Finite F₂ (supportH S n)] [Module.Finite F₂ (supportH T n)] :
      Module.Finite F₂ (supportH S n ⊞ supportH T n : Binary) := by
    let iso := (ModuleCat.biprodIsoProd (supportH S n) (supportH T n)).toLinearEquiv
    exact Module.Finite.of_injective iso.toLinearMap iso.injective
  have result := five_terms h₁ h₂ h₃
  have key : Module.Finite F₂ (supportH (S ∪ T) 2) ∧ Module.Finite F₂ (supportH (S ∪ T) 1) ∧
      dim (supportH (S ∪ T) 2) + dim (supportH (S ∩ T) 2) +
        (dim (supportH S 1) + dim (supportH T 1)) =
      dim (supportH S 2) + dim (supportH T 2) + dim (supportH (S ∪ T) 1) := by
    unfold dim supportH localHomology
    rw [compl_union,compl_inter]
    simpa only [dim,ModuleCat.finrank_biprod] using result
  have az : dim (supportH (S ∩ T) 1) = 0 := ModuleCat.finrank_eq_zero_of_isZero b
  have := s.count
  have := t.count
  have := a.count
  exact ⟨low,key.2.1,key.1,by omega⟩

end HomologicalSnark.SurfaceTopology
end
