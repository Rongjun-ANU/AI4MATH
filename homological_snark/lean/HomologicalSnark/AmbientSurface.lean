import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Field.ZMod

/-! Singular homology with binary coefficients on an actual closed surface.
The local homology system and its compact-manifold comparison are from TauCeti.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set TauCeti

namespace HomologicalSnark.SurfaceTopology

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev F₂ := ZMod 2
abbrev coeff := ModuleCat.of F₂ F₂
noncomputable abbrev H₁ (X : TopCat.{0}) :=
  (((singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff).obj X)

private theorem binary_line_aut {A : Type} [AddCommGroup A] [Module F₂ A]
    (e : A ≃ₗ[F₂] F₂) (g : A ≃ₗ[F₂] A) (z : A) : g z = z := by
  rcases eq_or_ne z 0 with rfl | nz
  · exact map_zero g
  have nonzero_one : ∀ t : F₂, t ≠ 0 → t = 1 := by decide
  have left : g z ≠ 0 := by simpa only [map_zero] using g.injective.ne nz
  apply e.injective
  exact (nonzero_one _ (by simpa only [map_zero] using e.injective.ne left)).trans
    (nonzero_one _ (by simpa only [map_zero] using e.injective.ne nz)).symm

variable (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace Plane M]

theorem plane_dim : Module.finrank ℝ Plane = 2 := by simp [Plane]

/-- A closed connected surface has one singular fundamental class over the
binary field. Transport fixes the unique nonzero element in each local
homology group, including along orientation-reversing loops. -/
theorem surface_local_bijective (x : M) :
    Function.Bijective ((localHomologySystemCone coeff M Plane 2).π.app (FundamentalGroupoid.mk x)) := by
  classical
  let p := FundamentalGroupoid.mk x
  let L := localHomologySystem coeff M Plane 2
  let e := localHomologySingletonLinearEquiv coeff plane_dim (LinearEquiv.refl F₂ F₂) x
  refine ⟨localHomologySystemCone_π_app_injective coeff plane_dim p, fun z => ?_⟩
  apply (mem_range_localHomologySystemCone_π_app_iff coeff plane_dim p z).2
  intro g
  exact binary_line_aut e (L.mapIso (asIso g)).toLinearEquiv z

noncomputable def surface_modTwo_top_iso :
    (((singularHomologyFunctor (ModuleCat.{0} F₂) 2).obj coeff).obj (TopCat.of M)) ≅ coeff := by
  classical
  let x : M := Classical.choice (inferInstance : Nonempty M)
  let p := FundamentalGroupoid.mk x
  haveI : IsIso ((localHomologySystemCone coeff M Plane 2).π.app p) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (surface_local_bijective M x)
  haveI : IsIso ((TopPair.ofSubset ((univ : Set M)ᶜ : Set (TopCat.of M))).singularHomologyπ coeff 2) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (singularHomologyπ_compl_univ_bijective M coeff 2)
  let a := asIso ((TopPair.ofSubset ((univ : Set M)ᶜ : Set (TopCat.of M))).singularHomologyπ coeff 2)
  let b := asIso ((localHomologySystemCone coeff M Plane 2).π.app p)
  exact a ≪≫ b ≪≫
    singularHomologyComplSingletonIsoOfFinrankEq coeff (chartAt Plane x) (mem_chart_source Plane x)
      (show Module.finrank ℝ Plane = 1 + 1 from plane_dim)

/-- The singular Betti numbers in degrees zero and two equal one and all
degrees above two vanish. No face walks or finite CW presentation are inputs. -/
theorem surface_modTwo_end_betti :
    Module.finrank F₂ (((singularHomologyFunctor (ModuleCat.{0} F₂) 0).obj coeff).obj (TopCat.of M)) = 1 ∧
    Module.finrank F₂ (((singularHomologyFunctor (ModuleCat.{0} F₂) 2).obj coeff).obj (TopCat.of M)) = 1 ∧
    ∀ k, 2 < k → IsZero (((singularHomologyFunctor (ModuleCat.{0} F₂) k).obj coeff).obj (TopCat.of M)) := by
  let _ := ChartedSpace.locallyPathConnectedSpace Plane M
  let _ : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact ⟨(asIso ((TopCat.of M).singularHomology₀ε coeff)).toLinearEquiv.finrank_eq.trans
      (Module.finrank_self F₂),
    (surface_modTwo_top_iso M).toLinearEquiv.finrank_eq.trans (Module.finrank_self F₂),
    fun _ h => isZero_singularHomology_of_compactSpace (M := M) coeff plane_dim h⟩

/-- Euler characteristic and the first singular Betti number when a finite CW
homotopy type is available. -/
theorem surface_modTwo_euler [FiniteCWType M] :
    eulerChar M = 2 - (Module.finrank F₂ (H₁ (TopCat.of M)) : ℤ) := by
  have e := eulerChar_eq_one_sub_finrank_add_finrank (E := Plane) M F₂ plane_dim
  rw [(surface_modTwo_end_betti M).2.1] at e
  exact e.trans (by push_cast; ring)

end HomologicalSnark.SurfaceTopology

end
