import HomologicalSnark.EmbeddingFaces
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homeomorph.Lemmas

/-! Singular homology of the open complement of a cellularly embedded graph.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Topology ContinuousMap

namespace HomologicalSnark.Singular.EmbeddingFaces

/-- In degree zero the summands are indexed by the actual faces, including
when their number has not yet been proved finite. -/
noncomputable def complement_zero_iso {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {A : Set X} (closed : IsClosed A) :
    (((singularHomologyFunctor (ModuleCat.{0} F₂) 0).obj coeff).obj (TopCat.of (Aᶜ : Set X))) ≅
      ∐ (fun _ : Face A => coeff) := by
  let _ := closed.isOpen_compl.locallyPathConnectedSpace
  exact (TopCat.of (Aᶜ : Set X)).singularHomology₀Iso coeff ≪≫
    (sigmaConst.obj coeff).mapIso (connectedComponentsEquivZerothHomotopy (X := (Aᶜ : Set X))).symm.toIso

private noncomputable def planes_homotopy (J : Type) :
    (Σ _ : J, Plane) ≃ₕ (Σ _ : J, Unit) := by
  let u := Homeomorph.uniqueProd Unit Plane
  let e : (Σ _ : J, Unit × Plane) ≃ₜ (Σ _ : J, Plane) :=
    { toEquiv := Equiv.sigmaCongrRight (fun _ => u.toEquiv)
      continuous_toFun := continuous_sigma fun _ => continuous_sigmaMk.comp u.continuous
      continuous_invFun := continuous_sigma fun _ => continuous_sigmaMk.comp u.symm.continuous }
  let distrib : (Σ _ : J, Unit) × Plane ≃ₜ (Σ _ : J, Unit × Plane) := Homeomorph.sigmaProdDistrib
  let h := (ContinuousMap.HomotopyEquiv.refl (Σ _ : J, Unit)).prodCongr (ContractibleSpace.hequiv_unit Plane).some
  exact ((distrib.trans e).symm.toHomotopyEquiv.trans h).trans (Homeomorph.prodUnique _ Unit).toHomotopyEquiv

private noncomputable def homology_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} F₂) n).obj coeff).obj (TopCat.of X)) ≅
      (((singularHomologyFunctor (ModuleCat.{0} F₂) n).obj coeff).obj (TopCat.of Y)) := by
  let H := (singularHomologyFunctor (ModuleCat.{0} F₂) n).obj coeff
  let f := TopCat.ofHom e.toFun
  let g := TopCat.ofHom e.invFun
  have fg : TopCat.Homotopy (f ≫ g) (𝟙 _) := e.left_inv.some
  have gf : TopCat.Homotopy (g ≫ f) (𝟙 _) := e.right_inv.some
  refine ⟨H.map f,H.map g,?_,?_⟩
  · rw [← H.map_comp, ← H.map_id]
    exact fg.congr_homologyMap_singularChainComplexFunctor coeff n
  · rw [← H.map_comp, ← H.map_id]
    exact gf.congr_homologyMap_singularChainComplexFunctor coeff n

/-- A complement consisting of open disks has no positive-degree singular
homology. Contracting each disk to its centre works for any number of faces. -/
theorem complement_positive_zero {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    {A : Set X} (closed : IsClosed A) (disks : ∀ t : Face A, region A t ≃ₜ Plane)
    {n : ℕ} (positive : n ≠ 0) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} F₂) n).obj coeff).obj (TopCat.of (Aᶜ : Set X))) := by
  let e := (complementPlanes closed disks).symm.toHomotopyEquiv.trans (planes_homotopy (Face A))
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} F₂) n coeff
    (TopCat.of (Σ _ : Face A, Unit)) positive).of_iso (homology_equiv e n)

end HomologicalSnark.Singular.EmbeddingFaces
