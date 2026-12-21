import HomologicalSnark.GraphSupport
import HomologicalSnark.ComplementHomology

/-! From a disk complement to the first Betti number of the surface itself.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TauCeti Set Topology

noncomputable section
namespace HomologicalSnark.SurfaceTopology
open HomologicalSnark.Singular.EmbeddingFaces

theorem count_summands (J : Type) (A : Binary) (e : A ≅ ∐ (fun _ : J => coeff))
    [Module.Finite F₂ A] : Finite J ∧ dim A = Nat.card J := by
  classical
  let P := fun _ : J => coeff
  let g (i : J) : A := (Sigma.ι P i ≫ e.inv) (1 : F₂)
  let p (j : J) : A →ₗ[F₂] F₂ :=
    (e.hom ≫ Sigma.desc (f := P) (fun i => if i = j then 𝟙 coeff else 0)).hom
  have pair (i j : J) : p j (g i) = if i = j then 1 else 0 := by
    change ((Sigma.ι P i ≫ e.inv) ≫ e.hom ≫ Sigma.desc (f := P)
      (fun a => if a = j then 𝟙 coeff else 0)) (1 : F₂) = _
    rw [Category.assoc,e.inv_hom_id_assoc,Sigma.ι_comp_desc]
    split <;> rfl
  have independent : LinearIndependent F₂ g := by
    apply linearIndependent_iff'.mpr
    intro s a h j hj
    have value := congrArg (p j) h
    simp only [map_sum,map_smul,map_zero,pair,smul_eq_mul] at value
    simpa [mul_ite,Finset.sum_ite_eq',hj] using value
  letI := independent.finite
  letI := Fintype.ofFinite J
  let iso := e ≪≫ (biproduct.isoCoproduct P).symm ≪≫ ModuleCat.biproductIsoPi P
  refine ⟨inferInstance,iso.toLinearEquiv.finrank_eq.trans ?_⟩
  change Module.finrank F₂ (J → F₂) = _
  rw [Module.finrank_pi,Nat.card_eq_fintype_card]

abbrev ambient (M : Type) [TopologicalSpace M] (k : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{0} F₂) k).obj coeff).obj (TopCat.of M)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace Plane M]

/-- With disk faces the relative sequence for the complement identifies
the ambient second group with the group supported on the drawing. In degree
one the quotient by ambient homology is the reduced zeroth group of the
complement. In particular, finiteness of the faces is a conclusion. -/
theorem betti_of_support {A : Set M} {d : ℤ} (closed : IsClosed A)
    (count : SupportCount A d) (disk : ∀ t : Face A, region A t ≃ₜ Plane) :
    Finite (Face A) ∧ Module.Finite F₂ (ambient M 1) ∧
      (dim (ambient M 1) : ℤ) + Nat.card (Face A) + d = 2 := by
  letI := ChartedSpace.locallyPathConnectedSpace Plane M
  let P := TopPair.ofSubset (Aᶜ : Set (TopCat.of M))
  have z (k : ℕ) (h : k ≠ 0) : IsZero ((TopCat.toSSet.obj P.snd).homology coeff k) :=
    complement_positive_zero closed disk h
  have mono (k : ℕ) (h : k ≠ 0) : Mono (P.singularHomologyπ coeff k) :=
    (P.singularHomology_exact_space coeff k).mono_g ((z k h).eq_of_src _ _)
  haveI := mono 2 (by decide)
  haveI : Epi (P.singularHomologyπ coeff 2) :=
    (P.singularHomology_exact_relative coeff 2 1).epi_f ((z 1 (by decide)).eq_of_tgt _ _)
  haveI : IsIso (P.singularHomologyπ coeff 2) := isIso_of_mono_of_epi _
  have top : dim (supportH A 2) = 1 :=
    (asIso (P.singularHomologyπ coeff 2)).symm.toLinearEquiv.finrank_eq.trans
      (surface_modTwo_end_betti M).2.1
  haveI := mono 1 (by decide)
  haveI := count.first
  haveI : Module.Finite F₂ (ambient M 0) := by
    letI : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
    let e := asIso ((TopCat.of M).singularHomology₀ε coeff)
    exact Module.Finite.of_injective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1
  haveI : Module.Finite F₂ ((TopCat.toSSet.obj P.fst).homology coeff 0 : Binary) :=
    inferInstanceAs (Module.Finite F₂ (ambient M 0))
  haveI : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) coeff 0) :=
    P.epi_homologyMap_map_of_isZero coeff count.low
  haveI : Module.Finite F₂ (ambient (Aᶜ : Set M) 0) :=
    finite_middle (P.singularHomology_exact_subspace coeff 1 0)
  haveI : Module.Finite F₂ ((TopPair.toSSetPair.obj P).left.homology coeff 0 : Binary) :=
    inferInstanceAs (Module.Finite F₂ (ambient (Aᶜ : Set M) 0))
  obtain ⟨fin,faces⟩ := count_summands _ _ (complement_zero_iso closed)
  have a := split_rank (P.singularHomology_exact_relative coeff 1 0)
  have b := split_rank (P.singularHomology_exact_subspace coeff 1 0)
  rw [mono_rank (P.singularHomologyπ coeff 1)] at a
  erw [epi_rank (SSet.homologyMap (TopCat.toSSet.map P.map) coeff 0)] at b
  let δ := P.singularHomologyδ coeff 1 0
  change Module.finrank F₂ (LinearMap.range δ.hom) + dim (ambient M 1) = dim (supportH A 1) at a
  change dim (ambient M 0) + Module.finrank F₂ (LinearMap.range δ.hom) =
    dim (ambient (Aᶜ : Set M) 0) at b
  change dim (ambient (Aᶜ : Set M) 0) = _ at faces
  have h0 : dim (ambient M 0) = 1 := (surface_modTwo_end_betti M).1
  have c := count.count
  have finiteH := finite_sub (P.singularHomologyπ coeff 1)
  exact ⟨fin,finiteH,by omega⟩

/-- No orientations, finite CW structure, rotation data or face count are inputs. -/
theorem cellular_betti {V E : Type} [Fintype V] [Fintype E] (D : EmbeddedArcs M V E)
    (disk : ∀ t : Face (D.drawing Finset.univ), region (D.drawing Finset.univ) t ≃ₜ Plane) :
    Finite (Face (D.drawing Finset.univ)) ∧ Module.Finite F₂ (ambient M 1) ∧
    dim (ambient M 0) = 1 ∧ dim (ambient M 2) = 1 ∧
    dim (ambient M 1) + Fintype.card V + Nat.card (Face (D.drawing Finset.univ)) =
      Fintype.card E + 2 := by
  obtain ⟨fin,rank,eq⟩ := betti_of_support (D.closed_drawing _) (D.graph_count _) disk
  rw [Finset.card_univ] at eq
  exact ⟨fin,rank,(surface_modTwo_end_betti M).1,(surface_modTwo_end_betti M).2.1,by omega⟩

end HomologicalSnark.SurfaceTopology
end
