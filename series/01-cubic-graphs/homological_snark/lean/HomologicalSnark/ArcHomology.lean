import HomologicalSnark.AmbientSurface
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Neighborhood
import TauCeti.AlgebraicTopology.Singular.LocalHomology.MayerVietoris
import Mathlib.Topology.UnitInterval

/-! Relative singular homology along an arbitrary embedded closed interval.
The proof uses neighbourhood continuity and relative Mayer-Vietoris from
TauCeti. No straightening or regular-neighbourhood hypothesis is used.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits TauCeti Topology Set
open scoped unitInterval

noncomputable section
namespace HomologicalSnark.SurfaceTopology

variable {M : Type} [TopologicalSpace M]

abbrev supportH (A : Set M) (k : ℕ) := localHomology coeff A k
abbrev res {A B : Set M} (h : A ⊆ B) (k : ℕ) := localHomologyRestriction coeff h k

theorem res_trans {A B C : Set M} (h : A ⊆ B) (i : B ⊆ C) (k : ℕ) (z : supportH C k) :
    res h k (res i k z) = res (h.trans i) k z :=
  ConcreteCategory.congr_hom (localHomologyRestriction_comp coeff h i k) z

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace Plane M]

theorem point_top (x : M) : Function.Bijective (res (subset_univ {x}) 2) :=
  surface_local_bijective M x

theorem point_off (x : M) (k : ℕ) (ne : k ≠ 2) : IsZero (supportH {x} k) :=
  isZero_singularHomology_complSingleton_of_ne coeff (chartAt Plane x)
    (mem_chart_source Plane x) plane_dim ne

theorem restrict_point_onto {S : Set M} (x : M) (hx : x ∈ S) (k : ℕ) :
    Function.Surjective (res (singleton_subset_iff.mpr hx) k) := by
  intro z
  by_cases eq : k = 2
  · subst k
    obtain ⟨u,rfl⟩ := (point_top x).2 z
    exact ⟨res (subset_univ S) 2 u,res_trans _ _ _ _⟩
  · exact ⟨0,(ModuleCat.subsingleton_of_isZero (point_off x k eq)).elim _ _⟩

set_option maxHeartbeats 700000 in
/-- At a one-point overlap, the incoming Mayer-Vietoris boundary is zero
because restriction from the first piece already hits the entire group. -/
theorem union_detect {S T : Set M} (cs : IsClosed S) (ct : IsClosed T)
    {p : M} (meet : S ∩ T = {p}) (k : ℕ) (z : supportH (S ∪ T) k)
    (a : res subset_union_left k z = 0) (b : res subset_union_right k z = 0) : z = 0 := by
  have surj : Function.Surjective (res (inter_subset_left : S ∩ T ⊆ S) (k+1)) := by
    suffices aux : ∀ W : Set M, W = {p} → ∀ i : W ⊆ S, Function.Surjective (res i (k+1)) from
      aux _ meet inter_subset_left
    rintro W rfl i
    exact restrict_point_onto p (i (mem_singleton p)) _
  have epi : Epi (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_union_left : Sᶜ ⊆ Sᶜ ∪ Tᶜ)) coeff (k+1)) := by
    have e : Epi (res (inter_subset_left : S ∩ T ⊆ S) (k+1)) :=
      (ModuleCat.epi_iff_surjective _).mpr surj
    unfold res at e
    rw [localHomologyRestriction_def] at e
    suffices aux : ∀ W : Set (TopCat.of M), W = Sᶜ ∪ Tᶜ → ∀ h : Sᶜ ⊆ W,
        Epi (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) h) coeff (k+1)) →
        Epi (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_union_left : Sᶜ ⊆ Sᶜ ∪ Tᶜ)) coeff (k+1)) from
      aux _ (compl_inter S T) _ e
    rintro W rfl _ he
    exact he
  let δ := TopCat.relativeMayerVietorisδ coeff (X := TopCat.of M) cs.isOpen_compl ct.isOpen_compl (k+1) k
  have zero : δ = 0 := by
    rw [← cancel_epi (TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_union_left : Sᶜ ⊆ Sᶜ ∪ Tᶜ)) coeff (k+1))]
    rw [← TopCat.inl_relativeMayerVietorisFromBiprod,Category.assoc,comp_zero]
    exact (congrArg (fun f => biprod.inl ≫ f)
      (TopCat.relativeMayerVietorisFromBiprod_δ coeff (X := TopCat.of M)
        cs.isOpen_compl ct.isOpen_compl (k+1) k)).trans comp_zero
  have mono : Mono (TopCat.relativeMayerVietorisToBiprod coeff (X := TopCat.of M) Sᶜ Tᶜ k) :=
    (TopCat.relativeMayerVietoris_exact₁ coeff (X := TopCat.of M)
      cs.isOpen_compl ct.isOpen_compl (k+1) k).mono_g zero
  suffices aux : ∀ (W : Set (TopCat.of M)), W = Sᶜ ∩ Tᶜ → ∀ (i : W ⊆ Sᶜ) (j : W ⊆ Tᶜ)
      (x : ((TopPair.ofSubset W).singularHomology coeff k : ModuleCat.{0} F₂)),
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) i) coeff k x = 0 →
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) j) coeff k x = 0 → x = 0 from
    aux _ (compl_union S T) (compl_subset_compl.mpr subset_union_left)
      (compl_subset_compl.mpr subset_union_right) z a b
  rintro W rfl i j x l r
  let f := TopCat.relativeMayerVietorisToBiprod coeff (X := TopCat.of M) Sᶜ Tᶜ k
  apply (ModuleCat.mono_iff_injective f).mp mono
  rw [map_zero]
  apply (ModuleCat.biprodIsoProd _ _).toLinearEquiv.injective
  rw [map_zero]
  change (ModuleCat.biprodIsoProd _ _).hom (f x) = _
  rw [ModuleCat.biprodIsoProd_hom_apply]
  apply Prod.ext
  · change (f ≫ biprod.fst) x = 0
    unfold f
    rw [TopCat.relativeMayerVietorisToBiprod_fst]
    exact l
  · change (f ≫ biprod.snd) x = 0
    unfold f
    rw [TopCat.relativeMayerVietorisToBiprod_snd]
    exact (congrArg Neg.neg r).trans neg_zero

/-- A class vanishing over a point vanishes after restriction to a small
part of the support around it. -/
theorem locally_zero {A : Set M} {k : ℕ} (z : supportH A k) {p : M} (hp : p ∈ A)
    (zero : res (singleton_subset_iff.mpr hp) k z = 0) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ B : Set M, ∀ h : B ⊆ A, B ⊆ U → res h k z = 0 := by
  obtain ⟨W,hw,y,rfl⟩ := exists_mem_nhdsSet_localHomologyRestriction_eq coeff k z
  have hwp : W ∈ 𝓝ˢ ({p} : Set M) := nhdsSet_mono (singleton_subset_iff.mpr hp) hw
  unfold res at zero
  rw [localHomologyRestriction_comp_apply] at zero
  obtain ⟨V,hv,i,hy⟩ := exists_mem_nhdsSet_localHomologyRestriction_eq_zero coeff k hwp y zero
  rw [nhdsSet_singleton] at hv
  refine ⟨interior V,isOpen_interior,mem_interior_iff_mem_nhds.mpr hv,fun B h sub => ?_⟩
  have bv : B ⊆ V := sub.trans interior_subset
  exact (res_trans h (subset_of_mem_nhdsSet hw) k y).trans
    ((res_trans bv i k y).symm.trans ((congrArg (res bv k) hy).trans (map_zero _)))

/-- Restrictions to the individual points detect every class along an
embedded interval, including in degree one. -/
theorem arc_detect (f : C(I,M)) (inj : Function.Injective f) (k : ℕ)
    (z : supportH (range f) k)
    (hz : ∀ t : I, res (singleton_subset_iff.mpr (mem_range_self (f := f) t)) k z = 0) :
    z = 0 := by
  choose U op mem vanish using (fun t => locally_zero z (mem_range_self t) (hz t))
  obtain ⟨t,t0,mono,⟨n,tail⟩,step⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun a => f ⁻¹' U a) (fun a => (op a).preimage f.continuous)
    (fun a _ => mem_iUnion.mpr ⟨a,mem a⟩)
  have induction_step (j : ℕ) :
      res (image_subset_range f (Icc 0 (t j))) k z = 0 := by
    induction j with
    | zero =>
      apply vanish 0
      simp [t0,mem]
    | succ j ih =>
      obtain ⟨a,ha⟩ := step j
      let S := f '' Icc 0 (t j)
      let T := f '' Icc (t j) (t (j+1))
      have left : (0 : I) ≤ t j := bot_le
      have right := mono (Nat.le_succ j)
      have meet : S ∩ T = {f (t j)} := by
        dsimp [S,T]
        rw [← Set.image_inter inj,Icc_inter_Icc,max_eq_right left,min_eq_left right,Icc_self,image_singleton]
      have union : f '' Icc 0 (t (j+1)) = S ∪ T := by
        dsimp [S,T]
        rw [← image_union,Icc_union_Icc_eq_Icc left right]
      have all : S ∪ T ⊆ range f := union ▸ image_subset_range _ _
      have eq0 : res all k z = 0 := by
        apply union_detect (isCompact_Icc.image f.continuous).isClosed
          (isCompact_Icc.image f.continuous).isClosed meet
        · rw [res_trans]; exact ih
        · rw [res_trans]; exact vanish a _ _ (image_subset_iff.mpr ha)
      have transfer {A B : Set M} (eq : A = B) (i : A ⊆ range f) (j : B ⊆ range f) :
          res i k z = 0 → res j k z = 0 := by subst B; exact id
      exact transfer union.symm all _ eq0
  have h := induction_step n
  have eq : f '' Icc 0 (t n) = range f := by
    rw [tail n le_rfl,show Icc (0:I) 1 = univ from Icc_bot_top,image_univ]
  suffices finish : ∀ A : Set M, A = range f → ∀ i : A ⊆ range f, res i k z = 0 → z = 0 from
    finish _ eq _ h
  rintro A rfl i h0
  simpa only [res,localHomologyRestriction_refl,ConcreteCategory.id_apply] using h0

theorem arc_off_top (f : C(I,M)) (inj : Function.Injective f) (k : ℕ) (ne : k ≠ 2) :
    IsZero (supportH (range f) k) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  have all (z : supportH (range f) k) : z = 0 :=
    arc_detect f inj k z fun t => (ModuleCat.subsingleton_of_isZero (point_off (f t) k ne)).elim _ _
  exact ⟨fun a b => (all a).trans (all b).symm⟩

end HomologicalSnark.SurfaceTopology
end
