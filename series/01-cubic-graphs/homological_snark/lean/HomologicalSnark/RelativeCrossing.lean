import HomologicalSnark.IntersectionSurface

/-! Relative Mayer-Vietoris for the complements of the two edge sets.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits TauCeti Set Topology
open scoped Classical unitInterval
noncomputable section
namespace HomologicalSnark.SurfaceTopology.Crossing
open Singular (H₁ Hmap inclusion)
open Singular.EmbeddingFaces (Face region)
variable {X : TopCat.{0}} {U V U' V' : Set X}

abbrev Rel (U : Set X) (n : ℕ) := (TopPair.ofSubset U).singularHomology coeff n
abbrev send (sub : U ⊆ V) (n : ℕ) : Rel U n ⟶ Rel V n :=
  TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) sub) coeff n
abbrev project (U : Set X) : H₁ X ⟶ Rel U 1 :=
  (TopPair.ofSubset U).singularHomologyπ coeff 1
abbrev delta (u : IsOpen U) (v : IsOpen V) : Rel (U ∪ V) 2 ⟶ Rel (U ∩ V) 1 :=
  TopCat.relativeMayerVietorisδ coeff u v 2 1

theorem project_send (sub : U ⊆ V) (x : H₁ X) :
    send sub 1 (project U x) = project V x := by
  have e := TopPair.singularHomologyπ_naturality (TopPair.ofSubsetMap (𝟙 X) sub) coeff 1
  change Hmap (𝟙 X) ≫ project V = project U ≫ send sub 1 at e
  unfold Hmap at e
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at e
  exact ConcreteCategory.congr_hom e.symm x

theorem project_inclusion (U : Set X) (x : H₁ (TopCat.of U)) :
    project U (Hmap (inclusion U) x) = 0 := by
  have eq := ((TopPair.ofSubset U).singularHomology_exact_space coeff 1).moduleCat_range_eq_ker
  exact (congrArg (fun t => Hmap (inclusion U) x ∈ t) eq).mp ⟨x,rfl⟩

theorem project_faithful {K : Set X} [LocallyConnectedSpace X] (closed : IsClosed K)
    (disk : ∀ t : Face K, region K t ≃ₜ Plane) :
    Function.Injective (project Kᶜ) := by
  have z := Singular.EmbeddingFaces.complement_positive_zero closed disk (n := 1) (by decide)
  apply (ModuleCat.mono_iff_injective _).mp
  apply ((TopPair.ofSubset Kᶜ).singularHomology_exact_space coeff 1).mono_g
  exact z.eq_of_src _ _

theorem delta_send (u : IsOpen U) (v : IsOpen V) (u' : IsOpen U') (v' : IsOpen V')
    (a : U ⊆ U') (b : V ⊆ V') (z : Rel (U ∪ V) 2) :
    delta u' v' (send (union_subset_union a b) 2 z) =
      send (inter_subset_inter a b) 1 (delta u v z) :=
  ConcreteCategory.congr_hom (TopCat.relativeMayerVietorisδ_naturality coeff
    u v u' v' (𝟙 X) a b 2 1).symm z

theorem delta_ker (u : IsOpen U) (v : IsOpen V) (z : Rel (U ∪ V) 2) (zero : delta u v z = 0) :
    ∃ p : Rel U 2, ∃ q : Rel V 2,
      z = send (subset_union_left (s := U) (t := V)) 2 p +
        send (subset_union_right (s := U) (t := V)) 2 q := by
  have eq := (TopCat.relativeMayerVietoris_exact₃ coeff u v 2 1).moduleCat_range_eq_ker
  have mem := (congrArg (fun q => z ∈ q) eq).mpr zero
  obtain ⟨w,hw⟩ := mem
  refine ⟨(biprod.fst (X := Rel U 2) (Y := Rel V 2)) w,
    (biprod.snd (X := Rel U 2) (Y := Rel V 2)) w,?_⟩
  change TopCat.relativeMayerVietorisFromBiprod coeff U V 2 w = z at hw
  rw [TopCat.relativeMayerVietorisFromBiprod,biprod.desc_eq] at hw
  exact hw.symm

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X]

def colour (p : X) (hp : p ∉ U) : Rel U 2 →ₗ[F₂] F₂ :=
  (topLine X).hom.hom.comp ((LinearEquiv.ofBijective
    (res (subset_univ {p}) 2).hom (point_top p)).symm.toLinearMap.comp
    (send (show U ⊆ {p}ᶜ from fun _ h eq => hp (eq ▸ h)) 2).hom)

theorem colour_send (a : U ⊆ V) (p : X) (hp : p ∉ V) (z : Rel U 2) :
    colour p hp (send a 2 z) = colour p (fun h => hp (a h)) z := by
  have step (b : V ⊆ {p}ᶜ) : send a 2 ≫ send b 2 = send (a.trans b) 2 := by
    unfold send
    rw [← TopPair.singularHomologyMap_comp,← TopPair.ofSubsetMap_comp (𝟙 X) (𝟙 X) a b (a.trans b)]
    rfl
  unfold colour
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [← ModuleCat.comp_apply,step]

set_option maxHeartbeats 850000 in
theorem colour_local (z : Rel U 2) :
    IsLocallyConstant (fun x : (Uᶜ : Set X) => colour x.val x.property z) := by
  obtain ⟨A,rfl⟩ : ∃ A : Set X, U = Aᶜᶜ := ⟨U,by simp⟩
  have ok (x : (Aᶜᶜᶜ : Set X)) : x.val ∈ Aᶜ := by simpa using x.property
  let f : C(↥(Aᶜᶜᶜ : Set X),↥(Aᶜ : Set X)) :=
    ⟨fun x => ⟨x.val,ok x⟩,continuous_subtype_val.subtype_mk ok⟩
  have h := (tag_local (A := A) z).comp_continuous f.continuous
  convert h using 1
  funext x
  rfl

theorem colour_ext (op : IsOpen U) (z w : Rel U 2)
    (eq : ∀ x : X, ∀ hx : x ∉ U, colour x hx z = colour x hx w) : z = w := by
  obtain ⟨A,rfl⟩ : ∃ A : Set X, U = Aᶜ := ⟨Uᶜ,by simp⟩
  apply localHomology_ext_of_isCompact coeff plane_dim (isOpen_compl_iff.mp op).isCompact
  intro x hx
  have e := eq x (by simpa using hx)
  unfold colour at e
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe] at e
  exact (LinearEquiv.ofBijective (res (subset_univ {x}) 2).hom (point_top x)).symm.injective
    ((ConcreteCategory.bijective_of_isIso (topLine X).hom).1 e)


theorem colour_arc (z : Rel U 2) {p q : X} (hp : p ∉ U) (hq : q ∉ U)
    (f : C(I,X)) (a : f 0 = p) (b : f 1 = q) (h : ∀ t, f t ∉ U) :
    colour p hp z = colour q hq z := by
  subst p q
  let q : C(I,↥(Uᶜ : Set X)) := ⟨fun t => ⟨f t,h t⟩,f.continuous.subtype_mk h⟩
  exact ((colour_local z).comp_continuous q.continuous).apply_eq_of_preconnectedSpace 0 1

def readVertices {ι : Type} (p : ι → X) (onV : ∀ i, p i ∉ U) :
    Rel U 2 →ₗ[F₂] (ι → F₂) := LinearMap.pi fun i => colour _ (onV i)

theorem readVertices_inj {ι : Type} {p : ι → X} (onV : ∀ i, p i ∉ U)
    (op : IsOpen U) (cover : ∀ x ∉ U, ∃ i, p i = x) :
    Function.Injective (readVertices p onV) := by
  intro a b e
  apply colour_ext op
  intro x hx
  obtain ⟨i,rfl⟩ := cover _ hx
  exact congrFun e i

theorem supply {ι : Type} [Fintype ι] {p : ι → X} (inj : Function.Injective p)
    (onV : ∀ i, p i ∉ U) (cover : ∀ x ∉ U, ∃ i, p i = x) (a : ι → F₂) :
    ∃ z : Rel U 2, ∀ i, colour _ (onV i) z = a i := by
  let s := Finset.univ.image p
  have eq : U = (s : Set X)ᶜ := by
    ext x
    have e : x ∉ U ↔ ∃ i, p i = x := ⟨cover _,by rintro ⟨i,rfl⟩; exact onV i⟩
    simp [s,← e]
  subst U
  obtain ⟨sc,van⟩ := support_vertices s
  letI : Module.Finite F₂ (Rel (s : Set X)ᶜ 2) := sc.top
  have dimEq : dim (supportH (s : Set X) 2) = Fintype.card ι := by
    have f := sc.count
    have v : dim (supportH (s : Set X) 1) = 0 := ModuleCat.finrank_eq_zero_of_isZero van
    have sz : s.card = Fintype.card ι := Finset.card_image_of_injective _ inj |>.trans (Finset.card_univ)
    omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := readVertices p onV) (dimEq.trans (Module.finrank_pi F₂).symm)).mp
      (readVertices_inj onV s.finite_toSet.isClosed.isOpen_compl cover)
  obtain ⟨z,hz⟩ := onto a
  exact ⟨z,congrFun hz⟩

theorem relative_bound (op : IsOpen U) (sc : SupportCount Uᶜ (-9))
    (p : X) (hp : p ∉ U) (c : ∀ z : Rel U 2, ∀ x : X, ∀ hx : x ∉ U,
      colour x hx z = colour p hp z) :
    Module.Finite F₂ (Rel U 1) ∧ Nat.card (Rel U 1) ≤ 1024 := by
  have one : Module.finrank F₂ (Rel U 2) ≤ 1 := by
    have inj : Function.Injective (colour p hp) := by
      intro a b e
      exact colour_ext op a b fun x hx => (c a x hx).trans (e.trans (c b x hx).symm)
    exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq (Module.finrank_self F₂)
  have f : Module.Finite F₂ (Rel U 1) := by
    have := sc.first
    unfold supportH localHomology at this
    rwa [compl_compl] at this
  have r := sc.count
  unfold dim supportH localHomology at r
  rw [compl_compl] at r
  change (Module.finrank F₂ (Rel U 2) : ℤ) - Module.finrank F₂ (Rel U 1) = -9 at r
  refine ⟨f,?_⟩
  have card := Nat.card_congr (Module.finBasis F₂ (Rel U 1)).equivFun.toEquiv
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod] at card
  rw [card]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show Module.finrank F₂ (Rel U 1) ≤ 10 by omega)

end HomologicalSnark.SurfaceTopology.Crossing
end
