import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Instances.Int
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Tactic

/-! A covering of the ordinary real two-torus from an integer period sublattice. -/
namespace Toroidal.TorusCover
open Topology
variable {P Γ : Type*} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  [AddCommGroup Γ] (ι : Γ →+ P) (K : AddSubgroup Γ)

def projection : P ⧸ K.map ι →+ P ⧸ ι.range :=
  QuotientAddGroup.lift _ (QuotientAddGroup.mk' _) (by
    rintro _ ⟨x,_,rfl⟩; exact (QuotientAddGroup.eq_zero_iff _).2 ⟨x,rfl⟩)

@[simp] theorem projection_mk (x : P) :
    projection ι K (QuotientAddGroup.mk' _ x) = QuotientAddGroup.mk' _ x := rfl

private def deck : Γ →+ (projection ι K).ker :=
  ((QuotientAddGroup.mk' _).comp ι).codRestrict _ (fun x =>
    (QuotientAddGroup.eq_zero_iff _).2 ⟨x,rfl⟩)

/-- The deck group is the quotient of the base period group by the source periods. -/
noncomputable def sheets (inj : Function.Injective ι) : Γ ⧸ K ≃+ (projection ι K).ker := by
  have kernel : (deck ι K).ker=K := by
    ext x
    change (⟨_,_⟩ : (projection ι K).ker)=0 ↔ x∈K
    rw [Subtype.ext_iff]
    change (QuotientAddGroup.mk' (K.map ι) (ι x))=0 ↔ x∈K
    rw [show (QuotientAddGroup.mk' (K.map ι) (ι x))=0 ↔ ι x ∈ K.map ι from QuotientAddGroup.eq_zero_iff (ι x)]
    exact ⟨fun ⟨y,hy,eq⟩ => inj eq ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩
  have onto : Function.Surjective (deck ι K) := by
    rintro ⟨z,hz⟩
    obtain ⟨p,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    have hp : p ∈ ι.range := (QuotientAddGroup.eq_zero_iff p).1 hz
    obtain ⟨x,rfl⟩ := hp
    exact ⟨x,rfl⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq kernel.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ onto)

theorem quotient_map : IsQuotientMap (projection ι K) :=
  (QuotientAddGroup.isQuotientMap_mk (K.map ι)).of_comp_isQuotientMap
    (QuotientAddGroup.isQuotientMap_mk ι.range)

/-- All topological fibers have as many points as the lattice index. -/
theorem covering [TopologicalSpace Γ] [DiscreteTopology Γ] (emb : IsClosedEmbedding ι)
    [Finite (Γ ⧸ K)] :
    IsCoveringMap (projection ι K) ∧
    ∀ y, Nat.card ((projection ι K) ⁻¹' {y}) = K.index := by
  have closed : IsClosed (K.map ι : Set P) := emb.isClosedMap _ (isClosed_discrete _)
  letI : T1Space (P ⧸ K.map ι) := QuotientAddGroup.t1Space_iff.mpr closed
  let e := sheets ι K emb.injective
  letI : Finite (projection ι K).ker := Finite.of_equiv (Γ ⧸ K) e.toEquiv
  have fin : (↑(projection ι K).ker : Set (P ⧸ K.map ι)).Finite :=
    Set.finite_coe_iff.mp (inferInstance : Finite (projection ι K).ker)
  have hq := (quotient_map ι K).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom fin.isDiscrete
  refine ⟨hq.isCoveringMap, fun y => ?_⟩
  obtain ⟨x,hx⟩ := (quotient_map ι K).surjective y
  exact Nat.card_congr ((hq.fiberEquivAddGroup (⟨x,hx⟩ : (projection ι K) ⁻¹' {y})).trans e.symm.toEquiv)

def integerGrid : ℤ × ℤ →+ ℝ × ℝ :=
  (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

theorem grid_embedding : IsClosedEmbedding integerGrid := by
  exact Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real

theorem real_torus_cover (S : AddSubgroup (ℤ × ℤ)) [Finite ((ℤ × ℤ) ⧸ S)] :
    IsCoveringMap (projection integerGrid S) ∧
      ∀ y, Nat.card ((projection integerGrid S) ⁻¹' {y})=S.index :=
  covering integerGrid S grid_embedding

/-- The inclusion on the two period lattices has determinant equal in absolute
value to the number of points in every fiber. -/
theorem determinant_sheets (S : AddSubgroup (ℤ × ℤ)) [Finite ((ℤ × ℤ) ⧸ S)]
    (B : Module.Basis (Fin 2) ℤ (ℤ × ℤ)) (C : Module.Basis (Fin 2) ℤ S) (y) :
    Nat.card ((projection integerGrid S) ⁻¹' {y})=(B.det (fun i => (C i : ℤ × ℤ))).natAbs :=
  ((real_torus_cover S).2 y).trans (AddSubgroup.index_eq_natAbs_det B S C)

end Toroidal.TorusCover
