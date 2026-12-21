import Toroidal.HexagonCover
import Toroidal.ThetaTransfer
import Toroidal.FlatHexagons
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID

namespace Toroidal.CoverTransfer
open Dir Rays HexagonCover TorusCover
variable {a b : ℤ} [Fintype (TorusCell a b)] (c : Labels a b) (hc : Proper c)
  (K : AddSubgroup Cell) (chart : Cell ⧸ K ≃ BranchOn c false)

noncomputable section
local instance : Fintype (BranchOn c false) := Fintype.ofFinite _

noncomputable def representative (s : BranchOn c false) : Cell :=
  ((QuotientAddGroup.mk'_surjective K) (chart.symm s)).choose
private theorem represents (s : BranchOn c false) :
    QuotientAddGroup.mk' K (representative c K chart s)=chart.symm s :=
  ((QuotientAddGroup.mk'_surjective K) (chart.symm s)).choose_spec

/-- Travel along one colored ray and back along D in the sheet chart. The
endpoint adjustment records the two chosen lifts of the sheets. -/
noncomputable def jump (s : BranchOn c false) (d : Dir) : Cell :=
  representative c K chart s+generator d-representative c K chart (shift c hc d s)

theorem jump_period (compat : ∀ z d, chart (QuotientAddGroup.mk' K (z+generator d))=
    shift c hc d (chart (QuotientAddGroup.mk' K z))) (s : BranchOn c false) (d : Dir) :
    jump c hc K chart s d∈K := by
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' K (_-_)=0
  rw [map_sub,sub_eq_zero,represents]
  apply chart.injective
  rw [compat,represents,chart.apply_symm_apply,chart.apply_symm_apply]

theorem total_jumps (d : Dir) :
    ∑ s, jump c hc K chart s d=(Nat.card (BranchOn c false) : ℤ) • generator d := by
  classical
  simp only [jump,Finset.sum_sub_distrib,Finset.sum_add_distrib,Equiv.sum_comp,Finset.sum_const,Finset.card_univ]
  rw [Nat.card_eq_fintype_card,natCast_zsmul]
  abel

private def baseDir : Fin 2 → Dir := ![up,left]

theorem period_columns (compat : ∀ z d, chart (QuotientAddGroup.mk' K (z+generator d))=
    shift c hc d (chart (QuotientAddGroup.mk' K z))) :
    ∃ cols : Fin 2 → K, ∀ j, (cols j).val=∑ s, jump c hc K chart s (baseDir j) ∧
      (cols j).val=(Nat.card (BranchOn c false) : ℤ) • Module.Basis.finTwoProd ℤ j := by
  refine ⟨fun j => ⟨∑ s, jump c hc K chart s (baseDir j),K.sum_mem (fun s _ => jump_period c hc K chart compat s (baseDir j))⟩,?_⟩
  intro j
  refine ⟨rfl,?_⟩
  change (∑ s, jump c hc K chart s (baseDir j))=_
  rw [total_jumps]; fin_cases j <;> simp [baseDir,generator]

/-- In any integral source-period basis the transfer coordinate matrix has
absolute determinant equal to the actual number of sheets. -/
theorem matrix_identity (C : Module.Basis (Fin 2) ℤ K) (cols : Fin 2 → K) (m : ℕ) (hm : 0<m)
    (idx : K.index=m) (displ : ∀ j,(cols j).val=(m:ℤ) • Module.Basis.finTwoProd ℤ j) :
    let B := Module.Basis.finTwoProd ℤ
    let L := B.toMatrix (fun i => (C i).val)
    let A := C.toMatrix cols
    L*A=(m:ℤ) • 1 ∧ L.det.natAbs=m ∧ A.det.natAbs=m := by
  let B := Module.Basis.finTwoProd ℤ
  let incl : K →ₗ[ℤ] Cell := K.toIntSubmodule.subtype
  let L := B.toMatrix (fun i => (C i).val)
  let A := C.toMatrix cols
  change L*A=(m:ℤ) • 1 ∧ L.det.natAbs=m ∧ A.det.natAbs=m
  have mul : L*A=(m:ℤ) • 1 := by
    ext i j
    have eq := congrFun (incl.toMatrix_mulVec_repr C B (cols j)) i
    have matrix : LinearMap.toMatrix C B incl = L := by
      ext i j; exact incl.toMatrix_apply C B i j
    rw [matrix] at eq
    have entry : (L*A) i j=B.repr ((cols j).val) i := eq
    rw [entry,displ,map_smul]
    by_cases h : i=j <;> simp [B,Module.Basis.repr_self,Matrix.one_apply,h,eq_comm]
  have detL : L.det.natAbs=m := (AddSubgroup.index_eq_natAbs_det B K C).symm.trans idx
  have det := congrArg Matrix.det mul
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at det
  have vals := congrArg Int.natAbs det
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,detL] at vals
  rw [pow_two] at vals
  exact ⟨mul,detL,Nat.eq_of_mul_eq_mul_left hm vals⟩

/-- The lattice, transfer columns and determinant come from the actual coloring
and its ray matchings. The parameter C is any integral basis of the inferred lattice. -/
theorem covering_period_identity (cop : IsCoprime a b) (pos : 0<nBranch c) :
    ∃ (S : AddSubgroup Cell) (sheets : Cell ⧸ S ≃ BranchOn c false) (cols : Fin 2 → S),
      IsCoveringMap (projection integerGrid S) ∧
      (∀ y, Nat.card ((projection integerGrid S) ⁻¹' {y})=Nat.card (BranchOn c false)) ∧
      Nonempty (Module.Basis (Fin 2) ℤ S) ∧
      (∀ j,(cols j).val=∑ s, jump c hc S sheets s (baseDir j)) ∧
      (∀ C : Module.Basis (Fin 2) ℤ S,
        let L := (Module.Basis.finTwoProd ℤ).toMatrix (fun i => (C i).val)
        let A := C.toMatrix cols
        L*A=(Nat.card (BranchOn c false):ℤ) • 1 ∧ L.det.natAbs=Nat.card (BranchOn c false) ∧
        A.det.natAbs=Nat.card (BranchOn c false)) := by
  have count := (branch_counts c hc).2.1
  have positive : 0<Nat.card (BranchOn c false) := by omega
  obtain ⟨s⟩ := (Nat.card_pos_iff.mp positive).1
  obtain ⟨S,sheets,matchings,cover,fibers,index⟩ := actual_lattice_cover c hc cop pos s
  obtain ⟨cols,hcols⟩ := period_columns c hc S sheets matchings
  letI : S.FiniteIndex := ⟨by rw [index]; omega⟩
  have rank : Module.finrank ℤ S=2 := by
    rw [AddSubgroup.finrank_eq_of_finiteIndex,Module.finrank_eq_card_basis (Module.Basis.finTwoProd ℤ),Fintype.card_fin]
  obtain ⟨n,B⟩ := Submodule.basisOfPid (Module.Basis.finTwoProd ℤ) S.toIntSubmodule
  let B' : Module.Basis (Fin n) ℤ S := B
  have dim := Module.finrank_eq_card_basis B'
  rw [Fintype.card_fin] at dim
  have size : n=2 := dim.symm.trans rank
  let basis : Module.Basis (Fin 2) ℤ S := size ▸ B'
  exact ⟨S,sheets,cols,cover,fibers,⟨basis⟩,fun j => (hcols j).1,
    fun C => matrix_identity S C cols _ positive index (fun j => (hcols j).2)⟩

end
end Toroidal.CoverTransfer
