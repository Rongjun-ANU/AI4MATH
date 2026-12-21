/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.SourceBound
import JFlat.WordRealization

/-! Obtain a basis of the degree −1 ordinary quotient and separating
tests inside the selected W4 word block. Only the evaluation at L₀
is used. -/
namespace JFlat.Disk.StateDegree
noncomputable section
open Matrix Module
variable {A : Boundary} (g : StateDegree A) (d : ℤ) [FiniteDimensional F (g.piece d)]
  {n : ℕ} (a : Fin n → g.Homogeneous d) (b : Fin n → g.Homogeneous (-d))

theorem witnesses (e : finrank F (g.piece d) = n) (r : (g.block d a b).rank = n) :
    (∃ z : Basis (Fin n) F (g.piece d), ∀ i, z i = g.asState d (a i)) ∧
    Function.Bijective (g.restrictTo d b) := by
  let L := g.restrictTo d b
  let M := g.block d a b
  have p : Function.Surjective M.mulVecLin :=
    mulVec_surjective_iff_rank_eq_card.mpr (r.trans (Fintype.card_fin _).symm)
  have q : Function.Surjective L := by
    intro v
    obtain ⟨x,rfl⟩ := p v
    rw [← LinearMap.mem_range,← SetLike.mem_coe]
    have h : LinearMap.range M.mulVecLin ≤ LinearMap.range L := by
      rw [range_mulVecLin]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨_,(g.column d a b j).symm⟩
    exact h (LinearMap.mem_range_self _ _)
  have l : finrank F (Fin n → F) = n := by rw [finrank_pi,Fintype.card_fin]
  have u : Function.Bijective L :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (e.trans l.symm)).mpr q,q⟩
  have z : Function.Bijective M.mulVecLin :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr p,p⟩
  let T := LinearEquiv.ofBijective L u
  let B := LinearEquiv.ofBijective M.mulVecLin z
  refine ⟨⟨(Pi.basisFun F (Fin n)).map (B.trans T.symm),?_⟩,u⟩
  intro i
  apply T.injective
  rw [Basis.map_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,Pi.basisFun_apply]
  change M.mulVec (Pi.single i 1) = L _
  rw [Matrix.mulVec_single_one]
  exact g.column d a b i

end
end JFlat.Disk.StateDegree

namespace JFlat.Disk.MarkedInput
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Points Module

variable {t u v : Frame} (p : wFrames = some (t,u,v))
  (H : Cellular.Foam.FormulaAt (w_geometry p) (w_geometry p).x)

def SourceBasis :=
  let g := sourceDegree p H
  let w := Block.lists t.input
  ∃ (h : Block.Valid t.input w),
    let a := sourcesAt p h ∘ Block.sourceIndex
    let b := testsAt p h ∘ Block.testIndex
    (binaryMatrix p a b).rank = 19 ∧ MatrixAgreement p a b ∧
    (∃ z : Basis (Fin 19) F (g.piece (-1)), ∀ i, z i = g.asState (-1) (a i)) ∧
    Function.Bijective (g.restrictTo (-1) b)

theorem source_exact (w : WordBlocks p) :
    finrank F ((sourceDegree p H).piece (-1)) = 19 ∧ SourceBasis p H ∧ Sharp p := by
  let _ := degree_finite p H (-1)
  let g := sourceDegree p H
  obtain ⟨z,h,_,v,_,k⟩ := w
  let a := sourcesAt p h ∘ Block.sourceIndex
  let b := testsAt p h ∘ Block.testIndex
  have t : (binaryMatrix p a b).rank = 19 := by
    change ((binaryMatrix p (sourcesAt p h) (testsAt p h)).submatrix Block.testIndex Block.sourceIndex).rank = 19
    rw [(k H).1]
    exact v.fixed.2.2
  have e : finrank F (g.piece (-1)) = 19 :=
    le_antisymm (source_dimension_le p H) (t.ge.trans (g.rank_bound (-1) a b))
  have i := ordinary_points p H
  have q := agreement p a b i
  exact ⟨e,⟨h,t,q,g.witnesses (-1) a b e t⟩,
    fun _ _ l m => ⟨agreement p l m i,source_upper p H l m⟩,a,b,q,t⟩

end
end JFlat.Disk.MarkedInput
