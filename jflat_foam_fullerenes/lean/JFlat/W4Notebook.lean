/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Intrinsic
import JFlat.W4Polynomial

/-! Connection with a smaller unimodular list. The list is specified by
its coordinates in the sampled lattice. Its existence as a list of regular
states and the interpretation of the saved ranks are separate inputs. -/
namespace JFlat.Disk.W4Index
noncomputable section
open Integral Matrix Module Submodule

/-- For a unimodular restriction of full reduced rank the smaller list
gives coordinates on the complete pairing quotient. -/
theorem smaller_quotient {n m : ℕ} (G : Mat m m) (J : Mat m n)
    (unit : IsUnit (Jᵀ * G * J)) (rank : G.rank = n) :
    Disjoint (LinearMap.range J.mulVecLin) (LinearMap.ker G.mulVecLin) ∧
    Function.Bijective ((LinearMap.ker G.mulVecLin).mkQ.comp J.mulVecLin) := by
  have detect (x : Fin n → F) (h : G.mulVec (J.mulVec x) = 0) : x = 0 := by
    apply mulVec_injective_iff_isUnit.mpr unit
    rw [Matrix.mul_assoc,← mulVec_mulVec,← mulVec_mulVec,h,mulVec_zero,mulVec_zero]
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,rfl⟩ hx
    rw [detect x hx,map_zero]
  · have inj : Function.Injective ((LinearMap.ker G.mulVecLin).mkQ.comp J.mulVecLin) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      exact detect x ((Submodule.Quotient.mk_eq_zero _).mp hx)
    have dims : finrank F (Fin n → F) = finrank F ((Fin m → F) ⧸ LinearMap.ker G.mulVecLin) := by
      rw [finrank_pi,Fintype.card_fin,G.mulVecLin.quotKerEquivRange.finrank_eq]
      exact rank.symm
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj⟩

theorem specialize_unit {m n : ℕ} (G : Sq (Fin m)) (J : Matrix (Fin m) (Fin n) S)
    (unit : (Jᵀ * G * J).det = 1) :
    IsUnit ((J.map atZero)ᵀ * G.map atZero * J.map atZero) := by
  have e : atZero (Jᵀ * G * J).det = ((Jᵀ * G * J).map atZero).det :=
    atZero.map_det _
  rw [unit,map_one,Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map] at e
  exact (isUnit_iff_isUnit_det _).mpr (by rw [← e]; exact isUnit_one)

namespace Slice
variable {t small enlarged : Frame} {z : WResult}

def gramZero (z : WResult) := decode 180 180 z.base[0]!
abbrev Smaller := Matrix (Fin 180) (Fin 178) S
/-- Membership is in the integral span of the smaller list, before
specialization. The constant injection uses the original disk slots. -/
def smallerOne (J : Smaller) : Submodule F Space where
  carrier := {x | Polynomial.C ∘ extendOne.mulVec x ∈ LinearMap.range J.mulVecLin}
  zero_mem' := by
    change Polynomial.C ∘ extendOne.mulVec 0 ∈ LinearMap.range J.mulVecLin
    rw [mulVec_zero,show Polynomial.C ∘ (0 : Fin 180 → F) = 0 by funext i; simp]
    exact Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy
    change Polynomial.C ∘ extendOne.mulVec (x+y) ∈ LinearMap.range J.mulVecLin
    rw [mulVec_add,show Polynomial.C ∘ (extendOne.mulVec x + extendOne.mulVec y) =
      Polynomial.C ∘ extendOne.mulVec x + Polynomial.C ∘ extendOne.mulVec y by funext i; simp]
    exact (LinearMap.range J.mulVecLin).add_mem hx hy
  smul_mem' := by
    intro a x hx
    rcases binary a with rfl|rfl
    · rw [zero_smul]
      change Polynomial.C ∘ extendOne.mulVec 0 ∈ LinearMap.range J.mulVecLin
      rw [mulVec_zero,show Polynomial.C ∘ (0 : Fin 180 → F) = 0 by funext i; simp]
      exact Submodule.zero_mem _
    · rwa [one_smul]

theorem reduce_member {J : Smaller} {x : Space} (hx : x ∈ smallerOne J) :
    extendOne.mulVec x ∈ LinearMap.range (J.map atZero).mulVecLin := by
  obtain ⟨w,e⟩ := hx
  change J.mulVec w = Polynomial.C ∘ extendOne.mulVec x at e
  refine ⟨atZero ∘ w,?_⟩
  funext i
  rw [mulVecLin_apply,← atZero.map_mulVec,e]
  simp [atZero]

theorem faithful_one (J : Smaller)
    (faithful : Disjoint (LinearMap.range (J.map atZero).mulVecLin)
      (LinearMap.ker (gramZero z).mulVecLin)) : Disjoint (smallerOne J) (rad z) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hr
  have zro : (gramZero z).mulVec (extendOne.mulVec x) = 0 := by
    rw [mulVec_mulVec,gramZero,restrict]
    exact hr
  apply extend_injective
  rw [mulVec_zero]
  exact Submodule.disjoint_def.mp faithful _ (reduce_member hx) zro

/-- N has nineteen independent homogeneous degree-one columns. Its
pairing misses the radical, so those columns fill the entire piece. -/
theorem smaller_dimension (h : Facts t z) (J : Smaller)
    (inj : Function.Injective (J.map atZero).mulVec)
    (sep : Disjoint (smallerOne J) (rad z))
    (selected : ∃ f : Fin 19 ↪ Fin 178, ∀ j, Piece t 1 (J.col (f j))) :
    finrank F (smallerOne J) = 19 := by
  obtain ⟨f,g⟩ := selected
  choose c hc using fun j => ((coordinates h.grades _).mp (g j)).exists
  have eq : extendOne.mulVecLin ∘ c = (J.map atZero).col ∘ f := by
    funext j i
    change extendOne.mulVec (c j) i = atZero (J.col (f j) i)
    rw [hc j]
    simp [atZero]
  have li : LinearIndependent F c := by
    apply LinearIndependent.of_comp extendOne.mulVecLin
    rw [eq]
    exact (mulVec_injective_iff.mp inj).comp f f.injective
  have inc : span F (Set.range c) ≤ smallerOne J := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change Polynomial.C ∘ extendOne.mulVec (c j) ∈ LinearMap.range J.mulVecLin
    rw [← hc j,range_mulVecLin]
    exact subset_span ⟨f j,rfl⟩
  have low := finrank_mono inc
  rw [finrank_span_eq_card li,Fintype.card_fin] at low
  have high := (smallerOne J ⊔ rad z).finrank_le
  rw [finrank_pi,Fintype.card_fin] at high
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (smallerOne J) (rad z)
  rw [sep.eq_bot,finrank_bot,(dims h).2.2] at sum
  omega

/-- The comparison for the original W4 output. A determinant over S,
nineteen homogeneous columns and one saved kernel dimension suffice.
In particular no statement about which
incoming columns meet the smaller span is assumed. -/
theorem notebook (trace : wFrames = some (t,small,enlarged))
    (result : w4FromRotation = some z) (cert : W4Certificate z)
    (J : Smaller) (unit : (Jᵀ * rawGram t z * J).det = 1)
    (selected : ∃ f : Fin 19 ↪ Fin 178, ∀ j, Piece t 1 (J.col (f j)))
    (saved : finrank F ↥(cycles z ⊓ smallerOne J) = 3) :
    Function.Bijective ((LinearMap.ker (gramZero z).mulVecLin).mkQ.comp (J.map atZero).mulVecLin) ∧
    KernelComparison (cycles z) (smallerOne J) (rad z) rOne (cols z).col ∧
    ∃ j, (cols z).col j ∉ smallerOne J ∧ (cols z).col j + rOne ∈ smallerOne J ∧
      (polyOut t z).mulVec (Polynomial.C ∘ (cols z).col j) = 0 ∧
      (polyOut t z).mulVec (Polynomial.C ∘ rOne) ≠ 0 ∧
      (rad z).mkQ ((cols z).col j) ≠ 0 ∧ (rad z).mkQ rOne = 0 := by
  have p := (Bool.and_eq_true_iff.mp four_replay).2
  rw [trace,result] at p
  simp only [wPass,Bool.and_eq_true] at p
  have u := specialize_unit _ _ unit
  rw [constant (data trace result) p.1.1.1.1.1.1] at u
  obtain ⟨sep,bij⟩ := smaller_quotient _ _ u cert.reducedGram
  have h := facts trace result
  have inj : Function.Injective (J.map atZero).mulVec :=
    fun _ _ e => bij.1 (congrArg (LinearMap.ker (gramZero z).mulVecLin).mkQ e)
  have faithful := faithful_one (z := z) J sep
  have size := smaller_dimension h J inj faithful selected
  have c := compare h (smallerOne J) size saved faithful
  obtain ⟨j,hj⟩ := c.column_outside
  have k := vanishes h.compose j
  obtain ⟨sum,_,different⟩ := c.quotient _ k hj
  rw [c.radical_dies] at different
  exact ⟨bij,c,j,hj,sum,(integral_kernel _).mpr k,
    fun bad => c.radical_not_kernel ((integral_kernel _).mp bad),different,c.radical_dies⟩

/-- All statements about the disk matrices alone, without any smaller list. -/
theorem actual :
    ∃ t small enlarged z, wFrames = some (t,small,enlarged) ∧ w4FromRotation = some z ∧
      W4Certificate z ∧ Facts t z ∧ shifts t z = true ∧
      (∀ i : Fin 180, degree t 0 i ≠ -5) ∧
      finrank F (cycles z) = 4 ∧ finrank F (fiberCycles z) = 5 ∧
      span F (Set.range (cols z).col) = cycles z ∧ Disjoint (cycles z) (rad z) ∧
      rad z = F ∙ rOne ∧ rOne ∉ cycles z ∧ fiberCycles z = cycles z ⊔ rad z := by
  obtain ⟨t,a,b,trace⟩ := actual_frames.2
  obtain ⟨z,result,cert⟩ := w4_certificate
  have h := facts trace result
  exact ⟨t,a,b,z,trace,result,cert,h,shift_checked trace result,skip h.grades,
    (dims h).1,(dims h).2.1,split_kernel h⟩

end Slice
end
end JFlat.Disk.W4Index
