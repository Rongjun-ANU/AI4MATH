/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Linear

/-! Exactness in the coloring field descends to the binary field. Project a
preimage coordinatewise using a linear retraction of the field inclusion. -/
namespace JFlat.Disk.Transfer

open Matrix
variable {n m l : ℕ} {K : Type} [Field K] (bit : F →+* K)
    {A : Mat m n} {B : Mat l m}

theorem retract : ∃ f : K → F, (∀ a, f (bit a) = a) ∧
    ∀ (x : Fin n → K) (M : Mat m n), M *ᵥ (f ∘ x) = f ∘ (M.map bit *ᵥ x) := by
  let := bit.toAlgebra
  have inj : Function.Injective (Algebra.linearMap F K) := bit.injective
  obtain ⟨f,h⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨f,fun a => LinearMap.congr_fun h a,?_⟩
  intro x M
  funext i
  simp only [mulVec,dotProduct,Function.comp_apply,Matrix.map_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change M i j • f (x j) = f (algebraMap F K (M i j) * x j)
  rw [← Algebra.smul_def,map_smul]

theorem descend (h : LinearMap.range (A.map bit).mulVecLin =
    LinearMap.ker (B.map bit).mulVecLin) :
    LinearMap.range A.mulVecLin = LinearMap.ker B.mulVecLin := by
  have extend {n m : ℕ} (M : Mat m n) (v : Fin n → F) :
      M.map bit *ᵥ (bit ∘ v) = bit ∘ (M *ᵥ v) :=
    funext fun i => (bit.map_mulVec M v i).symm
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have z : B.map bit *ᵥ (A.map bit *ᵥ (bit ∘ x)) = 0 :=
      LinearMap.mem_ker.mp (h ▸ (LinearMap.mem_range_self _ (bit ∘ x)))
    rw [extend,extend] at z
    apply LinearMap.mem_ker.mpr
    funext i
    apply bit.injective
    exact (congrFun z i).trans (map_zero bit).symm
  intro y hy
  have z : B.map bit *ᵥ (bit ∘ y) = 0 := by
    have w : B *ᵥ y = 0 := hy
    rw [extend,w]
    exact funext fun _ => map_zero _
  obtain ⟨x,hx⟩ := show bit ∘ y ∈ LinearMap.range (A.map bit).mulVecLin from
    h.symm ▸ LinearMap.mem_ker.mpr z
  obtain ⟨f,t,u⟩ := retract (n:=n) (m:=m) bit
  refine ⟨f ∘ x,?_⟩
  rw [mulVecLin_apply,u,← mulVecLin_apply,hx]
  exact funext fun i => t (y i)

theorem binary_exact (h : LinearMap.range A.mulVecLin = LinearMap.ker B.mulVecLin) :
    B*A = 0 ∧ A.rank + B.rank = m := by
  have z := LinearMap.range_le_ker_iff.mp h.le
  rw [← mulVecLin_mul] at z
  have d := B.mulVecLin.finrank_range_add_finrank_ker
  rw [← h,Module.finrank_pi,Fintype.card_fin,add_comm] at d
  exact ⟨Matrix.mulVec_injective (funext fun v =>
    (LinearMap.congr_fun z v).trans (Matrix.zero_mulVec v).symm),d⟩

end JFlat.Disk.Transfer
