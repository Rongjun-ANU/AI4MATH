/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Linear

/-! Binary matrices at E = 1 encode homogeneous entries of degree six times
a nonnegative exponent. Saturation is tested on the opposite-degree pairing. -/
namespace JFlat.Disk.Transfer

open Matrix

def Allowed (x y : ℤ) := ∃ k : ℕ, x - y = 6 * (k : ℤ)

theorem Allowed.trans {x y z : ℤ} (a : Allowed x y) (b : Allowed y z) :
    Allowed x z := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,t⟩ := b
  exact ⟨i+j, by omega⟩

variable {n m : ℕ}

def Graded (a : Fin n → ℤ) (b : Fin m → ℤ) (s : ℤ) (A : Mat m n) :=
  ∀ i j, A i j ≠ 0 → Allowed (a j + s) (b i)

def specialize (a : Fin n → ℤ) (b : Fin m → ℤ) (s : ℤ) (A : Mat m n) : Mat m n :=
  fun i j => if a j + s = b i then A i j else 0

structure Saturated (b : Fin m → ℤ) (G : Mat m m) : Prop where
  grades : Graded b (-b) 0 G
  full : (specialize b (-b) 0 G).rank = m

variable {b : Fin m → ℤ} {G : Mat m m}

theorem Saturated.unit_zero (g : Saturated b G) : IsUnit (specialize b (-b) 0 G) := by
  apply mulVec_surjective_iff_isUnit.mp
  apply mulVec_surjective_iff_rank_eq_card.mpr
  simpa using g.full

/-- A maximal offending degree would give a nonzero vector in the kernel
of the opposite-degree Gram matrix. The predicate can exclude all degrees
or just those forbidden in a single column. -/
theorem Saturated.support (g : Saturated b G) (bad : ℤ → Prop)
    (up : ∀ d e, bad d → Allowed e d → bad e) (v : Fin m → F)
    (test : ∀ i, bad (-b i) → (G *ᵥ v) i = 0) :
    ∀ j, bad (b j) → v j = 0 := by
  classical
  intro j h
  by_contra nz
  let U := Finset.univ.filter fun i => bad (b i) ∧ v i ≠ 0
  obtain ⟨k,hk,maximal⟩ := Finset.exists_max_image U b
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,h,nz⟩⟩
  obtain ⟨-,bk,vk⟩ := Finset.mem_filter.mp hk
  let w : Fin m → F := fun l => if b l = b k then v l else 0
  have van : specialize b (-b) 0 G *ᵥ w = 0 := by
    funext i
    by_cases hi : -b i = b k
    · rw [Pi.zero_apply, ← test i (hi.symm ▸ bk)]
      simp only [mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro l _
      by_cases gv : G i l = 0 ∨ v l = 0
      · rcases gv with t|t <;> simp [specialize,w,t]
      obtain ⟨gl,vl⟩ := not_or.mp gv
      have a : Allowed (b l) (b k) := by simpa [hi] using g.grades i l gl
      have le := maximal l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,up _ _ bk a,vl⟩)
      obtain ⟨_,hgap⟩ := a
      have eq : b l = b k := by omega
      simp [specialize,w,eq,hi]
    · simp only [mulVec,dotProduct,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases t : b l = b k
      · simp [specialize,t,Ne.symm hi]
      simp [w,t]
  have wz : w = 0 := mulVec_injective_iff_isUnit.mpr g.unit_zero
    (van.trans (mulVec_zero _).symm)
  exact vk (by simpa [w] using congrFun wz k)

end JFlat.Disk.Transfer
