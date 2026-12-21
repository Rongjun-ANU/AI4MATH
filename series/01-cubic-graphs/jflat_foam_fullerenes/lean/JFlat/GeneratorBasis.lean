/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.GeneratorMinors

/-! Freeness for the marked families from the homogeneous minors alone.
Choose a nonzero minor of maximal size, then one of least exponent at
that size. Cramer's rule now works over F[E] itself. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw
noncomputable section
open Matrix Polynomial Integral Submodule Module
variable {k n : ℕ} {w : Web} {D : View w} {C : Family D}
  {K : Type} [Field K] {r : Roots K} (L : C.ClosedLaw r)
  (xs ys : Fin k → C.Generator)

/-- Vanishing of all bordered minors makes testing on the chosen rows faithful. -/
def border (a : C.Generator) (i : Fin (k+1)) : S :=
  (-1) ^ i.val * (L.block ((Fin.cons a xs) ∘ i.succAbove) ys).det

theorem detect (nz : (L.block xs ys).det ≠ 0)
    (stop : ∀ u v : Fin (k+1) → C.Generator, (L.block u v).det = 0)
    (v : C.Generator → S) (hv : v ∈ L.lattice) (hz : ∀ i, v (xs i) = 0) : v = 0 := by
  funext a
  have rel : ∑ i : Fin (k+1), L.border xs ys a i *
      v ((Fin.cons a xs : Fin (k+1) → C.Generator) i) = 0 := by
    change v ∈ span S (Set.range L.function) at hv
    clear hz
    induction hv using Submodule.span_induction with
    | mem u h =>
      obtain ⟨b,rfl⟩ := h
      have e := stop (Fin.cons a xs) (Fin.cons b ys)
      rw [det_succ_column_zero] at e
      refine Eq.trans (Finset.sum_congr rfl ?_) e
      intro i _
      have same :
          (L.block (Fin.cons a xs) (Fin.cons b ys)).submatrix i.succAbove Fin.succ =
          L.block ((Fin.cons a xs) ∘ i.succAbove) ys := by
        ext m j : 1
        simp only [block,submatrix_apply,of_apply,Fin.cons_succ,Function.comp_apply]
      rw [same,border]
      simp only [block,of_apply,Fin.cons_zero]
      ac_rfl
    | zero => simp
    | add u v _ _ hu hv => simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hu,hv,add_zero]
    | smul c u _ h =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (L.border xs ys a _ ) c,
        ← Finset.mul_sum,h,mul_zero]
  have co : L.border xs ys a 0 = (L.block xs ys).det := by
    have e : (Fin.cons a xs) ∘ (0 : Fin (k+1)).succAbove = xs := by
      funext i
      rw [Fin.succAbove_zero,Function.comp_apply,Fin.cons_succ]
    rw [border,e,Fin.val_zero,pow_zero,one_mul]
  rw [Fin.sum_univ_succ,co] at rel
  simp only [Fin.cons_zero,Fin.cons_succ,hz,mul_zero,Finset.sum_const_zero,add_zero] at rel
  exact (mul_eq_zero.mp rel).resolve_left nz

def probe : L.lattice →ₗ[S] (Fin k → S) :=
  LinearMap.pi fun i => (LinearMap.proj (xs i)).comp L.lattice.subtype

theorem probe_sum (c : Fin k → S) :
    L.probe xs (∑ i, c i • L.generator (ys i)) = (L.block xs ys).mulVec c := by
  rw [map_sum]
  funext i
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem independent (nz : (L.block xs ys).det ≠ 0) :
    LinearIndependent S (fun i => L.generator (ys i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have e := L.probe_sum xs ys c
  rw [hc,map_zero] at e
  have f := mulVec_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero nz)
    (e.symm.trans (mulVec_zero _).symm)
  exact congrFun f

theorem solve (nz : (L.block xs ys).det ≠ 0)
    (least : ∀ z, (L.block xs ys).det ∣ (L.block xs z).det) (b : C.Generator) :
    ∃ c, (L.block xs ys).mulVec c = L.probe xs (L.generator b) := by
  let A := L.block xs ys
  let v := L.probe xs (L.generator b)
  have step (i : Fin k) : A.det ∣ A.cramer v i := by
    rw [cramer_apply]
    have e : A.updateCol i v = L.block xs (Function.update ys i b) := by
      ext j m : 1
      rw [updateCol_apply]
      by_cases q : m = i
      · subst m
        simp only [↓reduceIte,block,of_apply,Function.update_self]
        rfl
      · simp only [q,↓reduceIte,block,of_apply,Function.update_of_ne q]
        rfl
    rw [e]
    exact least _
  choose c hc using step
  have h : A.cramer v = A.det • c := funext hc
  have eq := A.mulVec_cramer v
  rw [h,mulVec_smul] at eq
  exact ⟨c,funext fun i => mul_left_cancel₀ nz (congrFun eq i)⟩

theorem basis (nz : (L.block xs ys).det ≠ 0)
    (stop : ∀ u v : Fin (k+1) → C.Generator, (L.block u v).det = 0)
    (least : ∀ z, (L.block xs ys).det ∣ (L.block xs z).det) : L.Rank k := by
  have generates : ⊤ ≤ span S (Set.range fun i => L.generator (ys i)) := by
    rw [← L.generate]
    apply span_le.mpr
    rintro _ ⟨b,rfl⟩
    obtain ⟨c,hc⟩ := L.solve xs ys nz least b
    rw [← L.probe_sum] at hc
    let v := ∑ i, c i • L.generator (ys i)
    have e : v = L.generator b := by
      apply sub_eq_zero.mp
      apply Subtype.ext
      exact L.detect xs ys nz stop _ (v - L.generator b).property
        (fun i => sub_eq_zero.mpr (congrFun hc i))
    rw [← e]
    exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span ⟨i,rfl⟩)
  exact ⟨(Basis.mk (L.independent xs ys nz) generates).map L.universal.symm⟩

theorem finite_rank (upper : ∀ {m} (u v : Fin m → C.Generator), (L.block u v).det ≠ 0 → m ≤ n) :
    ∃ k ≤ n, L.Rank k := by
  classical
  let good (m : ℕ) := ∃ u v : Fin m → C.Generator, (L.block u v).det ≠ 0
  have start : good 0 := ⟨Fin.elim0,Fin.elim0,by rw [det_isEmpty]; exact one_ne_zero⟩
  let m := Nat.findGreatest good n
  obtain ⟨u,v,nonzero⟩ := (Nat.findGreatest_spec (Nat.zero_le n) start : good m)
  have stop (x y : Fin (m+1) → C.Generator) : (L.block x y).det = 0 := by
    by_contra nz
    exact Nat.not_succ_le_self m (Nat.le_findGreatest (upper x y nz) (show good (m+1) from ⟨x,y,nz⟩))
  let power (q : ℕ) := ∃ y, (L.block u y).det = X ^ q
  have ex : ∃ q, power q := ⟨_,v,(L.minor u v nonzero).1⟩
  obtain ⟨z,hz⟩ := Nat.find_spec ex
  refine ⟨m,upper u v nonzero,L.basis u z (by rw [hz]; exact pow_ne_zero _ X_ne_zero) stop ?_⟩
  intro xs
  by_cases h : (L.block u xs).det = 0
  · rw [h]; exact dvd_zero _
  have eq := (L.minor u xs h).1
  rw [eq,hz]
  exact pow_dvd_pow _ (Nat.find_min' ex ⟨xs,eq⟩)

theorem bounded (P : Points.Expansion C) (dim : n = (enumerate w).size) :
    ∃ k ≤ n, P.law.Rank k :=
  P.law.finite_rank fun u v h => bound_minor u v P dim h

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Family.ClosedLaw
