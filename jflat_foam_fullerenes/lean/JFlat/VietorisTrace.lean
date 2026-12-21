/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.VietorisRecursion

/-! Finite alternating traces. The empty word has sign +1, so the
trace of the identity will be one minus the Euler characteristic. -/

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
noncomputable section
open Set Topology Rays
open scoped Classical

variable {x y : XYZ} {w v u : Word} {c b : Chains} {A B C : Op}

abbrev Base := Finset Word
variable {K L : Base}

def Maps (A : Op) (K L : Base) := ∀ w ∈ K, ∀ v, A (pt w) v ≠ 0 → v ∈ L

def tr (K : Base) (A : Op) : ℤ := ∑ w ∈ K, (-1:ℤ)^w.length * A (pt w) w

theorem Maps.comp (b : Maps B L K) (a : Maps A K L) : Maps (B.comp A) K K := by
  intro w i v h
  obtain ⟨u,k,g⟩ := spread B h
  exact b _ (a w i u k) v g

theorem unfold_at (a : Maps A K L) (i : w ∈ K) (B : Op) (v : Word) :
    B (A (pt w)) v = ∑ u ∈ L, A (pt w) u * B (pt u) v := by
  have e : ∑ u ∈ L, A (pt w) u • pt u = A (pt w) := by
    refine Eq.trans ?_ (expand (A (pt w)))
    symm
    apply Finset.sum_subset
    · exact fun u m => a w i u (Finsupp.mem_support_iff.mp m)
    intro u _ m
    rw [Finsupp.notMem_support_iff.mp m,zero_smul]
  conv_lhs => rw [← e]
  rw [map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem rotate (a : Maps A K L) (b : Maps B L K) (z : ℤ)
    (p : ∀ w v, A (pt w) v ≠ 0 → (-1:ℤ)^w.length = z * (-1)^v.length) :
    tr K (B.comp A) = z * tr L (A.comp B) := by
  have e {X Y} {F G : Op} (f : Maps F X Y) :
      tr X (G.comp F) = ∑ w ∈ X, ∑ v ∈ Y,
        (-1:ℤ)^w.length * (F (pt w) v * G (pt v) w) := by
    apply Finset.sum_congr rfl
    intro w i
    rw [LinearMap.comp_apply,unfold_at f i,Finset.mul_sum]
  rw [e a,e b,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases m : A (pt w) v = 0
  · simp [m]
  rw [p w v m]
  ring

theorem trace_swap (a : Maps A K L) (b : Maps B L K) (g : Graded A) :
    tr K (B.comp A) = tr L (A.comp B) := by
  simpa using rotate a b 1 (fun w v h => by rw [g _ _ h,one_mul])

theorem trace_homotopy (k : Maps d K K) (g : Maps C K K)
    (p : ∀ w ∈ K, d (C (pt w)) = A (pt w) - B (pt w) - C (d (pt w))) :
    tr K A = tr K B := by
  have t : tr K (C.comp d) = (-1) * tr K (d.comp C) := by
    apply rotate k g
    intro w v e
    rw [← (face e).2,pow_succ,mul_comm]
  have r : tr K (d.comp C) = tr K A - tr K B - tr K (C.comp d) := by
    unfold tr
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w i
    simp only [LinearMap.comp_apply,p _ i,Finsupp.sub_apply,mul_sub]
  omega

theorem tr_id (K : Base) : tr K LinearMap.id = ∑ w ∈ K, (-1 : ℤ)^w.length := by
  simp [tr,pt]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep.Vietoris
