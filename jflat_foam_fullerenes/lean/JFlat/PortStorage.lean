/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortFlow

/-! The C++ convention stores each coordinate multiplied by a power of ω.
The exponent uses the 02-circle count. The parity assumption is explicit. -/
namespace JFlat.Disk.Transfer

noncomputable section
open scoped Classical
variable {K X : Type} [Field K] (r : Roots K)

def store {I : Type} (d : I → ℤ) (v : I → K) (x : I) := r.w ^ d x * v x

theorem recover_store {I : Type} (d : I → ℤ) (v : I → K) : store r (-d) (store r d v) = v := by
  funext i
  simp only [store,Pi.neg_apply,← mul_assoc,← zpow_add₀ r.nonzero,neg_add_cancel,zpow_zero,one_mul]

theorem weighted_dot {I : Type} [Fintype I] (d : I → ℤ) (v u : I → K) :
    (∑ i, r.w ^ d i * store r d v i * store r d u i) = v ⬝ᵥ u := by
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  have h : r.w ^ d i * r.w ^ d i * r.w ^ d i = 1 := by
    rw [← zpow_add₀ r.nonzero,← zpow_add₀ r.nonzero,show d i+d i+d i = 3*d i by omega,
      zpow_mul,r.third,one_zpow]
  unfold store
  calc
    _ = (r.w ^ d i * r.w ^ d i * r.w ^ d i) * (v i * u i) := by ac_rfl
    _ = _ := by rw [h,one_mul]

def powerStored (p : Ports) (d e : ℤ) :=
  -middleEuler p.colors 2 - (middleEuler p.colors 1 + e - d) / 2

theorem power_eq (p : Ports) (d e : ℤ) (h : 2 ∣ middleEuler p.colors 1 + e - d) :
    r.w ^ (powerStored p d e) * r.w ^ d = r.w ^ e * weight r p := by
  obtain ⟨k,t⟩ := h
  rw [weight,index,r.power,← zpow_add₀ r.nonzero,← zpow_add₀ r.nonzero]
  have u : e + (middleEuler p.colors 1 + 2*middleEuler p.colors 2) =
      powerStored p d e + d + 3*(k + middleEuler p.colors 2) := by unfold powerStored; omega
  rw [u,zpow_add₀ r.nonzero (powerStored p d e + d),zpow_mul,r.third,one_zpow,mul_one]

variable (p : X → Ports) (j : Fin 4)
    (d : Slot p j → ℤ) (e : Slot p (j+1) → ℤ)

def storedFlow (v : Slot p j → K) (y : Slot p (j+1)) :=
  if h : Fits (p y.val) j then
    r.w ^ (powerStored (p y.val) (d ⟨y.val,h⟩) (e y)) * v ⟨y.val,h⟩ else 0

theorem conjugate (even : ∀ y : Slot p (j+1), ∀ h : Fits (p y.val) j,
    2 ∣ middleEuler (p y.val).colors 1 + e y - d ⟨y.val,h⟩) (v : Slot p j → K) :
    storedFlow r p j d e (store r d v) = store r e (flow p r j v) := by
  funext y
  by_cases h : Fits (p y.val) j
  · simp only [storedFlow,store,flow,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left h,
      ← mul_assoc,power_eq r _ _ _ (even y h)]
  simp [storedFlow,store,flow,h]

end

end JFlat.Disk.Transfer
