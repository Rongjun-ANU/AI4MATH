/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortWeight

/-! The transfer on exterior colorings is a weighted partial permutation.
The preimage construction needs no dimension or nonemptiness hypothesis. -/
namespace JFlat.Disk.Transfer

noncomputable section
open scoped Classical

abbrev Slot {X : Type} (p : X → Ports) (j : Fin 4) := {x // Fits (p x) j}

variable {X K : Type} [Field K] (p : X → Ports) (r : Roots K)

def flow (j : Fin 4) : (Slot p j → K) →ₗ[K] (Slot p (j+1) → K) where
  toFun v y := if h : Fits (p y.val) j then weight r (p y.val) * v ⟨y.val,h⟩ else 0
  map_add' u v := by ext y; simp only [Pi.add_apply]; split <;> simp [mul_add]
  map_smul' a v := by ext y; simp only [Pi.smul_apply, RingHom.id_apply]; split <;>
    simp [mul_left_comm]

theorem disjoint (x : X) (j : Fin 4) (u : Fits (p x) j) (v : Fits (p x) (j+1)) :
    ¬ Fits (p x) (j+1+1) := by
  intro w
  exact (plus j).1 (unique_edge ((shared _ _).mp ⟨v,w⟩) ((shared _ _).mp ⟨u,v⟩))

theorem flow_chain (j : Fin 4) : (flow p r (j+1)).comp (flow p r j) = 0 := by
  ext v z
  simp only [LinearMap.comp_apply, flow, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply, Pi.zero_apply]
  split
  · rename_i h
    rw [dite_eq_right (fun t => disjoint p z.val j t h z.property),mul_zero]
  rfl

theorem flow_exact (j : Fin 4) :
    LinearMap.range (flow p r j) = LinearMap.ker (flow p r (j+1)) := by
  apply le_antisymm
  · exact LinearMap.range_le_ker_iff.mpr (flow_chain p r j)
  intro v hv
  change flow p r (j+1) v = 0 at hv
  refine ⟨fun x => if h : Fits (p x.val) (j+1) then
    (weight r (p x.val))⁻¹ * v ⟨x.val,h⟩ else 0, ?_⟩
  funext y
  by_cases h : Fits (p y.val) j
  · simp [flow,h,y.property,nonzero]
  have h' : Fits (p y.val) (j+1+1) := by
    rcases (split_at _ _).mp y.property with a|a
    · rw [add_sub_cancel_right] at a
      exact False.elim (h (((shared _ _).mpr a).1))
    exact ((shared _ _).mpr a).2
  have z := congrFun hv ⟨y.val,h'⟩
  simp [flow, y.property,nonzero] at z
  simp [flow,h,z]

end

end JFlat.Disk.Transfer
