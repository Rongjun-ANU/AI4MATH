/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortWebKeys
import JFlat.PortFlow

/-! The differential on the Tait colorings of the four webs, including
the original web at position zero. Its entries use the actual exterior keys. -/
namespace JFlat.Disk.Transfer

noncomputable section
open scoped Classical

namespace Exterior
variable {w : Web} (E : Exterior) (h : E.IsCut w) {K : Type} [Field K] (r : Roots K)

abbrev Color (w : Web) (j : Fin 4) := Exhaust.Coloring (E.webs w)[j.val]!

def reindex (j : Fin 4) : (Slot E.read j → K) ≃ₗ[K] (E.Color w j → K) :=
  LinearEquiv.funCongrLeft K K (E.identifyCut h j)

def transfer (j : Fin 4) : (E.Color w j → K) →ₗ[K] (E.Color w (j+1) → K) :=
  (E.reindex h (j+1)).toLinearMap.comp
    ((flow E.read r j).comp (E.reindex h j).symm.toLinearMap)

theorem act (j : Fin 4) (v : Slot E.read j → K) :
    E.transfer h r j (E.reindex h j v) = E.reindex h (j+1) (flow E.read r j v) := by
  simp [transfer]

theorem exact (j : Fin 4) :
    LinearMap.range (E.transfer h r j) = LinearMap.ker (E.transfer h r (j+1)) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := (E.reindex (K:=K) h j).surjective v
    rw [LinearMap.mem_ker,E.act,E.act,← LinearMap.comp_apply,flow_chain,
      LinearMap.zero_apply,map_zero]
  intro y hy
  obtain ⟨v,rfl⟩ := (E.reindex (K:=K) h (j+1)).surjective y
  rw [LinearMap.mem_ker,E.act,map_eq_zero_iff _ (E.reindex h _).injective] at hy
  have hv : v ∈ LinearMap.range (flow E.read r j) := by
    rw [flow_exact,LinearMap.mem_ker]
    exact hy
  obtain ⟨x,rfl⟩ := hv
  exact ⟨_,E.act h r j x⟩

theorem chain (j : Fin 4) :
    (E.transfer h r (j+1)).comp (E.transfer h r j) = 0 :=
  LinearMap.range_le_ker_iff.mp (E.exact h r j).le

theorem entry (j : Fin 4) (C : E.Color w j) (D : E.Color w (j+1)) :
    E.transfer h r j (Pi.single C 1) D =
      if (E.identifyCut h j C).val = (E.identifyCut h (j+1) D).val
      then weight r (E.read (E.identifyCut h j C).val) else 0 := by
  let x := E.identifyCut h j C
  let y := E.identifyCut h (j+1) D
  change (if t : Fits (E.read y.val) j then
    weight r (E.read y.val) * (Pi.single C 1 : E.Color w j → K) ((E.identifyCut h j).symm ⟨y.val,t⟩)
    else 0) = if x.val = y.val then weight r (E.read x.val) else 0
  by_cases eq : x.val = y.val
  · have t : Fits (E.read y.val) j := eq ▸ x.property
    have k : (⟨y.val,t⟩ : Slot E.read j) = x := Subtype.ext eq.symm
    rw [dite_eq_left t,k,ite_eq_left eq,← eq]
    simp [x]
  rw [ite_eq_right eq]
  split
  · rename_i t
    have ne : (E.identifyCut h j).symm ⟨y.val,t⟩ ≠ C := by
      intro he
      exact eq (congrArg Subtype.val ((E.identifyCut h j).symm_apply_eq.mp he).symm)
    simp [Pi.single_eq_of_ne ne]
  rfl

theorem entry_key (nodup : E.legs.Nodup) (j : Fin 4) (C : E.Color w j) (D : E.Color w (j+1))
    (f g : ℕ → ℕ) (u : (edges (E.webs w)[j.val]!).map f = C.val)
    (v : (edges (E.webs w)[(j+1).val]!).map g = D.val) :
    E.transfer h r j (Pi.single C 1) D =
      if E.listed w j f = E.listed w (j+1) g then
        r.val ((middle j.val ((E.listed w j f).take 4)).getD 0) else 0 := by
  rw [E.entry h r,← E.match_iff h nodup j (j+1) C D f g u v]
  split
  · rename_i t
    have e := (E.match_iff h nodup _ _ _ _ _ _ u v).mp t
    have k : Fits (E.read (E.identifyCut h j C).val) (j+1) := by
      rw [e]
      exact (E.identifyCut h (j+1) D).property
    rw [E.listed_eq h nodup j C f u,E.first_four,
      (code_iff _ _).mpr ⟨(E.identifyCut h j C).property,k⟩]
    rfl
  rfl

end Exterior
end

end JFlat.Disk.Transfer
