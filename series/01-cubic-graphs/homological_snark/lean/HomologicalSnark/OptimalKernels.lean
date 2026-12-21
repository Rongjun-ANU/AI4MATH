import HomologicalSnark.BlanusaResults

/-! Realization of the optimal Blanusa kernels by linear maps on the entire graph cycle space.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BlanusaCensus
open BinarySubspaces CensusCheck Presentation

def Dim (s : Code) (d : Nat) := ∃ vs : List V, vs.length = d ∧ Independent vs ∧ s = mask (sums vs)

def RealizedKernel (c : Chart) (G : Presentation 27) (r : Nat) (s : Code) :=
  ∃ L : G.CycleMap r, L.SumFreeImage ∧ ∀ v, has s v = true ↔ L.read (c.embed v) = 0

private abbrev Forms := List (List (Fin 27))
private def checks (c : Chart) (s : Code) (f : Forms) :=
  (vectors 9).all fun v => has s v == (linearForms f (c.embed v) == 0)

private def formsOne : List Forms := [
  [[3,5,6,13,14],[0,3,4,5],[2,4,5,6,13,14],[0,1,2,4,6,13,14]],
  [[0,1,5,13,14],[0,3,4,5],[2,4,5,6,13,14],[2,3,4,13,14]]]
private def formsTwo : List Forms := [
  [[1,2,6,13,14],[1,2,3,13,14],[0,2,4,13,14],[0,1,2,3,6,7,13,14],[0,1,3,4,6,7]],
  [[1,2,7,13],[3,6],[0,2,4,13,14],[0,3,6,14],[0,1,3,4,6,7]],
  [[1,2,7,13],[2,4],[0,3,6,13,14],[0,2,4,14],[0,1,3,4,6,7]],
  [[0,1,2,13,14],[0,1,2,3,6,13,14],[2,4,6,13,14],[1,2,3,7,13,14],[2,3,4,6,7,13,14]]]

private theorem span_cycle {G : Presentation 27} {z} (hz : FactorSpan G z) : G.IsCycle z := by
  induction hz with
  | zero => exact G.zero_isCycle
  | factor h => exact h.isCycle
  | add _ _ hx hy => exact xor_isCycle hx hy

private theorem optimal {c G T d r} (coords : Coordinates c G)
    (exactRow : ∀ s, s ∈ codes T d ↔ IsSubspaceOfDim c.pool s d) (forms : List Forms)
    (checked : ∀ s ∈ codes T d, ∃ f ∈ forms, f.length = r ∧ checks c s f = true) (s : Code) :
    s ∈ codes T d ↔ Dim s d ∧ RealizedKernel c G r s := by
  constructor
  · intro hs
    obtain ⟨vs,len,ind,ok,eq⟩ := (exactRow s).mp hs
    obtain ⟨f,_,rfl,hf⟩ := checked s hs
    let L := G.formMap f
    have kernel (v : V) : has s v = true ↔ L.read (c.embed v) = 0 := by
      have k := eq_of_beq (List.all_eq_true.mp hf v (mem_vectors _))
      have cy := span_cycle ((coords.span_eq _).mpr ⟨v,rfl⟩)
      simp only [L,CycleMap.read,dite_eq_left cy,formMap,k,beq_iff_eq]
    refine ⟨⟨vs,len,ind,eq⟩,L,(sumFree_iff_kernel_avoids L).mpr ?_,kernel⟩
    intro z bad zero
    obtain ⟨a,b,e,ha,hb,he,sumEq⟩ := bad
    have sp : FactorSpan G z := sumEq ▸ FactorSpan.add (FactorSpan.add (.factor ha) (.factor hb)) (.factor he)
    obtain ⟨v,rfl⟩ := (coords.span_eq z).mp sp
    have mem := (kernel v).mpr zero
    rw [eq] at mem
    exact (coords.allowed v).mp (ok _ ((has_mask _ _).mp mem)) ⟨a,b,e,ha,hb,he,sumEq⟩
  · rintro ⟨⟨vs,len,ind,eq⟩,L,sf,kernel⟩
    refine (exactRow s).mpr ⟨vs,len,ind,?_,eq⟩
    intro v hv
    apply (coords.allowed v).mpr
    intro bad
    have mem : has s v = true := eq ▸ (has_mask _ _).mpr hv
    exact (sumFree_iff_kernel_avoids L).mp sf _ bad ((kernel v).mp mem)

set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

private theorem checked_rows {c : Chart} {ss : List Code} {forms : List Forms} {r : Nat}
    (h : ss.all (fun s => forms.any (fun f => f.length == r && checks c s f)) = true) :
    ∀ s ∈ ss, ∃ f ∈ forms, f.length = r ∧ checks c s f = true := by
  simpa only [List.all_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] using h

theorem first_optimal_kernels (s : Code) : s ∈ codes CensusData.first 5 ↔
    Dim s 5 ∧ RealizedKernel first blanusaOne 4 s :=
  optimal first_coordinates (first_subspaces 5 (by decide)) formsOne (checked_rows (by decide +kernel)) s

theorem second_optimal_kernels (s : Code) : s ∈ codes CensusData.second 4 ↔
    Dim s 4 ∧ RealizedKernel second blanusaTwo 5 s :=
  optimal second_coordinates (second_subspaces 4 (by decide)) formsTwo (checked_rows (by decide +kernel)) s

end HomologicalSnark.BlanusaCensus
