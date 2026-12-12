import HomologicalSnark.ShoreSpan

/-! Dual degree equations and saturation of bipartite matching models.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

/-- Connectedness in a form stable under contraction. -/
def Joined : Prop :=
  ∀ P : V → Prop, (∀ e, P (H.left e) ↔ P (H.right e)) → ∀ v w, P v → P w

theorem Joined.side {H : LooplessGraph V E} (conn : Joined H) (A : Finset V)
    (out : Aᶜ.Nonempty) : Joined (H.onSide A) := by
  intro P good v w
  have surj : Function.Surjective (sideMap A) := by
    rintro (_|a)
    · obtain ⟨t,ht⟩ := out
      exact ⟨t,by simp [sideMap,Finset.mem_compl.mp ht]⟩
    · exact ⟨_,sideMap_some A a⟩
  obtain ⟨i,rfl⟩ := surj v
  obtain ⟨j,rfl⟩ := surj w
  refine conn (P ∘ sideMap A) (fun e => ?_) i j
  by_cases h : H.left e ∈ A ∨ H.right e ∈ A
  · exact good ⟨e,h⟩
  push Not at h
  simp [sideMap,h]

theorem vertex_potential (L : (E → ℝ) →ₗ[ℝ] ℝ)
    (zero : ∀ x, (∀ v, H.degree x v = 0) → L x = 0) :
    ∃ f : V → ℝ, ∀ e, f (H.left e) + f (H.right e) = L (castZ (edgeUnit e)) := by
  let D := degrees H
  obtain ⟨r,hr⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨t,ht⟩ := (L.comp r).exists_extend
  refine ⟨fun v => t (point v),fun e => ?_⟩
  let x := castZ (edgeUnit e)
  have d : D (r (D.rangeRestrict x) - x) = 0 := by
    have h : D.rangeRestrict (r (D.rangeRestrict x)) = D.rangeRestrict x :=
      DFunLike.congr_fun hr (D.rangeRestrict x)
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val h
  have h := zero _ (show ∀ v, H.degree (r (D.rangeRestrict x) - x) v = 0 from
    fun v => congrFun d v)
  rw [map_sub,sub_eq_zero] at h
  rw [← map_add,← show degrees H x = point (H.left e) + point (H.right e) from degree_unit H e]
  exact (DFunLike.congr_fun ht (D.rangeRestrict x)).trans h

theorem weighted_degree (x : E → ℝ) (f : V → ℝ) :
    ∑ v, H.degree x v * f v = ∑ e, x e * (f (H.left e) + f (H.right e)) := by
  simp only [degree,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have h (v) : (if H.Incident v e then x e else 0) * f v =
      (if v = H.left e then x e * f v else 0) + (if v = H.right e then x e * f v else 0) := by
    have diff := H.loopless e
    unfold Incident
    split_ifs <;> first | simp; done | grind
  simp [h,Finset.sum_add_distrib,mul_add]

theorem sign_parity {f : V → ℤ} (unit : ∀ v, f v = 1 ∨ f v = -1) (A : Finset V) :
    ∃ k : ℤ, ∑ v ∈ A, f v = A.card + 2 * k := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert v T hv ih =>
    obtain ⟨k,h⟩ := ih
    rw [Finset.sum_insert hv,Finset.card_insert_of_notMem hv,h]
    rcases unit v with a|a
    · exact ⟨k,by omega⟩
    · exact ⟨k-1,by omega⟩

theorem degree_of_sign {f : V → ℤ} (unit : ∀ v, f v = 1 ∨ f v = -1)
    (opposite : ∀ e, f (H.left e) + f (H.right e) = 0) : DegreeOnly H := by
  intro x nonneg reg
  refine ⟨nonneg,reg,fun A odd => ?_⟩
  let g (v : V) := if v ∈ A then (f v : ℝ) else 0
  have eq : ∑ v, H.degree x v * g v = ((∑ v ∈ A, f v : ℤ) : ℝ) := by
    simp [reg,g,Finset.sum_ite_mem]
  rw [weighted_degree] at eq
  have bound : 1 ≤ |(∑ v ∈ A, f v : ℤ)| := by
    obtain ⟨k,h⟩ := sign_parity unit A
    obtain ⟨j,hj⟩ := odd
    rw [h]
    rcases le_total 0 ((A.card:ℤ)+2*k) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have b : (1:ℝ) ≤ |((∑ v ∈ A, f v : ℤ) : ℝ)| := by exact_mod_cast bound
  rw [← eq] at b
  refine b.trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [cutMass,cut,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro e _
  have o : (f (H.left e) : ℝ) + (f (H.right e) : ℝ) = 0 := by exact_mod_cast opposite e
  rw [abs_mul,abs_of_nonneg (nonneg e)]
  by_cases l : H.left e ∈ A <;> by_cases r : H.right e ∈ A
  · simp [g,l,r,Crosses,o]
  · rcases unit (H.left e) with t|t <;> simp [g,l,r,Crosses,t]
  · rcases unit (H.right e) with t|t <;> simp [g,l,r,Crosses,t]
  · simp [g,l,r,Crosses]

theorem no_sign (fail : Failure H) (conn : Joined H) {f : V → ℝ}
    (opposite : ∀ e, f (H.left e) + f (H.right e) = 0) (v) : f v = 0 := by
  by_contra nz
  have nonzero (w) : f w ≠ 0 :=
    conn (fun t => f t ≠ 0) (fun e => by have := opposite e; dsimp; constructor <;> intro h <;> intro z <;> apply h <;> linarith) v w nz
  let g (w) : ℤ := if 0 < f w then 1 else -1
  letI : Nonempty V := ⟨v⟩
  apply fail.fails
  apply saturated_of_degree H fail.covered
  apply degree_of_sign H (f:=g) (by intro w; unfold g; split <;> simp)
  intro e
  have o := opposite e
  have n := nonzero (H.left e)
  unfold g
  split_ifs <;> first | norm_num; done | exfalso; apply n; linarith

end HomologicalSnark.ActiveEdmonds
end
