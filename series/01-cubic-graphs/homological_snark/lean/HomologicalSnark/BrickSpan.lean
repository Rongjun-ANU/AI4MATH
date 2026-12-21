import HomologicalSnark.ShoreLattices

/-! Dimension and minimum degree of a graph without internal tight cuts.
The argument works with arbitrary edge multiplicities.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

abbrev realSpace := Submodule.span ℝ (Set.range H.indicator)
abbrev faceSpace (S : Finset V) := Submodule.span ℝ {x | ∃ M ∈ onCut H S, H.indicator M = x}
abbrev integralSpace := Submodule.span ℤ (Set.range (imatch H))

theorem cut_number (M : H.Matching) (S : Finset V) :
    H.cutMass (H.indicator M) S = ((M.val ∩ H.cut S).card : ℝ) := by
  rw [cutMass]
  simp only [indicator,Finset.sum_boole]
  rw [show (H.cut S).filter (· ∈ M.val) = M.val ∩ H.cut S by ext; simp [and_comm]]

theorem vertex_degree_ge_three (large : 5 ≤ Fintype.card V) (no : ∀ S, ¬ InternalTight H S)
    (v : V) : 3 ≤ (Finset.univ.filter (H.Incident v)).card := by
  by_contra! low
  let other (e) := if H.left e = v then H.right e else H.left e
  let N := insert v ((Finset.univ.filter (H.Incident v)).image other)
  have small : N.card ≤ 3 := (Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (Finset.card_image_le.trans (show _ ≤ 2 by omega)))
  obtain ⟨S,sub,_,three⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ N) small (by rw [Finset.card_univ];omega)
  have big := Finset.card_add_card_compl S
  apply no S
  refine ⟨by rw [three]; decide,by omega,by omega,fun M => ?_⟩
  obtain ⟨e,⟨he,atV⟩,_⟩ := M.property v
  have h : other e ∈ S := sub (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,atV⟩,rfl⟩))
  have hv : v ∈ S := sub (Finset.mem_insert_self ..)
  have inS : H.left e ∈ S ∧ H.right e ∈ S := by
    simp only [other] at h
    unfold Incident at atV
    split at h <;> grind
  have count : (M.val ∩ H.cut S).card + 2 ≤ S.card := by
    let w (d : E) := (if d ∈ H.cut S then (1 : ℕ) else 0) + (if d = e then 2 else 0)
    have eq : ∑ d ∈ M.val, w d = (M.val ∩ H.cut S).card + 2 := by
      simp only [w,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,Finset.sum_ite_eq',he,ite_true]
      congr 2
    rw [← eq,← H.matching_incidence_count M]
    apply Finset.sum_le_sum
    intro d _
    by_cases de : d = e
    · subst d; simp [w,inS.1,inS.2,Crosses]
    · by_cases l : H.left d ∈ S <;> by_cases r : H.right d ∈ S <;> simp [w,de,l,r,Crosses]
  obtain ⟨k,hk⟩ := matching_cut_size H M S
  rw [onCut_iff,cut_number,Nat.cast_eq_one]
  omega

theorem three_vertices_le (large : 5 ≤ Fintype.card V) (no : ∀ S, ¬ InternalTight H S) :
    3 * Fintype.card V ≤ 2 * Fintype.card E := by
  calc
    _ = ∑ _ : V, (3 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ v : V, (Finset.univ.filter (H.Incident v)).card :=
      Finset.sum_le_sum fun v _ => vertex_degree_ge_three H large no v
    _ = _ := by
      have count (v : V) : (Finset.univ.filter (H.Incident v)).card =
          ∑ e : E, if H.Incident v e then (1:ℕ) else 0 := by simp
      simp_rw [count]
      rw [Finset.sum_comm]
      simp_rw [H.incidence_sum]
      simp [Nat.mul_comm]

theorem of_feasible (even : Even (Fintype.card V)) {x} (hx : x ∈ H.constraintPolytope) :
    x ∈ realSpace H := by
  obtain ⟨p,_,rfl⟩ := (H.mem_polytope_iff x).mp ((H.polytope_eq_constraints even).symm ▸ hx)
  have eq : H.mean p = ∑ M, p M • H.indicator M := by funext e; simp [mean,Finset.sum_apply]
  rw [eq]
  exact (realSpace H).sum_mem (fun M _ => (realSpace H).smul_mem _ (Submodule.subset_span ⟨M,rfl⟩))

/-- All degree-zero perturbations are in the real matching span. -/
theorem brick_direction [Nonempty E] (even : Even (Fintype.card V)) (covered : Covered H)
    (no : ∀ S, ¬ InternalTight H S) (u : E → ℝ) (deg : ∀ v, H.degree u v = 0) :
    u ∈ realSpace H := by
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨M,_⟩ := covered e
  haveI : Nonempty H.Matching := ⟨M⟩
  have cardP : 0 < (Fintype.card H.Matching : ℝ) := by exact_mod_cast Fintype.card_pos
  let w := fun _ : H.Matching => (Fintype.card H.Matching : ℝ)⁻¹
  have wp (N) : 0 < w N := inv_pos.mpr cardP
  have total : ∑ N, w N = 1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ cardP.ne'
  let y := H.mean w
  have feas : y ∈ H.constraintPolytope := H.polytope_subset_constraintPolytope
    ((H.mem_polytope_iff y).mpr ⟨w,⟨fun N => (wp N).le,total⟩,rfl⟩)
  have pos (d) : 0 < y d := by
    obtain ⟨N,hit⟩ := covered d
    exact Finset.sum_pos' (fun a _ => mul_nonneg (wp a).le (H.indicator_nonneg _ _))
      ⟨N,Finset.mem_univ _,by simpa [indicator,hit] using wp N⟩
  have tight (D : Finset V) (ho : Odd D.card) (ht : H.cutMass y D = 1) :
      0 ≤ H.cutMass u D := by
    have all (A : H.Matching) : A ∈ onCut H D := by
      rw [onCut_iff]
      have ge (N : H.Matching) := (H.indicator_mem_constraintPolytope N).2.2 D ho
      apply le_antisymm _ (ge A)
      by_contra! strict
      have lt := Finset.sum_lt_sum (s:=Finset.univ)
        (fun N _ => le_mul_of_one_le_right (wp N).le (ge N))
        ⟨A,Finset.mem_univ _,lt_mul_of_one_lt_right (wp A) strict⟩
      rw [total,cut_expected H D Finset.univ w H.indicator y (fun _ => rfl),ht] at lt
      exact lt_irrefl _ lt
    have size := Finset.card_add_card_compl D
    have either : D.card = 1 ∨ Dᶜ.card = 1 := by
      obtain ⟨i,hi⟩ := ho
      obtain ⟨j,hj⟩ := even
      by_contra! both
      exact no D ⟨⟨i,hi⟩,by omega,by omega,all⟩
    have singleton (S : Finset V) (h : S.card = 1) : H.cutMass u S = 0 := by
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h
      rw [cutMass_singleton,deg]
    rcases either with h|h
    · exact (singleton D h).symm.le
    · simpa [cutMass] using (singleton Dᶜ h).symm.le
  obtain ⟨t,ht,move⟩ := perturb H feas pos u deg tight
  have z := (realSpace H).sub_mem (of_feasible H even move) (of_feasible H even feas)
  simpa only [add_sub_cancel_left,inv_smul_smul₀ ht.ne'] using (realSpace H).smul_mem t⁻¹ z

def degrees : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := H.degree
  map_add' x y := by funext v; simpa using H.degree_linear x y 1 1 v
  map_smul' a x := by
    funext v
    simp [degree,Finset.mul_sum,mul_ite]

theorem brick_rank [Nonempty E] (even : Even (Fintype.card V)) (covered : Covered H)
    (no : ∀ S, ¬ InternalTight H S) :
    Fintype.card E + 1 ≤ Module.finrank ℝ (realSpace H) + Fintype.card V := by
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨A,_⟩ := covered e
  have lt : LinearMap.ker (degrees H) < realSpace H := by
    refine lt_of_le_of_ne (fun u h => brick_direction H even covered no u
      (fun v => congrFun (LinearMap.mem_ker.mp h) v)) ?_
    intro eq
    have mem : H.indicator A ∈ realSpace H := Submodule.subset_span ⟨A,rfl⟩
    rw [← eq,LinearMap.mem_ker] at mem
    have h : H.degree (H.indicator A) (H.left e) = 0 := congrFun mem _
    rw [degree_indicator] at h
    norm_num at h
  have strict := Submodule.finrank_lt_finrank_of_lt lt
  have upper := (LinearMap.range (degrees H)).finrank_le
  have identity := LinearMap.finrank_range_add_finrank_ker (degrees H)
  rw [Module.finrank_pi] at upper identity
  omega

end HomologicalSnark.ActiveEdmonds
end
