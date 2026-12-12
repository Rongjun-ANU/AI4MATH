import HomologicalSnark.RidgeLift

/-! Integral saturation from the two cut faces. The primitive direction
is a signed sum on the first face and can therefore be used to reduce
every integral target to the second face.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

def FaceSaturated (A : Finset V) : Prop :=
  ∀ z : E → ℤ, castZ z ∈ faceSpace H A → z ∈ integralSpace H

theorem cut_lattice_le (A : Finset V) : faceLattice H A ≤ integralSpace H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨M,_,rfl⟩
  exact Submodule.subset_span ⟨M,rfl⟩

theorem face_of_shores {A} (a : MaximalCut H A)
    (left : Saturated (H.onSide A)) (right : Saturated (H.onSide Aᶜ)) : FaceSaturated H A :=
  fun z hz => cut_lattice_le H A (face_saturated H a.covers left right z hz)

theorem cutLevel_on_span {A} {k : ℕ} (odd : A.card = 2*k+1) (v : V) {x : E → ℝ}
    (mem : x ∈ realSpace H) :
    2 * cutLevel H A k v x = mass H A x - degrees H x v := by
  change x ∈ Submodule.span ℝ (Set.range H.indicator) at mem
  induction mem using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨M,rfl⟩ := h
    rw [cutLevel_indicator H A k odd]
    change _ = H.cutMass _ A - H.degree _ v
    rw [degree_indicator]
  | zero => simp
  | add _ _ _ _ u w => simp only [map_add,Pi.add_apply]; linarith
  | smul c _ _ h =>
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    linear_combination c * h

/-- Exact real face equation. -/
theorem in_face [Nonempty E] (even : Even (Fintype.card V))
    {A} (a : MaximalCut H A) {k} (odd : A.card = 2*k+1) (v : V)
    {x} (mem : x ∈ realSpace H) (zero : cutLevel H A k v x = 0) : x ∈ faceSpace H A := by
  obtain ⟨M,hm⟩ := a.proper
  let F := {y | ∃ N ∈ onCut H A, H.indicator N = y}
  let W := Submodule.span ℝ (insert (H.indicator M) F)
  have incl : realSpace H ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨B,rfl⟩
    exact maximal_cut_spans H even a M hm W (Submodule.subset_span (.inl rfl))
      (fun N hn => Submodule.subset_span (.inr ⟨N,hn,rfl⟩)) B
  have ker : faceSpace H A ≤ LinearMap.ker (cutLevel H A k v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨N,hn,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    have t := cutLevel_indicator H A k odd v N
    rw [(onCut_iff _ _ _).mp hn] at t
    linarith
  obtain ⟨c,y,hy,eq⟩ := Submodule.mem_span_insert.mp (incl mem)
  have z : cutLevel H A k v y = 0 := ker hy
  have pos : cutLevel H A k v (H.indicator M) ≠ 0 := by
    intro h; apply hm; rw [onCut_iff]
    linarith [cutLevel_indicator H A k odd v M]
  have val := congrArg (cutLevel H A k v) eq
  rw [map_add,map_smul,z,zero,smul_eq_mul,add_zero] at val
  have e := (mul_eq_zero.mp val.symm).resolve_right pos
  rw [eq,e,zero_smul,zero_add]
  exact hy

theorem saturated_of_unit [Nonempty E] (even : Even (Fintype.card V))
    {B} (b : MaximalCut H B) (sb : FaceSaturated H B) {w : E → ℤ}
    (iw : w ∈ integralSpace H) (rw' : castZ w ∈ realSpace H)
    (deg : degrees H (castZ w) = 0) (cross : mass H B (castZ w) = 2) : Saturated H := by
  obtain ⟨k,hk⟩ := b.odd
  obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  have one : cutLevel H B k v (castZ w) = 1 := by
    have eq := cutLevel_on_span H hk v rw'
    rw [deg,Pi.zero_apply,cross] at eq
    linarith
  intro z mem
  let r : ℤ := k * (∑ e, if H.Incident v e then z e else 0) - ∑ e ∈ cutInterior H B, z e
  have rcast : (r : ℝ) = cutLevel H B k v (castZ z) := by simp [cutLevel,r,degree,castZ]
  have inside : z - r • w ∈ integralSpace H := by
    apply sb
    rw [castZ_sub,castZ_smul]
    apply in_face H even b hk v ((realSpace H).sub_mem mem ((realSpace H).smul_mem _ rw'))
    rw [map_sub,map_smul,one,smul_eq_mul,mul_one,rcast]
    exact sub_self _
  simpa only [sub_add_cancel] using
    (integralSpace H).add_mem inside ((integralSpace H).smul_mem r iw)

/-- Full-support intersection replaces the triple-crossing requirement. -/
theorem saturated_of_pair [Nonempty E] (even : Even (Fintype.card V)) (covered : Covered H)
    (no : ∀ S, ¬ InternalTight H S) {A B} (a : MaximalCut H A) (b : MaximalCut H B)
    (ne : onCut H A ≠ onCut H B) (joint : Joint H A B)
    (sa : FaceSaturated H A) (sb : FaceSaturated H B) : Saturated H := by
  obtain ⟨w,deg,zero,cross⟩ := direction H even a b ne joint
  have rw' := brick_direction H even covered no (castZ w) (fun v => congrFun deg v)
  apply saturated_of_unit H even b sb (w:=w) _ rw' deg cross
  apply sa
  obtain ⟨k,hk⟩ := a.odd
  obtain ⟨v,_⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  apply in_face H even a hk v rw'
  have eq := cutLevel_on_span H hk v rw'
  rw [deg,Pi.zero_apply,zero] at eq
  linarith

/-- A failure with a full-support intersection must come from one of
the four strictly smaller cut-contractions. -/
theorem unsaturated_shore (fail : Failure H) (no : ∀ S, ¬ InternalTight H S)
    {A B} (a : MaximalCut H A) (b : MaximalCut H B)
    (ne : onCut H A ≠ onCut H B) (joint : Joint H A B) :
    ¬ Saturated (H.onSide A) ∨ ¬ Saturated (H.onSide Aᶜ) ∨
      ¬ Saturated (H.onSide B) ∨ ¬ Saturated (H.onSide Bᶜ) := by
  letI := fail.edges
  by_contra! all
  exact fail.fails (saturated_of_pair H fail.even fail.covered no a b ne joint
    (face_of_shores H a all.1 all.2.1) (face_of_shores H b all.2.2.1 all.2.2.2))

end HomologicalSnark.ActiveEdmonds
end
