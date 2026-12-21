import HomologicalSnark.SmallBricks
import HomologicalSnark.RidgeLift

/-! An integral decomposition on the Petersen graph with arbitrary parallel
edge multiplicities. The only division needed is halving the sum on one
pentagon. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph PortPairs

variable {V E : Type} [Fintype E] (H : LooplessGraph V E)

/-- Sum on the outer pentagon. The labels may identify vertices in an
expanded graph, in which case edges within one label do not contribute. -/
def fiveSum (π : V → Bool × Fin 5) : (E → ℤ) →ₗ[ℤ] ℤ where
  toFun z := ∑ e, if (π (H.left e)).1 = false ∧ (π (H.right e)).1 = false ∧
    π (H.left e) ≠ π (H.right e) then z e else 0
  map_add' _ _ := by simp only [Pi.add_apply,ite_add_ite,← Finset.sum_add_distrib]; simp
  map_smul' _ _ := by simp [Finset.mul_sum,mul_ite]

theorem fiveSum_apply (π : V → Bool × Fin 5) (z : E → ℤ) :
    fiveSum H π z = ∑ e, if (π (H.left e)).1 = false ∧ (π (H.right e)).1 = false ∧
      π (H.left e) ≠ π (H.right e) then z e else 0 := rfl

namespace PetersenParity
private abbrev P := Bool × Fin 5
private abbrev Q := Fin 15

/- Outer edges start at 0 through 4, inner edges increment by two and
are indexed by their starting vertex plus 5. The last five are spokes. -/
private def src : Q → P :=
  ![(false,0),(false,1),(false,2),(false,3),(false,4),
    (true,0),(true,1),(true,2),(true,3),(true,4),
    (false,0),(false,1),(false,2),(false,3),(false,4)]
private def dst : Q → P :=
  ![(false,1),(false,2),(false,3),(false,4),(false,0),
    (true,2),(true,3),(true,4),(true,0),(true,1),
    (true,0),(true,1),(true,2),(true,3),(true,4)]

private def ends (a b : P) (d : Q) : Prop :=
  (a = src d ∧ b = dst d) ∨ (a = dst d ∧ b = src d)

private def atV (v : P) (d : Q) : Prop := src d = v ∨ dst d = v
private instance (v : P) (d : Q) : Decidable (atV v d) := by unfold atV; infer_instance

private def outer (d : Q) : Prop :=
  (src d).1 = false ∧ (dst d).1 = false ∧ src d ≠ dst d
private instance (d : Q) : Decidable (outer d) := by unfold outer; infer_instance

private def rows : Fin 6 → Finset Q :=
  ![{1,3,6,7,10},{2,4,7,8,11},{3,0,8,9,12},
    {4,1,9,5,13},{0,2,5,6,14},{10,11,12,13,14}]

private def vec (i : Fin 6) (d : Q) : ℤ := if d ∈ rows i then 1 else 0

set_option maxHeartbeats 1600000 in
private theorem table :
    (∀ a b, fiveAdj a b → ∃ d, ends a b d) ∧
    (∀ d, fiveAdj (src d) (dst d)) ∧
    (∀ d e, ends (src d) (dst d) e → d = e) ∧
    (∀ i v, ∃ d ∈ rows i, atV v d ∧ ∀ e ∈ rows i, atV v e → e = d) ∧
    (Finset.univ.filter outer = {0,1,2,3,4}) := by
  unfold fiveAdj ends
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

private def star (x : P) : Q × Q × Q :=
  if x.1 then ![(5,8,10),(6,9,11),(7,5,12),(8,6,13),(9,7,14)] x.2
  else ![(0,4,10),(1,0,11),(2,1,12),(3,2,13),(4,3,14)] x.2

private theorem stars :
    ∀ x : P, Finset.univ.filter (atV x) = {(star x).1,(star x).2.1,(star x).2.2} ∧
    (star x).1 ≠ (star x).2.1 ∧ (star x).1 ≠ (star x).2.2 ∧ (star x).2.1 ≠ (star x).2.2 := by
  decide +kernel

set_option maxHeartbeats 1800000 in
private theorem decompose (z : Q → ℤ) (D : ℤ)
    (reg : ∀ x : P, (∑ d, if atV x d then z d else 0) = D)
    (even : Even (∑ d, if outer d then z d else 0)) :
    z ∈ Submodule.span ℤ (Set.range vec) := by
  have row (x) : z (star x).1 + (z (star x).2.1 + z (star x).2.2) = D := by
    obtain ⟨eq,ab,ac,bc⟩ := stars x
    have h := reg x
    rw [← Finset.sum_filter,eq,Finset.sum_insert (by simp [ab,ac]),
      Finset.sum_insert (by simp [bc]),Finset.sum_singleton] at h
    exact h
  have a0 : z 0 + (z 4 + z 10) = D := row (false,0)
  have a1 : z 1 + (z 0 + z 11) = D := row (false,1)
  have a2 : z 2 + (z 1 + z 12) = D := row (false,2)
  have a3 : z 3 + (z 2 + z 13) = D := row (false,3)
  have a4 : z 4 + (z 3 + z 14) = D := row (false,4)
  have b0 : z 5 + (z 8 + z 10) = D := row (true,0)
  have b1 : z 6 + (z 9 + z 11) = D := row (true,1)
  have b2 : z 7 + (z 5 + z 12) = D := row (true,2)
  have b3 : z 8 + (z 6 + z 13) = D := row (true,3)
  have b4 : z 9 + (z 7 + z 14) = D := row (true,4)
  rw [← Finset.sum_filter,table.2.2.2.2] at even
  obtain ⟨t,ht⟩ := even
  norm_num at ht
  let c := D - t
  have expand : z = (z 10 - c) • vec 0 + (z 11 - c) • vec 1 + (z 12 - c) • vec 2 +
      (z 13 - c) • vec 3 + (z 14 - c) • vec 4 + c • vec 5 := by
    funext d
    fin_cases d <;> norm_num [vec,rows,c] <;> omega
  let L := Submodule.span ℤ (Set.range vec)
  have m (k i) : (k : ℤ) • vec i ∈ L := L.smul_mem k (Submodule.subset_span ⟨i,rfl⟩)
  rw [expand]
  exact L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.add_mem (m _ _) (m _ _))
    (m _ _)) (m _ _)) (m _ _)) (m _ _)

private structure Labels (H : LooplessGraph V E) (p : V ≃ P) where
  slot : E → Q
  pick : Q → E
  right : ∀ d, slot (pick d) = d
  pair : ∀ e, ends (p (H.left e)) (p (H.right e)) (slot e)

omit [Fintype E] in
private theorem labels (p : V ≃ P) (shape : ∀ v w, linked H v w ↔ fiveAdj (p v) (p w)) :
    Nonempty (Labels H p) := by
  choose a ha using fun e => table.1 _ _ ((shape (H.left e) (H.right e)).mp
    ⟨H.loopless e,e,.inl rfl,.inr rfl⟩)
  have surj : Function.Surjective a := by
    intro d
    have link : linked H (p.symm (src d)) (p.symm (dst d)) := by
      rw [shape,p.apply_symm_apply,p.apply_symm_apply]
      exact table.2.1 d
    obtain ⟨ne,e,h₁,h₂⟩ := link
    have edge : (H.left e = p.symm (src d) ∧ H.right e = p.symm (dst d)) ∨
        (H.left e = p.symm (dst d) ∧ H.right e = p.symm (src d)) := by
      unfold Incident at *
      grind
    refine ⟨e,(table.2.2.1 d (a e) ?_).symm⟩
    have h := ha e
    rcases edge with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r,p.apply_symm_apply,p.apply_symm_apply] at h
    · exact h
    · unfold ends at *
      tauto
  choose f hf using surj
  exact ⟨a,f,hf,ha⟩

variable {H} {p : V ≃ P}

omit [Fintype E] in
private theorem Labels.inc (b : Labels H p) (v : V) (e : E) :
    H.Incident v e ↔ atV (p v) (b.slot e) := by
  unfold Incident atV
  rw [← p.injective.eq_iff (a:=H.left e),← p.injective.eq_iff (a:=H.right e)]
  rcases b.pair e with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  tauto

private def collect (b : Labels H p) (z : E → ℤ) (d : Q) :=
  ∑ e, if b.slot e = d then z e else 0

variable [DecidableEq E]

private def lift (b : Labels H p) : (Q → ℤ) →ₗ[ℤ] (E → ℤ) where
  toFun x e := if b.pick (b.slot e) = e then x (b.slot e) else 0
  map_add' _ _ := by ext e; simp [ite_add_ite]
  map_smul' _ _ := by ext e; simp [mul_ite]

omit [DecidableEq E] in
private theorem collect_sum (b : Labels H p) (z : E → ℤ) (L : Q → Prop) [DecidablePred L] :
    (∑ d, if L d then collect b z d else 0) =
      ∑ e, if L (b.slot e) then z e else 0 := by
  rw [← Finset.sum_filter]
  unfold collect
  rw [Finset.sum_comm]
  simp

omit [Fintype E] in
private theorem lift_vec (b : Labels H p) (i : Fin 6) :
    lift b (vec i) ∈ integralSpace H := by
  let T := (rows i).image b.pick
  have perfect : H.IsPerfectMatching T := by
    intro v
    obtain ⟨d,hd,hit,u⟩ := table.2.2.2.1 i (p v)
    refine ⟨b.pick d,⟨Finset.mem_image_of_mem _ hd,?_⟩,?_⟩
    · rw [b.inc,b.right]; exact hit
    rintro e ⟨he,inc⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    rw [b.inc,b.right] at inc
    exact congrArg b.pick (u _ hj inc)
  refine Submodule.subset_span ⟨⟨T,perfect⟩,?_⟩
  funext e
  have iff : e ∈ T ↔ b.pick (b.slot e) = e ∧ b.slot e ∈ rows i := by
    constructor
    · intro he
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he
      rw [b.right]
      exact ⟨rfl,hd⟩
    · exact fun h => Finset.mem_image.mpr ⟨_,h.2,h.1⟩
  simp [imatch,iff,lift,vec,ite_and]

omit [Fintype E] in
/-- Two parallel labels can be exchanged within an integral matching
combination. -/
private theorem shift (covered : Covered H) (e d : E)
    (parallel : ∀ v, H.Incident v e ↔ H.Incident v d) :
    edgeUnit e - edgeUnit d ∈ integralSpace H := by
  by_cases eq : e = d
  · simp [eq]
  obtain ⟨M,hd⟩ := covered d
  have out : e ∉ M.val := fun h => eq ((M.property (H.left e)).unique
    ⟨h,.inl rfl⟩ ⟨hd,(parallel _).mp (.inl rfl)⟩)
  let T := insert e (M.val.erase d)
  have perfect : H.IsPerfectMatching T := by
    intro v
    obtain ⟨a,⟨ha,inc⟩,u⟩ := M.property v
    by_cases hit : a = d
    · subst a
      refine ⟨e,⟨Finset.mem_insert_self ..,(parallel _).mpr inc⟩,?_⟩
      rintro y ⟨hy,iy⟩
      rcases Finset.mem_insert.mp hy with h|h
      · exact h
      obtain ⟨ne,on⟩ := Finset.mem_erase.mp h
      exact (ne (u y ⟨on,iy⟩)).elim
    refine ⟨a,⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hit,ha⟩),inc⟩,?_⟩
    rintro y ⟨hy,iy⟩
    rcases Finset.mem_insert.mp hy with h|h
    · subst y
      exact (hit (u d ⟨hd,(parallel _).mp iy⟩).symm).elim
    exact u _ ⟨(Finset.mem_erase.mp h).2,iy⟩
  let N : H.Matching := ⟨T,perfect⟩
  have diff : edgeUnit e - edgeUnit d = imatch H N - imatch H M := by
    funext x
    by_cases xe : x = e
    · simp [xe,eq,edgeUnit,imatch,N,T,out]
    by_cases xd : x = d
    · simp [xd,Ne.symm eq,edgeUnit,imatch,N,T,hd]
    simp [xe,xd,edgeUnit,imatch,N,T]
  rw [diff]
  exact (integralSpace H).sub_mem (Submodule.subset_span ⟨N,rfl⟩) (Submodule.subset_span ⟨M,rfl⟩)

private theorem parallel_terms (b : Labels H p) (covered : Covered H) (z : E → ℤ) :
    z - lift b (collect b z) ∈ integralSpace H := by
  have eq : z - lift b (collect b z) =
      ∑ e, z e • (edgeUnit e - edgeUnit (b.pick (b.slot e))) := by
    funext x
    simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,edgeUnit,Pi.single_apply,
      mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true]
    congr 1
    change (if b.pick (b.slot x) = x then collect b z (b.slot x) else 0) = _
    by_cases hx : b.pick (b.slot x) = x
    · simp only [hx,ite_true]
      apply Finset.sum_congr rfl
      intro e _
      have iff : b.slot e = b.slot x ↔ x = b.pick (b.slot e) := by
        refine ⟨fun h => by rw [h,hx],?_⟩
        intro h
        rw [h,b.right]
      simp [iff]
    simp only [hx,ite_false]
    symm
    apply Finset.sum_eq_zero
    intro e _
    have ne : x ≠ b.pick (b.slot e) := fun eq => hx (by rw [eq,b.right])
    simp [ne]
  rw [eq]
  apply (integralSpace H).sum_mem
  intro e _
  exact (integralSpace H).smul_mem _
    (shift covered _ _ (fun v => by rw [b.inc,b.inc,b.right]))

variable [DecidableEq V]

private theorem constant_degree (z : E → ℤ) (hz : castZ z ∈ realSpace H) (v w : V) :
    (∑ e, if H.Incident v e then z e else 0) =
      ∑ e, if H.Incident w e then z e else 0 := by
  have eq : H.degree (castZ z) v = H.degree (castZ z) w := by
    unfold realSpace at hz
    generalize castZ z = x at hz ⊢
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨M,rfl⟩ := h
      rw [degree_indicator,degree_indicator]
    | zero => simp [degree]
    | add a b _ _ i j =>
      have l := H.degree_linear a b 1 1 v
      have r := H.degree_linear a b 1 1 w
      simp only [one_smul] at l r
      rw [l,r,i,j]
    | smul t x _ i =>
      have l := H.degree_linear x x t 0 v
      have r := H.degree_linear x x t 0 w
      simp only [zero_smul,add_zero] at l r
      rw [l,r,i]
  apply Int.cast_injective (α:=ℝ)
  simpa [castZ,degree] using eq

private theorem projected (b : Labels H p) (z : E → ℤ) (hz : castZ z ∈ realSpace H)
    (even : Even (fiveSum H p z)) : collect b z ∈ Submodule.span ℤ (Set.range vec) := by
  let D := ∑ e, if H.Incident (p.symm (false,0)) e then z e else 0
  refine decompose _ D (fun x => ?_) ?_
  · rw [collect_sum]
    refine Eq.trans ?_ (constant_degree z hz (p.symm x) (p.symm (false,0)))
    apply Finset.sum_congr rfl
    intro e _
    simp [b.inc]
  rw [collect_sum]
  have eq : (∑ e, if outer (b.slot e) then z e else 0) = fiveSum H p z := by
    rw [fiveSum_apply]
    apply Finset.sum_congr rfl
    intro e _
    rcases b.pair e with ⟨l,r⟩|⟨l,r⟩ <;> simp [outer,l,r,and_left_comm,ne_comm]
  exact eq.symm ▸ even

end PetersenParity
open PetersenParity

/-- The even pentagon sum removes the sole denominator in the six-matching
decomposition, also when each of the fifteen edge classes has arbitrary
positive multiplicity. -/
theorem petersen_parity [DecidableEq V] [DecidableEq E]
    (covered : Covered H) (p : V ≃ Bool × Fin 5)
    (shape : ∀ v w, linked H v w ↔ fiveAdj (p v) (p w))
    (z : E → ℤ) (hz : castZ z ∈ realSpace H) (even : Even (fiveSum H p z)) :
    z ∈ integralSpace H := by
  obtain ⟨b⟩ := labels H p shape
  have sub : Submodule.span ℤ (Set.range vec) ≤ (integralSpace H).comap (lift b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact lift_vec b i
  have lifted : lift b (collect b z) ∈ integralSpace H := sub (projected b z hz even)
  simpa using (integralSpace H).add_mem (parallel_terms b covered z) lifted

end HomologicalSnark.ActiveEdmonds
end
