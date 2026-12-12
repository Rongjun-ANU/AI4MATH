import HomologicalSnark.PetersenModel
import HomologicalSnark.BagMatching

/-! Puncturing one Petersen site. A matching meeting the expanded site
three times leaves the same six vertices free on each side of an alternating
exchange. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph PortPairs

variable {V E : Type}

theorem Matches.at_vertex {H : LooplessGraph V E} {A : Finset V} {M : Finset E}
    (m : Matches H A M) {e v} (hit : e ∈ M) (inc : H.Incident v e) : v ∈ A := by
  rcases inc with i|i
  · exact i ▸ (m.1 _ hit).1
  · exact i ▸ (m.1 _ hit).2

theorem Matches.union [DecidableEq V] [DecidableEq E]
    {H : LooplessGraph V E} {A B : Finset V} {M N : Finset E}
    (m : Matches H A M) (n : Matches H B N) (disj : Disjoint A B) :
    Matches H (A ∪ B) (M ∪ N) := by
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact ⟨Finset.mem_union_left _ (m.1 _ h).1,Finset.mem_union_left _ (m.1 _ h).2⟩
    · exact ⟨Finset.mem_union_right _ (n.1 _ h).1,Finset.mem_union_right _ (n.1 _ h).2⟩
  intro v hv
  rcases Finset.mem_union.mp hv with h|h
  · obtain ⟨e,⟨he,inc⟩,u⟩ := m.2 _ h
    refine ⟨e,⟨Finset.mem_union_left _ he,inc⟩,?_⟩
    rintro d ⟨hd,i⟩
    rcases Finset.mem_union.mp hd with hm|hn
    · exact u d ⟨hm,i⟩
    · exact (Finset.disjoint_left.mp disj h (n.at_vertex hn i)).elim
  · obtain ⟨e,⟨he,inc⟩,u⟩ := n.2 _ h
    refine ⟨e,⟨Finset.mem_union_right _ he,inc⟩,?_⟩
    rintro d ⟨hd,i⟩
    rcases Finset.mem_union.mp hd with hm|hn
    · exact (Finset.disjoint_left.mp disj (m.at_vertex hm i) h).elim
    · exact u d ⟨hn,i⟩

namespace Puncture

private def free (a x : Site) := x ≠ a ∧ ¬ fiveAdj a x
private instance (a x : Site) : Decidable (free a x) := by unfold free; infer_instance

private def weight (p q : Site) : ℤ :=
  if p.1 = false ∧ q.1 = false ∧ p ≠ q then 1 else 0

/-- The two alternating pairings of the six-cycle left after deleting a
site and its three neighbours. -/
private def pair (a : Site) (b : Bool) : Fin 3 → Site × Site :=
  let l (j) : Site := (false,a.2 + j)
  let r (j) : Site := (true,a.2 + j)
  if a.1 then
    if b then ![(r 4,r 1),(l 1,l 2),(l 3,l 4)]
    else ![(l 1,r 1),(l 4,r 4),(l 2,l 3)]
  else
    if b then ![(l 2,l 3),(r 2,r 4),(r 1,r 3)]
    else ![(l 2,r 2),(l 3,r 3),(r 4,r 1)]

private def hit (a : Site) (b : Bool) (x : Site) (i : Fin 3) :=
  (pair a b i).1 = x ∨ (pair a b i).2 = x
private instance (a b x i) : Decidable (hit a b x i) := by unfold hit; infer_instance

private def value (a : Site) (b : Bool) :=
  ∑ i, weight (pair a b i).1 (pair a b i).2

set_option maxHeartbeats 800000 in
private theorem table (a : Site) :
    (Finset.univ.filter (fiveAdj a)).card = 3 ∧
    (∀ b i, fiveAdj (pair a b i).1 (pair a b i).2) ∧
    (∀ b i, free a (pair a b i).1 ∧ free a (pair a b i).2) ∧
    (∀ b x, free a x → ∃ i, hit a b x i ∧ ∀ j, hit a b x j → j = i) ∧
    value a true - value a false = 1 := by
  revert a
  decide +kernel

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)
variable (π : V → Site) (a : Site)

private def region := Finset.univ.filter (fun v => free a (π v))

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
private theorem in_region (v) : v ∈ region π a ↔ free a (π v) := by simp [region]

/-- All three neighbours must be used when a matching fails to be tight
on the nine singleton sites. -/
private theorem three_exits (large : 12 ≤ Fintype.card V) (no : ∀ S, ¬ InternalTight H S)
    (onto : Function.Surjective π) (single : ∀ v w, π v ≠ a → π v = π w → v = w)
    (adj : ∀ e, π (H.left e) ≠ π (H.right e) → fiveAdj (π (H.left e)) (π (H.right e))) :
    ∃ M : H.Matching, ∀ v, fiveAdj a (π v) →
      ∃ e ∈ M.val, (π (H.left e) = a ∨ π (H.right e) = a) ∧ H.Incident v e := by
  let Y := (bag π a)ᶜ
  have inY (v) : v ∈ Y ↔ π v ≠ a := by simp [Y]
  have size : Y.card = 9 := by
    have image : Y.image π = Finset.univ.erase a := by
      ext q
      obtain ⟨v,rfl⟩ := onto q
      rw [Finset.mem_image,Finset.mem_erase]
      exact ⟨fun ⟨u,hu,h⟩ => ⟨h ▸ (inY u).mp hu,Finset.mem_univ _⟩,fun h =>
        ⟨v,(inY _).mpr h.1,rfl⟩⟩
    have inj : Set.InjOn π ↑Y := fun v hv w _ eq => single v w ((inY v).mp hv) eq
    rw [← Finset.card_image_iff.mpr inj,image,Finset.card_erase_of_mem (Finset.mem_univ a)]
    decide
  have existsOut : ∃ M, M ∉ onCut H Y := by
    by_contra! all
    exact no Y ⟨by rw [size]; decide,by omega,by rw [Finset.card_compl]; omega,all⟩
  obtain ⟨M,out⟩ := existsOut
  let C := M.val ∩ H.cut Y
  have lower : 3 ≤ C.card := by
    obtain ⟨k,hk⟩ := matching_cut_size H M Y
    rw [onCut_iff,cut_number,Nat.cast_eq_one] at out
    unfold C
    omega
  have sides (e : ↥C) : (π (H.left e.val) = a ∨ π (H.right e.val) = a) ∧
      ∃ v, H.Incident v e.val ∧ fiveAdj a (π v) := by
    have cross := (H.mem_cut Y e.val).mp (Finset.mem_inter.mp e.property).2
    simp only [Crosses,inY,not_not] at cross
    rcases cross with ⟨l,r⟩|⟨l,r⟩
    · have link := adj e.val (fun eq => l (eq.trans r))
      rw [r] at link
      exact ⟨.inr r,H.left e.val,.inl rfl,five_rev _ _ link⟩
    · have link := adj e.val (fun eq => r (eq.symm.trans l))
      rw [l] at link
      exact ⟨.inl l,H.right e.val,.inr rfl,link⟩
  choose f inc near using fun e => (sides e).2
  have mem (e : ↥C) : e.val ∈ M.val := (Finset.mem_inter.mp e.property).1
  have inj : Function.Injective (fun e => π (f e)) := by
    intro e d eq
    have same := single _ _ (five_ne _ _ (near e)).symm eq
    exact Subtype.ext ((M.property (f d)).unique ⟨mem e,same ▸ inc e⟩ ⟨mem d,inc d⟩)
  have cover : Finset.univ.image (fun e => π (f e)) = Finset.univ.filter (fiveAdj a) := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,near e⟩
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,(table a).1]
    exact lower
  refine ⟨M,fun v hv => ?_⟩
  have h : π v ∈ Finset.univ.filter (fiveAdj a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
  rw [← cover] at h
  obtain ⟨e,_,eq⟩ := Finset.mem_image.mp h
  have same := single _ _ (five_ne _ _ (near e)).symm eq
  exact ⟨e.val,mem e,(sides e).1,same ▸ inc e⟩

private theorem fixed_part (large : 12 ≤ Fintype.card V) (no : ∀ S, ¬ InternalTight H S)
    (onto : Function.Surjective π) (single : ∀ v w, π v ≠ a → π v = π w → v = w)
    (adj : ∀ e, π (H.left e) ≠ π (H.right e) → fiveAdj (π (H.left e)) (π (H.right e))) :
    ∃ F, Matches H (region π a)ᶜ F := by
  obtain ⟨M,all⟩ := three_exits H π a large no onto single adj
  let F := M.val.filter fun e => π (H.left e) = a ∨ π (H.right e) = a
  refine ⟨F,?_,?_⟩
  · intro e he
    have h := (Finset.mem_filter.mp he).2
    simp only [Finset.mem_compl,in_region,free]
    by_cases eq : π (H.left e) = π (H.right e)
    · grind
    have ab := adj e eq
    have ba := five_rev _ _ ab
    grind
  intro v hv
  have existsEdge : ∃ e ∈ F, H.Incident v e := by
    by_cases eq : π v = a
    · obtain ⟨e,⟨he,h⟩,_⟩ := M.property v
      refine ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩,h⟩
      rcases h with i|i
      · exact .inl ((congrArg π i).trans eq)
      · exact .inr ((congrArg π i).trans eq)
    have near : fiveAdj a (π v) := by
      by_contra out
      exact Finset.mem_compl.mp hv ((in_region π a _).mpr ⟨eq,out⟩)
    obtain ⟨e,he,side,h⟩ := all v near
    exact ⟨e,Finset.mem_filter.mpr ⟨he,side⟩,h⟩
  obtain ⟨e,he,h⟩ := existsEdge
  exact ⟨e,⟨he,h⟩,fun d k => (M.property v).unique
    ⟨(Finset.mem_filter.mp k.1).1,k.2⟩ ⟨(Finset.mem_filter.mp he).1,h⟩⟩

private def score (e : E) := weight (π (H.left e)) (π (H.right e))

omit [Fintype E] [DecidableEq V] in
private theorem alternate (single : ∀ v w, π v ≠ a → π v = π w → v = w)
    (link : ∀ p q, fiveAdj p q → ∃ e, AtSites H π e p q) (b : Bool) :
    ∃ T, Matches H (region π a) T ∧ (∑ e ∈ T, score H π e) = value a b := by
  obtain ⟨_,neigh,inside,cover,_⟩ := table a
  choose e he using fun i => link _ _ (neigh b i)
  have side (i) : free a (π (H.left (e i))) ∧ free a (π (H.right (e i))) := by
    rcases he i with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    · exact inside b i
    · exact (inside b i).symm
  have iff (i v) : H.Incident v (e i) ↔ hit a b (π v) i := by
    have left : π (H.left (e i)) = π v ↔ H.left (e i) = v :=
      ⟨single _ _ (side i).1.1,congrArg π⟩
    have right : π (H.right (e i)) = π v ↔ H.right (e i) = v :=
      ⟨single _ _ (side i).2.1,congrArg π⟩
    rw [Incident,← left,← right,hit]
    rcases he i with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    exact or_comm
  have inj : Function.Injective e := by
    intro i j eq
    let v := H.left (e i)
    obtain ⟨k,_,uniq⟩ := cover b (π v) (side i).1
    have m := uniq i ((iff i v).mp (.inl rfl))
    have n := uniq j ((iff j v).mp (.inl (congrArg H.left eq.symm)))
    exact m.trans n.symm
  refine ⟨Finset.univ.image e,⟨?_,?_⟩,?_⟩
  · intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨(in_region _ _ _).mpr (side i).1,(in_region _ _ _).mpr (side i).2⟩
  · intro v hv
    obtain ⟨i,hi,u⟩ := cover b (π v) ((in_region _ _ _).mp hv)
    refine ⟨e i,⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),(iff i v).mpr hi⟩,?_⟩
    rintro d ⟨hd,inc⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
    exact congrArg e (u j ((iff j v).mp inc))
  rw [Finset.sum_image (fun _ _ _ _ eq => inj eq)]
  apply Finset.sum_congr rfl
  intro i _
  rcases he i with ⟨l,r⟩|⟨l,r⟩ <;> simp [score,l,r,weight,and_left_comm,ne_comm]

omit [Fintype V] [DecidableEq V] in
private theorem matching_value (M : H.Matching) :
    fiveSum H π (imatch H M) = ∑ e ∈ M.val, score H π e := by
  rw [fiveSum_apply]
  conv_rhs => rw [← Finset.univ_inter M.val,← Finset.sum_ite_mem]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ M.val <;> simp [score,weight,imatch,he]

private theorem matching (single : ∀ v w, π v ≠ a → π v = π w → v = w)
    (link : ∀ p q, fiveAdj p q → ∃ e, AtSites H π e p q) {F} (fix : Matches H (region π a)ᶜ F)
    (b : Bool) :
    ∃ M : H.Matching, fiveSum H π (imatch H M) = (∑ e ∈ F, score H π e) + value a b ∧
      ∀ e, π (H.left e) = a ∨ π (H.right e) = a →
        (e ∈ M.val ↔ e ∈ F) := by
  obtain ⟨T,mt,val⟩ := alternate H π a single link b
  have disj : Disjoint (region π a)ᶜ (region π a) :=
    Finset.disjoint_left.mpr fun _ h => Finset.mem_compl.mp h
  have sep : Disjoint F T := Finset.disjoint_left.mpr fun e hf ht =>
    Finset.disjoint_left.mp disj (fix.1 e hf).1 (mt.1 e ht).1
  have combined := fix.union mt disj
  have perfect : H.IsPerfectMatching (F ∪ T) := fun v => combined.2 v (by simp)
  refine ⟨⟨_,perfect⟩,?_,fun e h => ?_⟩
  · rw [matching_value]
    change ∑ e ∈ F ∪ T, score H π e = _
    rw [Finset.sum_union sep,val]
  have off : e ∉ T := by
    intro he
    rcases h with l|r
    · exact ((in_region _ _ _).mp (mt.1 e he).1).1 l
    · exact ((in_region _ _ _).mp (mt.1 e he).2).1 r
  simp [off]

end Puncture

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

/-- Puncturing the only possibly expanded site gives a degree-zero integral
matching combination, supported off that site, of odd outer sum. -/
theorem puncture (large : 12 ≤ Fintype.card V) (no : ∀ S, ¬ InternalTight H S)
    (π : V → Site) (a : Site) (onto : Function.Surjective π)
    (single : ∀ v w, π v ≠ a → π v = π w → v = w)
    (adj : ∀ e, π (H.left e) ≠ π (H.right e) → fiveAdj (π (H.left e)) (π (H.right e)))
    (link : ∀ p q, fiveAdj p q → ∃ e, AtSites H π e p q) :
    ∃ z ∈ integralSpace H, Odd (fiveSum H π z) ∧
      (∀ e, π (H.left e) = a ∨ π (H.right e) = a → z e = 0) ∧
      degrees H (castZ z) = 0 := by
  obtain ⟨F,fix⟩ := Puncture.fixed_part H π a large no onto single adj
  obtain ⟨M,hM,offM⟩ := Puncture.matching H π a single link fix true
  obtain ⟨N,hN,offN⟩ := Puncture.matching H π a single link fix false
  refine ⟨imatch H M - imatch H N,(integralSpace H).sub_mem
    (Submodule.subset_span ⟨M,rfl⟩) (Submodule.subset_span ⟨N,rfl⟩),?_,?_,?_⟩
  · rw [map_sub,hM,hN,add_sub_add_left_eq_sub,(Puncture.table a).2.2.2.2]
    exact ⟨0,by norm_num⟩
  · intro e hit
    simp [imatch,offM e hit,offN e hit]
  have eq (A : H.Matching) : castZ (imatch H A) = H.indicator A := by
    funext e
    simp [castZ,imatch,indicator]
  rw [castZ_sub,map_sub,eq,eq]
  funext v
  change H.degree (H.indicator M) v - H.degree (H.indicator N) v = 0
  rw [degree_indicator,degree_indicator,sub_self]

end HomologicalSnark.ActiveEdmonds
end
