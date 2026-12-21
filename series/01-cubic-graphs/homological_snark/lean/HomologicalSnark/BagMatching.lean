import HomologicalSnark.SingleDeletion
import HomologicalSnark.SmallBricks
import Mathlib.Combinatorics.Hall.Finite

/-! Matching one expanded Petersen vertex after exposing one negative and
two positive vertices. The Hall surplus follows from the absence of proper
tight cuts. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} (H : LooplessGraph V E)

/-- A matching covering precisely the vertices of A. -/
def Matches (A : Finset V) (M : Finset E) :=
  (∀ e ∈ M, H.left e ∈ A ∧ H.right e ∈ A) ∧
    ∀ v ∈ A, ∃! e, e ∈ M ∧ H.Incident v e

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- If an independent set had at most one extra neighbour, padding the
neighbourhood to size |J|+1 would give a tight shore of size 2|J|+1. -/
theorem surplus_two (no : ∀ S, ¬ InternalTight H S) {J B : Finset V} (nonempty : J.Nonempty)
    (small : 2 * J.card + 3 < Fintype.card V) (disj : Disjoint J B)
    (neigh : ∀ v ∈ J, ∀ w, linked H v w → w ∈ B) : J.card + 2 ≤ B.card := by
  by_contra! few
  have sub : B ⊆ Jᶜ := fun _ h => Finset.mem_compl.mpr (fun k => Finset.disjoint_left.mp disj k h)
  obtain ⟨U,bu,uj,eq⟩ := Finset.exists_subsuperset_card_eq (n:=J.card+1)
    sub (by omega) (by rw [Finset.card_compl]; omega)
  let A := J ∪ U
  have sep : Disjoint J U :=
    Finset.disjoint_left.mpr (fun _ j u => Finset.mem_compl.mp (uj u) j)
  have size : A.card = 2 * J.card + 1 := by
    unfold A
    rw [Finset.card_union_of_disjoint sep,eq]
    omega
  have big := Finset.card_pos.mpr nonempty
  apply no A
  refine ⟨⟨J.card,by omega⟩,by omega,by rw [Finset.card_compl]; omega,fun M => ?_⟩
  let flags (T : Finset V) (e : E) :=
    (if H.left e ∈ T then 1 else 0) + (if H.right e ∈ T then 1 else 0 : ℕ)
  have le (e) (_ : e ∈ M.val) :
      (if e ∈ H.cut A then 1 else 0) + 2 * flags J e ≤ flags A e := by
    by_cases l : H.left e ∈ J
    · have ru := bu (neigh _ l _ ⟨H.loopless e,e,.inl rfl,.inr rfl⟩)
      have nr := Finset.mem_compl.mp (uj ru)
      simp [flags,A,l,nr,ru,Crosses]
    by_cases r : H.right e ∈ J
    · have lu := bu (neigh _ r _ ⟨(H.loopless e).symm,e,.inr rfl,.inl rfl⟩)
      simp [flags,A,l,r,lu,Crosses]
    by_cases a : H.left e ∈ A <;> by_cases b : H.right e ∈ A <;>
      simp [flags,l,r,a,b,Crosses]
  have count (T : Finset V) : ∑ e ∈ M.val, flags T e = T.card :=
    H.matching_incidence_count M T
  have bound := Finset.sum_le_sum le
  have same : M.val.filter (· ∈ H.cut A) = M.val ∩ H.cut A := by ext; simp
  rw [Finset.sum_add_distrib,← Finset.mul_sum,count,count,Finset.sum_boole,same,Nat.cast_id] at bound
  obtain ⟨k,hk⟩ := matching_cut_size H M A
  rw [onCut_iff,cut_number,Nat.cast_eq_one]
  omega

omit [Fintype V] [Fintype E] in
/-- A bipartite matching on two specified subsets of the same graph.
Only Hall's inequalities on nonempty subsets of L are needed. -/
theorem matches_of_hall {L R : Finset V} (disj : Disjoint L R) (size : L.card = R.card)
    (hall : ∀ J ⊆ L, J.Nonempty → ∀ B ⊆ R,
      (∀ v ∈ J, ∀ w ∈ R, linked H v w → w ∈ B) → J.card ≤ B.card) :
    ∃ M, Matches H (L ∪ R) M := by
  let T (i : ↥L) := R.filter (linked H i.val)
  have bound (I : Finset ↥L) : I.card ≤ (I.biUnion T).card := by
    by_cases ne : I.Nonempty
    · let J := I.image Subtype.val
      have sub : J ⊆ L := by
        intro v hv
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact i.property
      have inside : I.biUnion T ⊆ R := by
        intro w hw
        obtain ⟨i,_,hit⟩ := Finset.mem_biUnion.mp hw
        exact (Finset.mem_filter.mp hit).1
      have eq : I.card = J.card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      rw [eq]
      apply hall J sub (ne.image _) _ inside
      intro v hv w hw link
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hw,link⟩⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp bound
  have rhs (i) : f i ∈ R := (Finset.mem_filter.mp (mem i)).1
  have adj (i) : linked H i.val (f i) := (Finset.mem_filter.mp (mem i)).2
  have onto : Finset.univ.image f = R := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr (fun i _ => rhs i)) ?_
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe,size]
  choose e l r using fun i => (adj i).2
  let M := Finset.univ.image e
  have pair (i : ↥L) : (H.left (e i) = i.val ∧ H.right (e i) = f i) ∨
      (H.left (e i) = f i ∧ H.right (e i) = i.val) := by
    have a := l i
    have b := r i
    have ne := (adj i).1
    unfold Incident at a b
    grind
  have incident (v : V) (i : ↥L) (hv : H.Incident v (e i)) : i.val = v ∨ f i = v := by
    have h := pair i
    unfold Incident at hv
    grind
  refine ⟨M,?_,?_⟩
  · intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    have a := Finset.mem_union_left R i.property
    have b := Finset.mem_union_right L (rhs i)
    rcases pair i with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> exact ⟨by assumption,by assumption⟩
  intro v hv
  rcases Finset.mem_union.mp hv with left|right
  · let i : ↥L := ⟨v,left⟩
    refine ⟨e i,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),l i⟩,?_⟩
    rintro d ⟨hd,hit⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
    rcases incident v _ hit with a|b
    · exact congrArg e (Subtype.ext a)
    · exact (Finset.disjoint_left.mp disj left (b ▸ rhs j)).elim
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (onto.symm ▸ right : v ∈ Finset.univ.image f)
    refine ⟨e i,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),r i⟩,?_⟩
    rintro d ⟨hd,hit⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
    rcases incident _ _ hit with a|b
    · exact (Finset.disjoint_left.mp disj (a ▸ j.property) right).elim
    · exact congrArg e (inj b)

/-- Remove the special negative vertex and any two designated positives.
Every remaining negative vertex must send its edge into the positive set. -/
theorem bag_matching (no : ∀ S, ¬ InternalTight H S) {P N : Finset V} (disj : Disjoint P N)
    (size : P.card = N.card + 1) (outside : 4 ≤ (P ∪ N)ᶜ.card)
    {n p q : V} (hn : n ∈ N) (hp : p ∈ P) (hq : q ∈ P) (pq : p ≠ q)
    (neigh : ∀ v ∈ N, v ≠ n → ∀ w, linked H v w → w ∈ P) :
    ∃ M, Matches H ((P ∪ N) \ {n,p,q}) M := by
  let L := N.erase n
  let R := P \ {p,q}
  have ln : L ⊆ N := Finset.erase_subset _ _
  have rp : R ⊆ P := Finset.sdiff_subset
  have eq : L ∪ R = (P ∪ N) \ {n,p,q} := by
    have a : n ∉ P := fun k => Finset.disjoint_left.mp disj k hn
    have b : p ∉ N := Finset.disjoint_left.mp disj hp
    have c : q ∉ N := Finset.disjoint_left.mp disj hq
    ext v
    simp only [Finset.mem_union,L,R,Finset.mem_erase,Finset.mem_sdiff,
      Finset.mem_insert,Finset.mem_singleton]
    grind
  rw [← eq]
  have equal : L.card = R.card := by
    have sub : ({p,q} : Finset V) ⊆ P :=
      Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    rw [show L.card = _ from Finset.card_erase_of_mem hn,show R.card = _ from
      Finset.card_sdiff_of_subset sub,Finset.card_pair pq,size]
    omega
  apply matches_of_hall H (Disjoint.mono ln rp disj.symm) equal
  intro J sub ne B br all
  have small : 2 * J.card + 3 < Fintype.card V := by
    have le := Finset.card_le_card (sub.trans ln)
    have total := Finset.card_add_card_compl (P ∪ N)
    rw [Finset.card_union_of_disjoint disj] at total
    omega
  let U := insert p (insert q B)
  have ju : Disjoint J U := by
    have up : U ⊆ P := Finset.insert_subset_iff.mpr
      ⟨hp,Finset.insert_subset_iff.mpr ⟨hq,br.trans rp⟩⟩
    exact Disjoint.mono (sub.trans ln) up disj.symm
  have near (v) (hv : v ∈ J) (w) (link : linked H v w) : w ∈ U := by
    obtain ⟨vn,mem⟩ := Finset.mem_erase.mp (sub hv)
    have inside := neigh v mem vn w link
    by_cases hit : w ∈ ({p,q} : Finset V)
    · simp [U] at hit ⊢
      tauto
    have h := all v hv w (Finset.mem_sdiff.mpr ⟨inside,hit⟩) link
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have h := surplus_two H no ne small ju near
  have a : U.card ≤ (insert q B).card + 1 := Finset.card_insert_le _ _
  have b := Finset.card_insert_le q B
  omega

end HomologicalSnark.ActiveEdmonds
end
