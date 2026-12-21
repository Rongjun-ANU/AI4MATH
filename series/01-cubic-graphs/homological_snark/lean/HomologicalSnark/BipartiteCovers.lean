import HomologicalSnark.CutDecomposition
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Three disjoint perfect matchings on the active edges of a cubic
bipartite component, including parallel edges. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BipartiteCovers
open Presentation

private def fiber [DecidableEq V] (A : Finset E) (endAt : E → V) (v : V) := A.filter fun e => endAt e = v

private theorem count_over [DecidableEq V] (A : Finset E) (f : E → V) (S : Finset V)
    (reg : ∀ v, (fiber A f v).card = d) : (A.filter fun e => f e ∈ S).card = S.card * d := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter A S f]
  simpa [fiber] using Finset.sum_congr (s₁ := S) rfl (fun v _ => reg v)

private theorem regular_matching [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] [DecidableEq E]
    (A : Finset E) (src : E → L) (dst : E → R) (d : Nat) (pos : 0 < d)
    (left : ∀ l, (fiber A src l).card = d) (right : ∀ r, (fiber A dst r).card = d) :
    ∃ B ⊆ A, (∀ l, (fiber B src l).card = 1) ∧ ∀ r, (fiber B dst r).card = 1 := by
  classical
  let N (l : L) := (fiber A src l).image dst
  have hall (S : Finset L) : S.card ≤ (S.biUnion N).card := by
    apply (Nat.mul_le_mul_right_iff pos).mp
    rw [← count_over A src S left,← count_over A dst (S.biUnion N) right]
    apply Finset.card_le_card
    intro e he
    obtain ⟨ea,es⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨ea,Finset.mem_biUnion.mpr
      ⟨src e,es,Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨ea,rfl⟩,rfl⟩⟩⟩
  obtain ⟨partner,inj,neigh⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have total₁ := count_over A src Finset.univ left
  have total₂ := count_over A dst Finset.univ right
  simp only [Finset.mem_univ,Finset.filter_true,Finset.card_univ] at total₁ total₂
  have onto := ((Fintype.bijective_iff_injective_and_card partner).mpr
    ⟨inj,Nat.eq_of_mul_eq_mul_right pos (total₁.symm.trans total₂)⟩).2
  have witnesses (l : L) : ∃ e ∈ A, src e = l ∧ dst e = partner l := by
    obtain ⟨e,he,hr⟩ := Finset.mem_image.mp (neigh l)
    obtain ⟨ea,el⟩ := Finset.mem_filter.mp he
    exact ⟨e,ea,el,hr⟩
  choose pick inside source target using witnesses
  let B := Finset.univ.image pick
  have member (e : E) : e ∈ B ↔ ∃ l, pick l = e := by simp [B]
  refine ⟨B,fun e he => ?_,fun l => ?_,fun r => ?_⟩
  · obtain ⟨l,rfl⟩ := (member e).mp he
    exact inside l
  · apply Finset.card_eq_one.mpr
    refine ⟨pick l,Finset.ext fun e => ?_⟩
    simp only [fiber,Finset.mem_filter,member,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨q,rfl⟩,eq⟩; rw [source] at eq; rw [eq]
    · rintro rfl; exact ⟨⟨l,rfl⟩,source l⟩
  · obtain ⟨l,rfl⟩ := onto r
    apply Finset.card_eq_one.mpr
    refine ⟨pick l,Finset.ext fun e => ?_⟩
    simp only [fiber,Finset.mem_filter,member,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨q,rfl⟩,eq⟩; rw [target] at eq; rw [inj eq]
    · rintro rfl; exact ⟨⟨l,rfl⟩,target l⟩

/-- The vertices are partitioned into two shores. Each active edge has one
endpoint on each shore. Inactive labels allow components of a decomposition
to be represented in the ambient coordinates of the original graph. -/
structure Bipartition (G : Presentation m) (l r : Nat) where
  active : Finset (Fin m)
  vertex : Fin G.stars.length ≃ Fin l ⊕ Fin r
  src : Fin m → Fin l
  dst : Fin m → Fin r
  incident : ∀ v e, e ∈ starList G.stars[v.val] ↔ e ∈ active ∧
    Sum.elim (fun i => src e = i) (fun j => dst e = j) (vertex v)
  distinct : ∀ s ∈ G.stars, (starList s).Nodup

private theorem remove_count [DecidableEq V] [DecidableEq E] {A B : Finset E} (sub : B ⊆ A)
    (f : E → V) (v : V) : (fiber (A \ B) f v).card = (fiber A f v).card - (fiber B f v).card := by
  have eq : fiber (A \ B) f v = fiber A f v \ fiber B f v := by
    ext e; simp [fiber]; tauto
  rw [eq]
  exact Finset.card_sdiff_of_subset (show fiber B f v ⊆ fiber A f v from Finset.filter_subset_filter _ sub)

def bits (A : Finset (Fin m)) : BitVec m :=
  (BitVec.ofBoolListLE (List.ofFn fun e : Fin m => decide (e ∈ A))).cast (by simp)

theorem bits_at (A : Finset (Fin m)) (e : Fin m) :
    (bits A).getLsbD e.val = decide (e ∈ A) := by
  simp only [bits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dite_eq_left e.isLt,Option.getD_some]

theorem degree_eq_card (t : Star m) (nd : (starList t).Nodup) (B : Finset (Fin m)) :
    degreeAt t (bits B) = ((starList t).toFinset ∩ B).card := by
  have eq : (starList t).toFinset ∩ B = ((starList t).filter (fun e => decide (e ∈ B))).toFinset := by
    ext; simp
  rw [eq,List.toFinset_card_of_nodup (nd.filter _)]
  simp only [degreeAt,bits_at,starList]
  by_cases a : t.1 ∈ B <;> by_cases b : t.2.1 ∈ B <;> by_cases c : t.2.2 ∈ B <;> simp [a,b,c]

theorem three_matchings {G : Presentation m} (P : Bipartition G l r) :
    ∃ a b c, G.PerfectMatching a ∧ G.PerfectMatching b ∧ G.PerfectMatching c ∧
      ∀ e : Fin m, multiplicity [a,b,c] e = 1 := by
  classical
  let star (v : Fin G.stars.length) := (starList G.stars[v.val]).toFinset
  have star_card (v) : (star v).card = 3 := by
    dsimp only [star]
    rw [List.toFinset_card_of_nodup (P.distinct _ (List.getElem_mem ..))]
    rfl
  have sl (i : Fin l) : fiber P.active P.src i = star (P.vertex.symm (.inl i)) := by
    ext e; simp [fiber,star,P.incident]
  have sr (j : Fin r) : fiber P.active P.dst j = star (P.vertex.symm (.inr j)) := by
    ext e; simp [fiber,star,P.incident]
  have l₃ (i) : (fiber P.active P.src i).card = 3 := (congrArg Finset.card (sl i)).trans (star_card _)
  have r₃ (i) : (fiber P.active P.dst i).card = 3 := (congrArg Finset.card (sr i)).trans (star_card _)
  obtain ⟨A,asub,al,ar⟩ := regular_matching P.active P.src P.dst 3 (by decide) l₃ r₃
  let rest := P.active \ A
  have l₂ (i) : (fiber rest P.src i).card = 2 := by rw [show rest = _ from rfl,remove_count asub,l₃,al]
  have r₂ (j) : (fiber rest P.dst j).card = 2 := by rw [show rest = _ from rfl,remove_count asub,r₃,ar]
  obtain ⟨B,bsub,bl,br⟩ := regular_matching rest P.src P.dst 2 (by decide) l₂ r₂
  let C := rest \ B
  have cl (i) : (fiber C P.src i).card = 1 := by rw [show C = _ from rfl,remove_count bsub,l₂,bl]
  have cr (j) : (fiber C P.dst j).card = 1 := by rw [show C = _ from rfl,remove_count bsub,r₂,br]
  have matching (D : Finset (Fin m)) (dl : ∀ i, (fiber (D ∩ P.active) P.src i).card = 1)
      (dr : ∀ j, (fiber (D ∩ P.active) P.dst j).card = 1) : G.PerfectMatching (bits D) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_iff_getElem.mp ht
    let v' : Fin G.stars.length := ⟨v,hv⟩
    have nd := P.distinct _ ht
    apply (matching_at_star_iff (by simpa [starList,and_assoc] using nd)).mpr
    rw [degree_eq_card _ nd]
    change (star v' ∩ D).card = 1
    cases eq : P.vertex v' with
    | inl i =>
      have h : star v' ∩ D = fiber (D ∩ P.active) P.src i := by
        ext e; simp [star,fiber,P.incident,eq,and_comm,and_assoc]
      exact h ▸ dl i
    | inr j =>
      have h : star v' ∩ D = fiber (D ∩ P.active) P.dst j := by
        ext e; simp [star,fiber,P.incident,eq,and_comm,and_assoc]
      exact h ▸ dr j
  have ab : B ⊆ P.active := fun e he => (Finset.mem_sdiff.mp (bsub he)).1
  let last := C ∪ (Finset.univ \ P.active)
  have last_active : last ∩ P.active = C := by
    ext e
    simp [last,C,rest]
    tauto
  have ma := matching A (by simpa [Finset.inter_eq_left.mpr asub] using al)
    (by simpa [Finset.inter_eq_left.mpr asub] using ar)
  have mb := matching B (by simpa [Finset.inter_eq_left.mpr ab] using bl)
    (by simpa [Finset.inter_eq_left.mpr ab] using br)
  have mc := matching last (by simpa [last_active] using cl) (by simpa [last_active] using cr)
  refine ⟨bits A,bits B,bits last,ma,mb,mc,fun e => ?_⟩
  simp only [multiplicity,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bits_at]
  have hba (hb : e ∈ B) : e ∉ A := (Finset.mem_sdiff.mp (bsub hb)).2
  have haa : e ∈ A → e ∈ P.active := fun he => asub he
  have hbb : e ∈ B → e ∈ P.active := fun he => ab he
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> by_cases act : e ∈ P.active <;>
    simp_all [last,C,rest]

theorem odd_cover {G : Presentation m} (P : Bipartition G l r) : OddMatchingCover G := by
  obtain ⟨a,b,c,ha,hb,hc,once⟩ := three_matchings P
  exact ⟨[a,b,c],by simp [ha,hb,hc],by simp only [List.length_cons,List.length_nil],
    fun e => by rw [once]⟩

end HomologicalSnark.BipartiteCovers
