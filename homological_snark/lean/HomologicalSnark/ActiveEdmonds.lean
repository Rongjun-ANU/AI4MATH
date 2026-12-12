import HomologicalSnark.SmallLeafCover
import HomologicalSnark.MatchingPivots

/-! Edmonds' constraints on the surviving labels of a tight-cut leaf.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.ActiveEdmonds
open Presentation CutDecomposition MatchingPivots BipartiteCovers
open OAI.MatchingEntropy
open scoped Classical

abbrev Vertices (G : Presentation m) := Fin G.stars.length
abbrev Model (G : Presentation m) := LooplessGraph (Vertices G) (Active G)

variable {G : Presentation m}

def Realizes (H : Model G) : Prop :=
  ∀ v e, H.Incident v e ↔ e.val ∈ starList (G.stars.get v)

private theorem active_of_mem {v : Vertices G} {e : Fin m}
    (he : e ∈ starList (G.stars.get v)) : incident G.stars e :=
  ⟨_,G.stars.get_mem v,by simpa [starList,touches] using he⟩

/-- The endpoints come from the two occurrences in the list of retained
stars. This construction works after contraction and allows parallel edges. -/
theorem exists_model (dist : DistinctStars G) (ends : TwoEnds G) :
    ∃ H : Model G, Realizes H := by
  have two (e : Active G) : ∃ a b : Vertices G, a ≠ b ∧ endsAt G e.val = {a,b} := by
    have mem : e.val ∈ G.stars.flatMap starList := by
      obtain ⟨s,hs,h⟩ := e.property
      exact List.mem_flatMap.mpr ⟨s,hs,by simpa [starList,touches] using h⟩
    apply Finset.card_eq_two.mp
    rw [endsAt_card G dist]
    have pos := List.count_pos_iff.mpr mem
    rcases ends e.val with h|h <;> omega
  choose a b ab pair using two
  refine ⟨⟨a,b,ab⟩,fun v e => ?_⟩
  have mem : v ∈ endsAt G e.val ↔ e.val ∈ starList (G.stars.get v) := by simp [endsAt]
  rw [← mem,pair]
  change a e = v ∨ b e = v ↔ _
  simp [eq_comm]

theorem cubic {H : Model G} (real : Realizes H) (dist : DistinctStars G) (v : Vertices G) :
    (Finset.univ.filter (H.Incident v)).card = 3 := by
  have nd : (starList (G.stars.get v)).Nodup := by
    simpa [starList,and_assoc] using dist _ (G.stars.get_mem v)
  trans (starList (G.stars.get v)).toFinset.card
  · apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      exact List.mem_toFinset.mpr ((real v e).mp (Finset.mem_filter.mp he).2)
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro e he
      have mem := List.mem_toFinset.mp he
      exact ⟨⟨e,active_of_mem mem⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(real v _).mpr mem⟩,rfl⟩
  · rw [List.toFinset_card_of_nodup nd]
    rfl

noncomputable def encode {H : Model G} (real : Realizes H) (dist : DistinctStars G)
    (x : BitVec m) (hx : G.PerfectMatching x) : H.Matching := by
  refine ⟨Finset.univ.filter (fun e : Active G => x.getLsbD e.val.val = true),fun v => ?_⟩
  obtain ⟨e,⟨mem,on⟩,uniq⟩ := unique_at_star
    ((matching_at_star_iff (dist _ (G.stars.get_mem v))).mp (hx _ (G.stars.get_mem v)))
  refine ⟨⟨e,active_of_mem mem⟩,⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩,
    (real v _).mpr mem⟩,fun a ha => Subtype.ext ?_⟩
  exact uniq a.val ⟨(real v a).mp ha.2,(Finset.mem_filter.mp ha.1).2⟩

theorem mem_encode {H : Model G} (real : Realizes H) (dist : DistinctStars G)
    (x : BitVec m) (hx : G.PerfectMatching x) (e : Active G) :
    e ∈ (encode real dist x hx).val ↔ x.getLsbD e.val.val = true := by
  simp [encode]

noncomputable def decode {H : Model G} (M : H.Matching) : BitVec m :=
  bits (M.val.image Subtype.val)

theorem decode_bit {H : Model G} (M : H.Matching) (e : Active G) :
    (decode M).getLsbD e.val.val = true ↔ e ∈ M.val := by
  rw [decode,bits_at,decide_eq_true_eq]
  rw [Finset.mem_image]
  exact ⟨fun ⟨b,hb,h⟩ => (Subtype.ext h : b = e) ▸ hb,fun h => ⟨e,h,rfl⟩⟩

theorem decode_perfect {H : Model G} (real : Realizes H) (dist : DistinctStars G)
    (M : H.Matching) : G.PerfectMatching (decode M) := by
  intro s hs
  obtain ⟨v,rfl⟩ := List.mem_iff_get.mp hs
  have nd : (starList (G.stars.get v)).Nodup := by
    simpa [starList,and_assoc] using dist _ hs
  apply (matching_at_star_iff (dist _ hs)).mpr
  rw [decode,degree_eq_card _ nd]
  obtain ⟨e,⟨he,inc⟩,uniq⟩ := M.property v
  apply Finset.card_eq_one.mpr
  refine ⟨e.val,Finset.ext fun a => ?_⟩
  rw [Finset.mem_inter,List.mem_toFinset,Finset.mem_image,Finset.mem_singleton]
  constructor
  · rintro ⟨mem,b,hb,rfl⟩
    exact congrArg Subtype.val (uniq b ⟨hb,(real v b).mpr mem⟩)
  · rintro rfl
    exact ⟨(real v e).mp inc,e,he,rfl⟩

end HomologicalSnark.ActiveEdmonds
