import HomologicalSnark.DotCensus
import HomologicalSnark.DotWitnesses

/-! Table 2. The representatives of each row are actual labelled graphs.
Every candidate admits a checked bijection to a representative, and every
representative occurs up to isomorphism in the row.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Dots
open NamedExamples Presentation

set_option Elab.async false
set_option maxRecDepth 26000

private theorem no_paint {m r : Nat} {P : Presentation m}
    (rank : P.HasRank r) (dist : DistinctStars P) : ¬ TaitColorable P := by
  obtain ⟨L,sf⟩ := rank.2.1
  intro h
  exact (sumFree_iff_kernel_avoids L).mp sf 0
    ((tait_colourable_iff_zero_forbidden P dist).mp h) L.read_zero

theorem small_realized :
    Realized first blanusaOne ∧ Realized second blanusaTwo := by
  have a : DistinctStars blanusaOne := by unfold DistinctStars; decide +kernel
  have b : DistinctStars blanusaTwo := by unfold DistinctStars; decide +kernel
  exact ⟨⟨shape_sound (by decide +kernel),
      ordering_sound (code := 0x1cd63d6a4a20611c3128c80) (last := 4) (by decide +kernel),
      blanusaOne_incidence,a,no_paint blanusaOne_rank a⟩,
    ⟨shape_sound (by decide +kernel),
      ordering_sound (code := 0x1cd63d6a4a0e61143180c80) (last := 4) (by decide +kernel),
      blanusaTwo_incidence,b,no_paint blanusaTwo_rank b⟩⟩

theorem small_row :
    Census (withRight pet) [first,second] 2 ∧
    (first.n = 18 ∧ Realized first blanusaOne ∧ blanusaOne.HasRank 4) ∧
    (second.n = 18 ∧ Realized second blanusaTwo ∧ blanusaTwo.HasRank 5 ∧
      ExcludesFour blanusaTwo) :=
  ⟨pet_pet,⟨rfl,small_realized.1,blanusaOne_rank⟩,
    ⟨rfl,small_realized.2,blanusaTwo_rank,blanusaTwo_no_rank_four_map⟩⟩

def LargeRow (candidates : List Graph) (order size : Nat) :=
  ∃ reps, Census candidates reps size ∧ ∀ G ∈ reps, G.n = order ∧ Verified G

private theorem large_of {ids : List Nat} {xs : List Graph} {size order : Nat}
    (h : Census xs (select catalogue ids) size)
    (ok : (ids.all fun i => decide (i < catalogue.length) && catalogue[i]!.n == order) = true) :
    LargeRow xs order size := by
  refine ⟨_,h,?_⟩
  intro G hG
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hG
  have t := List.all_eq_true.mp ok i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
  exact ⟨t.2,larger_verified _ (List.mem_iff_getElem.mpr
    ⟨i,t.1,(getElem!_pos catalogue i t.1).symm⟩)⟩

theorem larger_rows :
    LargeRow (withRight first) 26 45 ∧ LargeRow (withRight second) 26 71 ∧
    LargeRow (withLeft first) 26 21 ∧ LargeRow (withLeft second) 26 32 ∧
    LargeRow (withRight flower) 28 28 ∧ LargeRow (withRight loupekine) 30 48 :=
  ⟨large_of first_pet (by decide +kernel),large_of second_pet (by decide +kernel),
    large_of pet_first (by decide +kernel),large_of pet_second (by decide +kernel),
    large_of flower_pet (by decide +kernel),large_of loupekine_pet (by decide +kernel)⟩

/-- Exact isomorphism classes in the six larger scans, before and after
deduplication across rows. Each class has a representative whose minimum
sum-free rank exists and is strictly greater than four. -/
theorem table_two :
    memberships.length = 245 ∧ Census larger catalogue 185 ∧
    (∀ G ∈ catalogue, Verified G) ∧
    (∀ G ∈ larger, ∃ H ∈ catalogue, Iso G H ∧ Verified H) := by
  refine ⟨memberships_count,cross_family,larger_verified,?_⟩
  intro G h
  obtain ⟨H,hH,e⟩ := cross_family.1.1 G h
  exact ⟨H,hH,e,larger_verified H hH⟩

private theorem Relabel.chain {A B C : Graph} {f g : Nat → Nat}
    (a : Relabel A B f) (b : Relabel B C g) : Relabel A C (g ∘ f) := by
  have v := (a.vertices.map g).trans b.vertices
  have e := (a.edges.map (send g)).trans b.edges
  rw [List.map_map] at v e
  exact ⟨a.good,v,e⟩

private theorem Relabel.inverse {G H : Graph} {f : Nat → Nat}
    (a : Relabel G H f) : ∃ g, Relabel H G g := by
  have pre (j : Nat) : ∃ i, j < H.n → i < G.n ∧ f i = j := by
    by_cases b : j < H.n
    · obtain ⟨i,hi,h⟩ := List.mem_map.mp (a.vertices.mem_iff.mpr (List.mem_range.mpr b))
      exact ⟨i,fun _ => ⟨List.mem_range.mp hi,h⟩⟩
    exact ⟨0,fun h => False.elim (b h)⟩
  let g := fun j => Classical.choose (pre j)
  have back (i : Nat) (hi : i < G.n) : g (f i) = i := by
    have t := Classical.choose_spec (pre (f i)) (a.valid i hi)
    exact a.inj t.1 hi t.2
  refine ⟨g,?_,?_,?_⟩
  · intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (a.edges.mem_iff.mpr he)
    exact ⟨a.valid _ (a.good d hd).1,a.valid _ (a.good d hd).2⟩
  · have v := a.vertices.map g
    rw [List.map_map,List.map_congr_left (l := G.nodes) (f := g ∘ f) (g := id)
      (fun i hi => back i (List.mem_range.mp hi)),List.map_id] at v
    exact v.symm
  have e := a.edges.map (send g)
  rw [List.map_map,List.map_congr_left (l := darts G.edges)
    (f := send g ∘ send f) (g := id) (fun d hd =>
      Prod.ext (back _ (a.good d hd).1) (back _ (a.good d hd).2)),List.map_id] at e
  exact e.symm

/-- A chain of the checked equivalences gives one vertex permutation
carrying the entire dart list to its target. -/
theorem Iso.bijections {G H : Graph} (i : Iso G H) :
    (Good G → ∃ f, Relabel G H f) ∧ (Good H → ∃ g, Relabel H G g) := by
  induction i with
  | relabel r => exact ⟨fun _ => ⟨_,r⟩,fun _ => r.inverse⟩
  | refl G =>
    have r (good : Good G) : ∃ f, Relabel G G f := by
      refine ⟨id,good,by simp,?_⟩
      change ((darts G.edges).map id).Perm _
      simp
    exact ⟨r,r⟩
  | symm _ ih => exact ih.symm
  | trans _ _ a b =>
    constructor
    · intro good
      obtain ⟨f,p⟩ := a.1 good
      obtain ⟨_,r⟩ := p.inverse
      obtain ⟨g,q⟩ := b.1 r.good
      exact ⟨_,p.chain q⟩
    intro good
    obtain ⟨g,q⟩ := b.2 good
    obtain ⟨_,r⟩ := q.inverse
    obtain ⟨f,p⟩ := a.2 r.good
    exact ⟨_,q.chain p⟩

theorem direct_witness {G : Graph} (hg : G ∈ larger) :
    ∃ H ∈ catalogue, Verified H ∧ ∃ f, Relabel G H f := by
  obtain ⟨H,hh,e,t⟩ := table_two.2.2.2 G hg
  refine ⟨H,hh,t,?_⟩
  obtain ⟨m,P,valid,_⟩ := t
  obtain ⟨g,p⟩ := e.bijections.2 valid.1.1
  exact p.inverse

end HomologicalSnark.Dots
