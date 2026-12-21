import HomologicalSnark.ConnectedLeaves

/-! A three-vertex shore containing every neighbour of one of its vertices is
tight. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition
open Presentation BridgelessMatching

private abbrev Vertex (G : Presentation m) := Fin G.stars.length
private def atVertex (G : Presentation m) (v : Vertex G) (e : Fin m) :=
  e ∈ starList (G.stars.get v)

private theorem atVertex_iff (G : Presentation m) (v : Vertex G) (e : Fin m) :
    atVertex G v e ↔ touches (G.stars.get v) e := by simp [atVertex,starList,touches]

noncomputable def endsAt (G : Presentation m) (e : Fin m) : Finset (Vertex G) :=
  Finset.univ.filter fun v => e ∈ starList (G.stars.get v)

theorem endsAt_card (G : Presentation m) (dist : DistinctStars G) (e : Fin m) :
    (endsAt G e).card = (G.stars.flatMap starList).count e := by
  have count (s : Star m) (hs : s ∈ G.stars) :
      (starList s).count e = if e ∈ starList s then 1 else 0 := by
    have nd : (starList s).Nodup := by simpa [starList,and_assoc] using dist s hs
    split
    next h => exact List.nodup_iff_count_of_mem.mp nd e h
    next h => exact List.count_eq_zero_of_not_mem h
  rw [List.count_flatMap,show (G.stars.map (List.count e ∘ starList)) =
      G.stars.map (fun s => if e ∈ starList s then 1 else 0) from List.map_congr_left count]
  have rows := Fin.sum_univ_def (fun v : Vertex G => if e ∈ starList (G.stars.get v) then 1 else 0)
  have listing : (List.finRange G.stars.length).map (fun v => if e ∈ starList (G.stars.get v) then 1 else 0) =
      G.stars.map (fun s => if e ∈ starList s then 1 else 0) := by
    apply List.ext_getElem <;> simp
  rw [← listing,← rows]
  simp [endsAt,Finset.sum_boole]

theorem unique_at_star {s : Star m} {x : BitVec m} (one : degreeAt s x = 1) :
    ∃! e, e ∈ starList s ∧ x.getLsbD e.val = true := by
  let marked := (starList s).filter fun e => x.getLsbD e.val
  have length : marked.length = 1 := by
    obtain ⟨a,b,c⟩ := s
    change (x.getLsbD a.val).toNat + (x.getLsbD b.val).toNat + (x.getLsbD c.val).toNat = 1 at one
    cases ha : x.getLsbD a.val <;> cases hb : x.getLsbD b.val <;> cases hc : x.getLsbD c.val <;>
      simp_all [marked,starList]
  obtain ⟨e,eq⟩ := List.length_eq_one_iff.mp length
  have mem (v : Fin m) : v ∈ starList s ∧ x.getLsbD v.val = true ↔ v = e := by
    have hm : v ∈ marked ↔ v ∈ starList s ∧ x.getLsbD v.val = true := List.mem_filter
    rw [← hm,eq,List.mem_singleton]
  exact ⟨e,(mem e).mpr rfl,fun y hy => (mem y).mp hy⟩

/-- If all edges at one vertex stay in a three-vertex shore, every perfect
matching pairs that vertex inside the shore and pairs the remaining vertex
outside. The statement permits inactive labels after contraction. -/
theorem tight_three_of_neighbours {G : Presentation m} (dist : DistinctStars G) (ends : TwoEnds G)
    (S : Finset (Vertex G)) (three : S.card = 3) (outside : 2 ≤ Sᶜ.card) (u : Vertex G)
    (closed : ∀ e, e ∈ starList (G.stars.get u) → ∀ v, e ∈ starList (G.stars.get v) → v ∈ S) :
    Nonempty (TightShore G) := by
  classical
  let shore (v : Vertex G) := decide (v ∈ S)
  refine ⟨⟨shore,?_,?_,?_⟩⟩
  · change 2 ≤ CubicCuts.order (fun v => decide (v ∈ S))
    rw [order_eq,three]; decide
  · have neg : (fun v => !(shore v)) = (fun v => decide (v ∈ Sᶜ)) := by funext v; simp [shore]
    rw [neg]
    change 2 ≤ CubicCuts.order (fun v => decide (v ∈ Sᶜ))
    rw [order_eq]
    exact outside
  · intro x hx
    have localMatch (v : Vertex G) := unique_at_star
      ((matching_at_star_iff (dist _ (G.stars.get_mem v))).mp (hx _ (G.stars.get_mem v)))
    let p (v : Vertex G) := (localMatch v).choose
    have atP (v : Vertex G) : atVertex G v (p v) ∧ x.getLsbD (p v).val = true :=
      (localMatch v).choose_spec.1
    have eqP {v : Vertex G} {e : Fin m} (inc : atVertex G v e) (chosen : x.getLsbD e.val = true) :
        e = p v := (localMatch v).choose_spec.2 _ ⟨inc,chosen⟩
    let fiber (e : Fin m) := Finset.univ.filter (fun v : Vertex G => p v = e)
    have memF (v : Vertex G) (e : Fin m) : v ∈ fiber e ↔ p v = e := by simp [fiber]
    have pairs (v : Vertex G) : (fiber (p v)).card = 2 := by
      have same : fiber (p v) = endsAt G (p v) := by
        ext w
        rw [memF]
        simp only [endsAt,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun h => h ▸ (atP w).1,fun he => (eqP he (atP v).2).symm⟩
      have pos : 0 < (fiber (p v)).card := Finset.card_pos.mpr ⟨v,(memF v _).mpr rfl⟩
      rw [same,endsAt_card G dist] at pos ⊢
      rcases ends (p v) with h|h <;> omega
    have inside : fiber (p u) ⊆ S := by
      intro v hv
      exact closed _ (atP u).1 v (((memF v _).mp hv) ▸ (atP v).1)
    have remaining : (S \ fiber (p u)).card = 1 := by
      rw [Finset.card_sdiff_of_subset inside,three,pairs]
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp remaining
    have memw : w ∈ S \ fiber (p u) := hw ▸ Finset.mem_singleton_self _
    obtain ⟨win,wout⟩ := Finset.mem_sdiff.mp memw
    have other : p w ≠ p u := fun h => wout ((memF w _).mpr h)
    have only {v} (sv : v ∈ S) (ne : p v ≠ p u) : v = w :=
      Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨sv,fun mem => ne ((memF v _).mp mem)⟩)
    have exits : ∃ y, y ∉ S ∧ p y = p w := by
      by_contra! no
      have sub : fiber (p w) ⊆ {w} := by
        intro v hv
        have eq := (memF v _).mp hv
        have sv : v ∈ S := by by_contra n; exact no v n eq
        exact Finset.mem_singleton.mpr (only sv (eq ▸ other))
      have le := Finset.card_le_card sub
      rw [pairs,Finset.card_singleton] at le
      omega
    apply Finset.card_eq_one.mpr
    refine ⟨p w,Finset.ext fun e => ?_⟩
    simp only [selected,crossingEdges,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a,b,diff,ha,hb⟩,bit⟩
      have ea := eqP ((atVertex_iff G a e).mpr ha) bit
      have eb := eqP ((atVertex_iff G b e).mpr hb) bit
      have leave {v y : Vertex G} (vin : v ∈ S) (yout : y ∉ S) (ev : e = p v) (ey : e = p y) :
          e = p w := by
        have neq : p v ≠ p u := fun eq =>
          yout (inside ((memF y _).mpr (ey.symm.trans (ev.trans eq))))
        exact ev.trans (congrArg p (only vin neq))
      by_cases aS : a ∈ S <;> by_cases bS : b ∈ S
      · simp [shore,aS,bS] at diff
      · exact leave aS bS ea eb
      · exact leave bS aS eb ea
      · simp [shore,aS,bS] at diff
    · rintro rfl
      obtain ⟨y,yout,eq⟩ := exits
      exact ⟨⟨w,y,by simp [shore,win,yout],(atVertex_iff ..).mp (atP w).1,
        (atVertex_iff ..).mp (eq ▸ (atP y).1)⟩,(atP w).2⟩

noncomputable def neighbours (G : Presentation m) (v : Vertex G) : Finset (Vertex G) := by
  classical
  exact Finset.univ.filter fun w => w ≠ v ∧ ∃ e, atVertex G v e ∧ atVertex G w e

theorem terminal_three_neighbours {G : Presentation m} (h : TerminalComponent G)
    (large : 5 ≤ G.stars.length) (u : Vertex G) : 3 ≤ (neighbours G u).card := by
  classical
  by_contra! small
  let N := insert u (neighbours G u)
  have size : N.card ≤ 3 := by
    have le := Finset.card_insert_le u (neighbours G u)
    change (insert u (neighbours G u)).card ≤ 3
    omega
  have avail : 3 ≤ (Finset.univ : Finset (Vertex G)).card := by simp; omega
  obtain ⟨S,inc,_,three⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ N) size avail
  have outside : 2 ≤ Sᶜ.card := by rw [Finset.card_compl,three]; simp; omega
  apply h.terminal (tight_three_of_neighbours h.distinct h.ends S three outside u ?_)
  intro e he v hv
  by_cases eq : v = u
  · exact inc (eq ▸ Finset.mem_insert_self ..)
  · apply inc
    apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq,e,he,hv⟩

/-- In a terminal component of order at least five, each neighbour of a
vertex has a unique joining label. This eliminates parallel edges even when
the original tight-cut contractions retained unused labels. -/
theorem terminal_simple {G : Presentation m} (h : TerminalComponent G)
    (large : 5 ≤ G.stars.length) (u : Fin G.stars.length) :
    (neighbours G u).card = 3 ∧ ∀ v ∈ neighbours G u,
      ∃! e, e ∈ starList (G.stars.get u) ∧ e ∈ starList (G.stars.get v) := by
  classical
  let N := neighbours G u
  let L := (starList (G.stars.get u)).toFinset
  have nmem (v : N) : v.val ≠ u ∧ ∃ e, atVertex G u e ∧ atVertex G v.val e :=
    (Finset.mem_filter.mp v.property).2
  let pick (v : N) : L := ⟨(nmem v).2.choose,List.mem_toFinset.mpr (nmem v).2.choose_spec.1⟩
  have picked (v : N) : atVertex G v.val (pick v).val := (nmem v).2.choose_spec.2
  have unique {e : Fin m} (inc : atVertex G u e) {v w : N} (a : atVertex G v.val e)
      (b : atVertex G w.val e) : v = w := by
    have mem {y : Vertex G} : y ∈ endsAt G e ↔ atVertex G y e := by simp [endsAt,atVertex]
    have bound : (endsAt G e).card ≤ 2 := by rw [endsAt_card G h.distinct]; rcases h.ends e with z|two <;> omega
    have single : ((endsAt G e).erase u).card ≤ 1 := by
      rw [Finset.card_erase_of_mem (mem.mpr inc)]; omega
    exact Subtype.ext (Finset.card_le_one_iff.mp single
      (Finset.mem_erase.mpr ⟨(nmem v).1,mem.mpr a⟩) (Finset.mem_erase.mpr ⟨(nmem w).1,mem.mpr b⟩))
  have inj : Function.Injective pick := by
    intro v w eq
    have atW : atVertex G w.val (pick v).val := by rw [eq]; exact picked w
    exact unique ((nmem v).2.choose_spec.1) (picked v) atW
  have cards : L.card = 3 := by
    have nd : (starList (G.stars.get u)).Nodup := by
      simpa [starList,and_assoc] using h.distinct _ (G.stars.get_mem u)
    exact List.toFinset_card_of_nodup nd
  have lower := terminal_three_neighbours h large u
  have upper := Fintype.card_le_of_injective pick inj
  simp only [Fintype.card_coe] at upper
  have cn : N.card = 3 := le_antisymm (upper.trans cards.le) lower
  have surj := ((Fintype.bijective_iff_injective_and_card pick).mpr
    ⟨inj,by simpa only [Fintype.card_coe] using cn.trans cards.symm⟩).2
  refine ⟨cn,fun v hv => ?_⟩
  let w : N := ⟨v,hv⟩
  refine ⟨(pick w).val,⟨(nmem w).2.choose_spec.1,picked w⟩,?_⟩
  rintro e ⟨eu,ev⟩
  obtain ⟨z,hz⟩ := surj ⟨e,List.mem_toFinset.mpr eu⟩
  have edge : (pick z).val = e := congrArg Subtype.val hz
  have same : z = w := unique eu (edge ▸ picked z) ev
  exact edge.symm.trans (congrArg (fun t => (pick t).val) same)

end HomologicalSnark.CutDecomposition
