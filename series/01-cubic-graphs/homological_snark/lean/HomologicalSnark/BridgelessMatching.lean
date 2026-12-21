import HomologicalSnark.LabelledIncidence
import HomologicalSnark.CubicCuts
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! Petersen's perfect-matching existence theorem for the labelled cubic
presentations, allowing parallel edges. The proof counts directed incidences
at the odd components in Mathlib's Tutte criterion.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.BridgelessMatching
open CubicCuts SimpleGraph Presentation

private def arcs (es : List (Edge v)) := es.flatMap fun e => [e,e.swap]

private theorem arc_rev {es : List (Edge v)} {x y : Fin v} (h : (x,y) ∈ arcs es) : (y,x) ∈ arcs es := by
  obtain ⟨⟨a,b⟩,he,h⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨(a,b),he,?_⟩
  simp only [Prod.swap_prod_mk,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h ⊢
  tauto

def supportGraph (es : List (Edge v)) : SimpleGraph (Fin v) where
  Adj x y := x ≠ y ∧ (x,y) ∈ arcs es
  symm := ⟨fun _ _ h => ⟨h.1.symm,arc_rev h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem boundary_count (es : List (Edge v)) (U : Finset (Fin v)) :
    ((arcs es).filter fun a => decide (a.1 ∈ U ∧ a.2 ∉ U)).length =
      cutSize es (fun x => decide (x ∈ U)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;>
      simp [arcs,cutSize,hx,hy] at ih ⊢ <;> omega

theorem order_eq (U : Finset (Fin v)) : order (fun x => decide (x ∈ U)) = U.card := by
  have same : ((List.finRange v).filter (fun x => decide (x ∈ U))).toFinset = U := by
    ext x
    simp
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange v).filter _)).symm.trans
    (congrArg Finset.card same)

private theorem incoming_count (es : List (Edge v)) (cubic : Cubic es) (T : Finset (Fin v)) :
    ((arcs es).filter fun a => decide (a.2 ∈ T)).length = 3*T.card := by
  have perm : ((arcs es).map Prod.snd).Perm (ends es) := by
    clear cubic
    induction es with
    | nil => exact .nil
    | cons e es ih =>
      simpa [arcs,ends] using (List.Perm.swap e.1 e.2 ((arcs es).map Prod.snd)).trans
        (List.Perm.cons e.1 (List.Perm.cons e.2 ih))
  have eq := ((perm.trans cubic).filter (fun x => decide (x ∈ T))).length_eq
  rw [List.filter_map,List.length_map] at eq
  have triple (vs : List (Fin v)) :
      ((vs.flatMap fun i => [i,i,i]).filter fun i => decide (i ∈ T)).length =
        3*(vs.filter fun i => decide (i ∈ T)).length := by
    induction vs with
    | nil => rfl
    | cons i vs ih => by_cases h : i ∈ T <;> simp [h] at ih ⊢ <;> omega
  exact eq.trans ((triple _).trans (congrArg (3*·) (order_eq T)))

private theorem count_components {ι : Type*} (O : Finset ι) (U : ι → Finset (Fin v))
    (T : Finset (Fin v)) (as : List (Edge v))
    (unique : ∀ i ∈ O, ∀ j ∈ O, ∀ x ∈ U i, x ∈ U j → i = j)
    (exit_to : ∀ a ∈ as, ∀ i ∈ O, a.1 ∈ U i → a.2 ∉ U i → a.2 ∈ T) :
    ∑ i ∈ O, (as.filter fun a => decide (a.1 ∈ U i ∧ a.2 ∉ U i)).length ≤
      (as.filter fun a => decide (a.2 ∈ T)).length := by
  classical
  induction as with
  | nil => simp
  | cons a as ih =>
    have tail := ih (fun b hb => exit_to b (List.mem_cons_of_mem _ hb))
    let leaves (i : ι) := a.1 ∈ U i ∧ a.2 ∉ U i
    have split (i : ι) : ((a :: as).filter fun b => decide (b.1 ∈ U i ∧ b.2 ∉ U i)).length =
        (if leaves i then 1 else 0) + (as.filter fun b => decide (b.1 ∈ U i ∧ b.2 ∉ U i)).length := by
      by_cases h : a.1 ∈ U i ∧ a.2 ∉ U i <;> simp [leaves,h,Nat.add_comm]
    rw [Finset.sum_congr rfl (fun i _ => split i),Finset.sum_add_distrib,Finset.sum_boole]
    by_cases ht : a.2 ∈ T
    · have one : (O.filter leaves).card ≤ 1 := Finset.card_le_one.mpr (by
        intro i hi j hj
        rw [Finset.mem_filter] at hi hj
        exact unique i hi.1 j hj.1 _ hi.2.1 hj.2.1)
      simp only [ht,decide_true,List.filter_cons_of_pos,List.length_cons,Nat.cast_id]
      change (O.filter leaves).card + _ ≤ _ + 1
      omega
    · have empty : O.filter leaves = ∅ := Finset.filter_eq_empty_iff.mpr (fun i hi hl =>
        ht (exit_to a List.mem_cons_self i hi hl.1 hl.2))
      simpa [ht,empty] using tail

/-- The finite simple support of a cubic bridgeless edge list has a perfect
matching. All cut counts in the proof retain the multiplicities of the list. -/
theorem support_perfect (es : List (Edge v)) (cubic : Cubic es) (hb : Bridgeless es) :
    ∃ M : (supportGraph es).Subgraph, M.IsPerfectMatching := by
  classical
  let H := supportGraph es
  apply H.tutte.mpr
  intro S
  let K := ((⊤ : H.Subgraph).deleteVerts S).coe
  let O := K.oddComponents.toFinset
  let U (c : K.ConnectedComponent) := c.supp.toFinset.map (Function.Embedding.subtype _)
  have mem (c : K.ConnectedComponent) (x : Fin v) : x ∈ U c ↔
      ∃ hx : x ∈ ((⊤ : H.Subgraph).deleteVerts S).verts, K.connectedComponentMk ⟨x,hx⟩ = c := by
    simp [U,ConnectedComponent.mem_supp_iff]
  have unique : ∀ i ∈ O, ∀ j ∈ O, ∀ x ∈ U i, x ∈ U j → i = j := by
    intro i _ j _ x hi hj
    obtain ⟨_,rfl⟩ := (mem i x).mp hi
    obtain ⟨_,rfl⟩ := (mem j x).mp hj
    rfl
  have exit_to : ∀ a ∈ arcs es, ∀ i ∈ O, a.1 ∈ U i → a.2 ∉ U i → a.2 ∈ S.toFinset := by
    rintro ⟨x,y⟩ ha i _ hx hy
    by_contra no
    have hys : y ∉ S := by simpa using no
    obtain ⟨hxv,rfl⟩ := (mem i x).mp hx
    have hyv : y ∈ ((⊤ : H.Subgraph).deleteVerts S).verts := by simpa using hys
    have ha' : H.Adj y x := ⟨fun eq => hy (eq ▸ hx),arc_rev ha⟩
    have hxy : K.Adj ⟨y,hyv⟩ ⟨x,hxv⟩ := by
      have hxs : x ∉ S := by simpa using hxv
      simpa [K,hxs,hys] using ha'
    exact hy ((mem _ _).mpr ⟨hyv,ConnectedComponent.connectedComponentMk_eq_of_adj hxy⟩)
  have lower (c : K.ConnectedComponent) (hc : c ∈ O) :
      3 ≤ ((arcs es).filter fun a => decide (a.1 ∈ U c ∧ a.2 ∉ U c)).length := by
    rw [boundary_count]
    apply odd_cut_inequality cubic hb
    rw [order_eq]
    have odd : Odd c.supp.ncard := Set.mem_toFinset.mp hc
    change (c.supp.toFinset.map _).card % 2 = 1
    rw [Finset.card_map,← Set.ncard_eq_toFinset_card']
    exact Nat.odd_iff.mp odd
  have low := Finset.sum_le_sum lower
  have high := count_components O U S.toFinset (arcs es) unique exit_to
  rw [incoming_count es cubic] at high
  simp only [Finset.sum_const,smul_eq_mul] at low
  change ¬ S.ncard < K.oddComponents.ncard
  rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card']
  change ¬ S.toFinset.card < O.card
  omega

variable {G : Presentation m}

def edgeList (I : EdgeIncidence G) :=
  (List.finRange m).map fun e => (I.ends e 0,I.ends e 1)

theorem cubic_edgeList (I : EdgeIncidence G) : Cubic (edgeList I) := by
  have h := I.flags.map Prod.snd
  simpa [Cubic,edgeList,ends,List.map_flatMap,List.flatMap_map,starList] using h

private def key (I : EdgeIncidence G) (e : Fin m) := s(I.ends e 0,I.ends e 1)

private theorem at_vertex (I : EdgeIncidence G) (v : Fin G.stars.length) (e : Fin m) :
    e ∈ starList G.stars[v.val] ↔ v ∈ key I e := by
  have eq := I.flags.mem_iff (a := (e,v))
  simp [List.mem_flatMap,Prod.mk.injEq] at eq
  simpa [key,Sym2.mem_iff,exists_or,eq_comm] using eq.symm

theorem incident_ends (I : EdgeIncidence G) (v : Fin G.stars.length) (e : Fin m) :
    e ∈ starList G.stars[v.val] ↔ v = I.ends e 0 ∨ v = I.ends e 1 :=
  (at_vertex I v e).trans Sym2.mem_iff

private theorem support_label (I : EdgeIncidence G) {v w : Fin G.stars.length}
    (adj : (supportGraph (edgeList I)).Adj v w) : ∃ e, key I e = s(v,w) := by
  obtain ⟨p,hp,orient⟩ := List.mem_flatMap.mp adj.2
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
  refine ⟨e,?_⟩
  simp only [Prod.swap_prod_mk,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at orient
  rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact Sym2.eq_swap

/-- Lift a matching of the simple support to the labelled edges. One
representative is selected for each *unordered* matched vertex pair, so
parallel copies at the two ends always give the same chosen edge. -/
theorem lift_perfect (I : EdgeIncidence G) (M : (supportGraph (edgeList I)).Subgraph)
    (hm : M.IsPerfectMatching) : ∃ x, G.PerfectMatching x := by
  classical
  let rep (q : Set.range (key I)) := Classical.choose q.property
  have covered (q : Set.range (key I)) : key I (rep q) = q.val := Classical.choose_spec q.property
  let name (e : Fin m) : Set.range (key I) := ⟨key I e,e,rfl⟩
  let chosen (e : Fin m) := key I e ∈ M.edgeSet ∧ rep (name e) = e
  let x : BitVec m :=
    (BitVec.ofBoolListLE (List.ofFn fun e : Fin m => decide (chosen e))).cast (by simp)
  have bit (e : Fin m) : x.getLsbD e.val = decide (chosen e) := by
    simp only [x,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,dite_eq_left e.isLt,Option.getD_some]
  have exactly (v : Fin G.stars.length) : ∃! e, e ∈ starList G.stars[v.val] ∧ chosen e := by
    obtain ⟨w,hw,uniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm v
    obtain ⟨a,ha⟩ := support_label I (M.adj_sub hw)
    let q : Set.range (key I) := name a
    have eq : key I (rep q) = s(v,w) := (covered q).trans ha
    refine ⟨rep q,⟨(at_vertex I _ _).mpr (eq ▸ Sym2.mem_mk_left _ _),?_,?_⟩,?_⟩
    · exact eq ▸ (Subgraph.mem_edgeSet.mpr hw)
    · exact congrArg rep (Subtype.ext (covered q))
    · rintro b ⟨hb,hsel,hrep⟩
      obtain ⟨w',eq'⟩ := Sym2.mem_iff_exists.mp ((at_vertex I _ _).mp hb)
      obtain rfl := uniq w' (Subgraph.mem_edgeSet.mp (eq' ▸ hsel))
      exact hrep.symm.trans (congrArg rep (Subtype.ext (eq'.trans ha.symm)))
  refine ⟨x,?_⟩
  intro s hs
  obtain ⟨v,hv,rfl⟩ := List.mem_iff_getElem.mp hs
  let i : Fin G.stars.length := ⟨v,hv⟩
  let t := G.stars[v]
  have ds := I.distinct t (List.getElem_mem ..)
  apply (matching_at_star_iff ds).mpr
  obtain ⟨e,⟨he,mark⟩,unique⟩ := exactly i
  have ch (a : Fin m) (h : a ∈ starList t) : chosen a ↔ a = e :=
    ⟨fun ha => unique a ⟨h,ha⟩,fun eq => eq ▸ mark⟩
  change e ∈ [t.1,t.2.1,t.2.2] at he
  change degreeAt t x = 1
  have aa := ch t.1 (by simp [starList])
  have bb := ch t.2.1 (by simp [starList])
  have cc := ch t.2.2 (by simp [starList])
  obtain ⟨hab,hac,hbc⟩ := ds
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  simp only [degreeAt,bit,aa,bb,cc]
  rcases he with rfl | rfl | rfl <;>
    simp [hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc]

theorem exists_perfect (I : EdgeIncidence G) (hb : Bridgeless (edgeList I)) :
    ∃ x, G.PerfectMatching x := by
  obtain ⟨M,hm⟩ := support_perfect (edgeList I) (cubic_edgeList I) hb
  exact lift_perfect I M hm

theorem exists_factor (I : EdgeIncidence G) (hb : Bridgeless (edgeList I)) :
    ∃ x, G.Factor x := by
  obtain ⟨x,h⟩ := exists_perfect I hb
  exact ⟨~~~x,h⟩

theorem petersen_branch_functional (I : EdgeIncidence G) (hb : Bridgeless (edgeList I))
    (branch : PetersenBrickBranch G) : ∃ edges : List (Fin m),
      (∃ z : G.Cycle, parity edges z.val = true) ∧ ∀ x, G.Factor x → parity edges x = true := by
  obtain ⟨es,h⟩ := brick_branch_hyperplane branch
  obtain ⟨x,hx⟩ := exists_factor I hb
  exact ⟨es,⟨⟨x,hx.isCycle⟩,h x hx⟩,h⟩

end HomologicalSnark.BridgelessMatching
