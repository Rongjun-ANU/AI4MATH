import HomologicalSnark.TaitColouring

/-! Odd matching covers across both shores of a tight three-edge cut.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition
open Presentation

def incident (ss : List (Star m)) (e : Fin m) := ∃ s ∈ ss, touches s e

/-- Keep the parent's edge labels in both contractions. Bits outside the
retained stars are free and have no effect on the perfect-matching predicate.
The shared labels are exactly the three edges at the new vertex. -/
structure Split (G : Presentation m) where
  shore : Fin G.stars.length → Bool
  largeL : 2 ≤ ((List.finRange G.stars.length).filter shore).length
  largeR : 2 ≤ ((List.finRange G.stars.length).filter fun i => !shore i).length
  cut : Star m
  distinct : cut.1 ≠ cut.2.1 ∧ cut.1 ≠ cut.2.2 ∧ cut.2.1 ≠ cut.2.2
  cut_edges : ∀ e, crosses G shore e ↔ touches cut e
  tight : ∀ x, G.PerfectMatching x → degreeAt cut x = 1

namespace Split
variable {G : Presentation m} (D : Split G)

private def shoreStars (G : Presentation m) (p : Fin G.stars.length → Bool) :=
  ((List.finRange G.stars.length).filter p).map fun v => G.stars[v.val]

private theorem shore_incident (p : Fin G.stars.length → Bool) (e : Fin m) :
    incident (shoreStars G p) e ↔ ∃ v, p v = true ∧ touches G.stars[v.val] e := by
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
    exact ⟨v,(List.mem_filter.mp hv).2,h⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨_,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨List.mem_finRange _,hv⟩,rfl⟩,h⟩

def left := shoreStars G D.shore
def right := shoreStars G (fun v => !D.shore v)

theorem left_size : 2 ≤ D.left.length := by simpa [left,shoreStars] using D.largeL
theorem right_size : 2 ≤ D.right.length := by simpa [right,shoreStars] using D.largeR

theorem vertices : (D.left ++ D.right).Perm G.stars := by
  have restore : (List.finRange G.stars.length).map (fun v => G.stars[v.val]) = G.stars := by
    apply List.ext_getElem <;> simp
  apply List.Perm.trans _ (List.Perm.of_eq restore)
  simpa only [left,right,shoreStars,List.map_append] using
    (List.filter_append_perm D.shore (List.finRange G.stars.length)).map (fun v => G.stars[v.val])

theorem shared (e : Fin m) : incident D.left e ∧ incident D.right e ↔ touches D.cut e := by
  rw [left,right,shore_incident,shore_incident,← D.cut_edges]
  constructor
  · rintro ⟨⟨u,hu,eu⟩,v,hv,ev⟩
    exact ⟨u,v,by simpa [hu] using hv,eu,ev⟩
  · rintro ⟨u,v,ne,eu,ev⟩
    cases hu : D.shore u <;> cases hv : D.shore v <;> simp_all
    · exact ⟨⟨v,hv,ev⟩,u,hu,eu⟩
    · exact ⟨⟨u,hu,eu⟩,v,hv,ev⟩

def leftGraph : Presentation m := ⟨D.cut :: D.left⟩
def rightGraph : Presentation m := ⟨D.cut :: D.right⟩

theorem distinct_children (h : DistinctStars G) : DistinctStars D.leftGraph ∧ DistinctStars D.rightGraph := by
  constructor <;> intro s hs <;> rcases List.mem_cons.mp hs with rfl | inside
  · exact D.distinct
  · exact h s (D.vertices.mem_iff.mp (List.mem_append_left _ inside))
  · exact D.distinct
  · exact h s (D.vertices.mem_iff.mp (List.mem_append_right _ inside))

theorem restricts (x : BitVec m) (h : G.PerfectMatching x) :
    D.leftGraph.PerfectMatching x ∧ D.rightGraph.PerfectMatching x := by
  have atCut := factor_complement_of_degree_one _ _ D.distinct (D.tight _ h)
  constructor <;> intro s hs <;> rcases List.mem_cons.mp hs with rfl | hs
  · exact atCut
  · exact h _ (D.vertices.mem_iff.mp (List.mem_append_left _ hs))
  · exact atCut
  · exact h _ (D.vertices.mem_iff.mp (List.mem_append_right _ hs))

def port (s : Star m) (x : BitVec m) : Fin m :=
  if x.getLsbD s.1.val then s.1 else if x.getLsbD s.2.1.val then s.2.1 else s.2.2

theorem port_mem (s : Star m) (x : BitVec m) : touches s (port s x) := by
  unfold port
  split <;> first | exact Or.inl rfl | split <;> simp [touches]

theorem port_bit (x : BitVec m) (hx : degreeAt D.cut x = 1) (e : Fin m)
    (he : touches D.cut e) : x.getLsbD e.val = decide (port D.cut x = e) := by
  obtain ⟨hab,hac,hbc⟩ := D.distinct
  unfold degreeAt at hx
  rcases he with rfl | rfl | rfl <;>
    cases ha : x.getLsbD D.cut.1.val <;> cases hb : x.getLsbD D.cut.2.1.val <;>
      cases hc : x.getLsbD D.cut.2.2.val <;>
      simp_all [port,Ne.symm hab,Ne.symm hac,Ne.symm hbc]

noncomputable def merge (x y : BitVec m) : BitVec m := by
  classical
  exact (BitVec.ofBoolListLE (List.ofFn fun e : Fin m =>
    if incident D.left e then x.getLsbD e.val else y.getLsbD e.val)).cast (by simp)

theorem merge_bit (x y : BitVec m) (e : Fin m) :
    (D.merge x y).getLsbD e.val =
      @ite Bool (incident D.left e) (Classical.propDecidable _) (x.getLsbD e.val) (y.getLsbD e.val) := by
  simp only [merge,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left e.isLt,Option.getD_some]

theorem same_at_star (s : Star m) (x y : BitVec m)
    (h : ∀ e, touches s e → x.getLsbD e.val = y.getLsbD e.val) :
    (~~~x) &&& s.mask = (~~~y) &&& s.mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin m := ⟨j,hj⟩
  change ((~~~x) &&& s.mask).getLsbD i.val = ((~~~y) &&& s.mask).getLsbD i.val
  by_cases near : touches s i
  · simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,h _ near]
  · have ne (a : Fin m) (t : touches s a) : a.val ≠ i.val := fun eq => near (Fin.ext eq ▸ t)
    simp only [Star.mask,BitVec.getLsbD_and,BitVec.getLsbD_or,bitAt,
      decide_eq_false (ne s.1 (Or.inl rfl)),decide_eq_false (ne s.2.1 (Or.inr (Or.inl rfl))),
      decide_eq_false (ne s.2.2 (Or.inr (Or.inr rfl))),Bool.or_false,Bool.and_false]

theorem merge_perfect {x y : BitVec m} (hl : D.leftGraph.PerfectMatching x)
    (hr : D.rightGraph.PerfectMatching y) (agree : port D.cut x = port D.cut y) :
    G.PerfectMatching (D.merge x y) := by
  classical
  have hx := (matching_at_star_iff D.distinct).mp (hl _ List.mem_cons_self)
  have hy := (matching_at_star_iff D.distinct).mp (hr _ List.mem_cons_self)
  intro s hs
  rcases List.mem_append.mp (D.vertices.mem_iff.mpr hs) with l | r
  · rw [same_at_star s _ x (fun e he => by rw [merge_bit,ite_eq_left ⟨s,l,he⟩])]
    exact hl _ (List.mem_cons_of_mem _ l)
  · rw [same_at_star s _ y (fun e he => by
      rw [merge_bit]
      split
      next left =>
        have shared := (D.shared e).mp ⟨left,s,r,he⟩
        rw [D.port_bit _ hx _ shared,D.port_bit _ hy _ shared,agree]
      next => rfl)]
    exact hr _ (List.mem_cons_of_mem _ r)

private def parityOf (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x ^^ parityOf p xs

private theorem parity_count (p : α → Bool) (xs : List α) :
    parityOf p xs = decide ((xs.map (fun x => (p x).toNat)).sum % 2 = 1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [parityOf,List.map_cons,List.sum_cons,ih]
    cases h : p x
    · simp
    · simp only [Bool.true_xor,Bool.toNat_true,Bool.not_eq_eq_eq_not]
      by_cases ho : (xs.map (fun x => (p x).toNat)).sum % 2 = 1 <;> simp [ho] <;> omega

private theorem parity_true (xs : List α) :
    parityOf (fun _ => true) xs = decide (xs.length % 2 = 1) := by
  rw [parity_count]
  have eq : (xs.map (fun _ => 1)).sum = xs.length := by
    induction xs <;> simp_all [Nat.add_comm]
  simp only [Bool.toNat_true,eq]

private theorem parity_congr {p q : α → Bool} {xs : List α} (h : ∀ x ∈ xs, p x = q x) :
    parityOf p xs = parityOf q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [parityOf,h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem parity_xor (p q : α → Bool) (xs : List α) :
    parityOf (fun x => p x ^^ q x) xs = (parityOf p xs ^^ parityOf q xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [parityOf,ih]
    cases p x <;> cases q x <;> cases parityOf p xs <;> cases parityOf q xs <;> rfl

private theorem parity_false (xs : List α) : parityOf (fun _ => false) xs = false := by
  induction xs <;> simp_all [parityOf]

private theorem transpose (p : α → β → Bool) (xs : List α) (ys : List β) :
    parityOf (fun x => parityOf (p x) ys) xs =
      parityOf (fun y => parityOf (fun x => p x y) xs) ys := by
  induction xs with
  | nil => exact (parity_false ys).symm
  | cons x xs ih => simp only [parityOf,ih,parity_xor]

private theorem parity_append (p : α → Bool) (xs ys : List α) :
    parityOf p (xs ++ ys) = (parityOf p xs ^^ parityOf p ys) := by
  induction xs <;> simp_all [parityOf]

private theorem parity_pairs (p : γ → Bool) (keep : α → β → Bool) (join : α → β → γ)
    (xs : List α) (ys : List β) :
    parityOf p (xs.flatMap fun x => (ys.filter (keep x)).map (join x)) =
      parityOf (fun x => parityOf (fun y => keep x y && p (join x y)) ys) xs := by
  have row (x : α) : parityOf p ((ys.filter (keep x)).map (join x)) =
      parityOf (fun y => keep x y && p (join x y)) ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih => cases h : keep x y <;> simp [parityOf,h,ih]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,parity_append,row,ih,parityOf]

private theorem fibre {xs : List (BitVec m)} (perfect : ∀ x ∈ xs, degreeAt D.cut x = 1)
    (odd : ∀ e : Fin m, multiplicity xs e % 2 = 1) (e : Fin m) (he : touches D.cut e) :
    parityOf (fun x => decide (port D.cut x = e)) xs = true := by
  rw [parity_congr (q := fun x : BitVec m => x.getLsbD e.val)
    (fun x hx => (D.port_bit _ (perfect _ hx) _ he).symm),parity_count]
  exact decide_eq_true (odd e)

/-- Take all pairs which use the same cut edge. For a fixed matching, the
number of partners is odd because it is the multiplicity of that cut edge. -/
theorem odd_cover_iff : OddMatchingCover G ↔ OddMatchingCover D.leftGraph ∧ OddMatchingCover D.rightGraph := by
  classical
  constructor
  · rintro ⟨xs,hp,hlen,hm⟩
    exact ⟨⟨xs,fun x hx => (D.restricts _ (hp _ hx)).1,hlen,hm⟩,
      ⟨xs,fun x hx => (D.restricts _ (hp _ hx)).2,hlen,hm⟩⟩
  rintro ⟨⟨xs,hx,lx,ox⟩,⟨ys,hy,_,oy⟩⟩
  let keep (x y : BitVec m) := decide (port D.cut x = port D.cut y)
  let zs := xs.flatMap fun x => (ys.filter (keep x)).map (D.merge x)
  have leftFibre (y : BitVec m) : parityOf (fun x => keep x y) xs = true :=
    D.fibre (fun x h => (matching_at_star_iff D.distinct).mp (hx _ h _ List.mem_cons_self))
      ox _ (port_mem _ y)
  have rightFibre (x : BitVec m) : parityOf (keep x) ys = true := by
    unfold keep
    rw [parity_congr (q := fun y : BitVec m => decide (port D.cut y = port D.cut x))
      (fun _ _ => decide_eq_decide.mpr eq_comm)]
    exact D.fibre (fun y h => (matching_at_star_iff D.distinct).mp (hy _ h _ List.mem_cons_self))
      oy _ (port_mem _ x)
  refine ⟨zs,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hxm,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hym,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hym,agree⟩ := List.mem_filter.mp hym
    exact D.merge_perfect (hx _ hxm) (hy _ hym) (of_decide_eq_true agree)
  · apply of_decide_eq_true
    rw [← parity_true]
    dsimp only [zs]
    rw [parity_pairs]
    simpa [rightFibre,parity_true] using lx
  · intro e
    apply of_decide_eq_true
    change decide (((zs.map fun z => (z.getLsbD e.val).toNat).sum) % 2 = 1) = true
    rw [← parity_count]
    dsimp only [zs]
    rw [parity_pairs]
    by_cases he : incident D.left e
    · simp only [merge_bit,ite_eq_left he]
      have row (x : BitVec m) : parityOf (fun y => keep x y && x.getLsbD e.val) ys = x.getLsbD e.val := by
        cases h : x.getLsbD e.val <;> simp [parity_false,rightFibre]
      simp only [row,parity_count]
      exact decide_eq_true (ox e)
    · simp only [merge_bit,ite_eq_right he]
      rw [transpose]
      have row (y : BitVec m) : parityOf (fun x => keep x y && y.getLsbD e.val) xs = y.getLsbD e.val := by
        cases h : y.getLsbD e.val <;> simp [parity_false,leftFibre]
      simp only [row,parity_count]
      exact decide_eq_true (oy e)

end Split

/-- A full decomposition at tight three-edge cuts. A leaf has no such split. -/
inductive Tree : Presentation m → Type
  | leaf {G} (terminal : ¬ Nonempty (Split G)) : Tree G
  | branch {G} (D : Split G) : Tree D.leftGraph → Tree D.rightGraph → Tree G

private theorem smaller {G : Presentation m} (d : Split G) :
    d.leftGraph.stars.length < G.stars.length ∧ d.rightGraph.stars.length < G.stars.length := by
  have size := d.vertices.length_eq
  have hl := d.left_size
  have hr := d.right_size
  simp only [List.length_append] at size
  change d.left.length + 1 < G.stars.length ∧ d.right.length + 1 < G.stars.length
  omega

noncomputable def decompose (G : Presentation m) : Tree G := by
  classical
  by_cases h : Nonempty (Split G)
  · let d := Classical.choice h
    exact .branch d (decompose d.leftGraph) (decompose d.rightGraph)
  · exact .leaf h
termination_by G.stars.length
decreasing_by
  · exact (smaller _).1
  · exact (smaller _).2

def AllLeaves (P : Presentation m → Prop) : {G : Presentation m} → Tree G → Prop
  | G, .leaf _ => P G
  | _, .branch _ l r => AllLeaves P l ∧ AllLeaves P r

theorem odd_cover_iff_all_leaves {G : Presentation m} (t : Tree G) :
    OddMatchingCover G ↔ AllLeaves OddMatchingCover t := by
  induction t with
  | leaf => exact Iff.rfl
  | branch D _ _ ihl ihr => exact D.odd_cover_iff.trans (and_congr ihl ihr)

/-- Vertex stars of a Petersen component in the edge labels of the root. -/
def IsPetersen (G : Presentation m) := ∃ edge : Fin 15 → Fin m,
  (∀ a b, edge a = edge b → a = b) ∧
    (petersen.stars.map (fun s => (starList (mapStar edge s)).mergeSort)).Perm
      (G.stars.map (fun s => (starList s).mergeSort))

def SomeLeaf (P : Presentation m → Prop) : {G : Presentation m} → Tree G → Prop
  | G, .leaf _ => P G
  | _, .branch _ l r => SomeLeaf P l ∨ SomeLeaf P r

theorem petersen_leaf_restriction {G : Presentation m} (t : Tree G) (found : SomeLeaf IsPetersen t) :
    ∃ edge : Fin 15 → Fin m, MatchingRestriction G petersen edge := by
  induction t with
  | leaf =>
    obtain ⟨e,inj,stars⟩ := found
    exact ⟨e,labelled_matching_restriction e inj stars (by unfold starList petersen; decide)⟩
  | branch D _ _ ihl ihr =>
    rcases found with l | r
    · obtain ⟨e,h⟩ := ihl l
      exact ⟨e,fun x hx => h x (D.restricts x hx).1⟩
    · obtain ⟨e,h⟩ := ihr r
      exact ⟨e,fun x hx => h x (D.restricts x hx).2⟩

theorem rank_one_of_petersen_leaf {G : Presentation m} (t : Tree G) (found : SomeLeaf IsPetersen t) :
    G.HasRank 1 := by
  obtain ⟨e,h⟩ := petersen_leaf_restriction t found
  exact petersen_restriction_rank_one e h

theorem missing_cover_iff_leaf {G : Presentation m} (t : Tree G) :
    ¬ OddMatchingCover G ↔ SomeLeaf (fun H => ¬ OddMatchingCover H) t := by
  classical
  induction t with
  | leaf => exact Iff.rfl
  | branch D _ _ ihl ihr =>
    change ¬ OddMatchingCover _ ↔ _ ∨ _
    rw [D.odd_cover_iff,← ihl,← ihr]
    by_cases hl : OddMatchingCover D.leftGraph <;> simp [hl]

end HomologicalSnark.CutDecomposition
