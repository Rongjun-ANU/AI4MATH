import HomologicalSnark.ConnectedLeaves
import Mathlib.Algebra.BigOperators.Ring.List

/-! Integer matching-lattice gluing across tight cubic cuts.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition
open Presentation

private abbrev Term (m : Nat) := ℤ × BitVec m
private def total (xs : List α) (f : α → ℤ) := (xs.map f).sum

private theorem coord_total (xs : List (Term m)) (e : Fin m) :
    edgeWeight e xs = total xs (fun x => if x.2.getLsbD e.val then x.1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [edgeWeight,total] at ih ⊢; exact ih

private theorem interchange (xs : List α) (ys : List β) (f : α → β → ℤ) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,List.sum_map_add] at ih ⊢; exact ih

private theorem total_pairs (xs : List α) (ys : List β) (p : α → β → Bool)
    (join : α → β → γ) (f : γ → ℤ) :
    total (xs.flatMap (fun x => (ys.filter (p x)).map (join x))) f =
      total xs (fun x => total ys (fun y => if p x y then f (join x y) else 0)) := by
  have row (x : α) : total ((ys.filter (p x)).map (join x)) f =
      total ys (fun y => if p x y then f (join x y) else 0) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => cases h : p x y <;> simp [h,total] at ih ⊢ <;> exact ih
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
    exact congrArg₂ (· + ·) (row x) ih

private theorem scale (ys : List (Term m)) (p : Term m → Bool) (a : ℤ) :
    total ys (fun y => if p y then a*y.1 else 0) =
      a * total ys (fun y => if p y then y.1 else 0) := by
  simp only [total,← List.sum_map_mul_left,mul_ite,mul_zero]

namespace Split
variable {G : Presentation m} (D : Split G)

private theorem port_weight (xs : List (Term m)) (perfect : ∀ x ∈ xs, degreeAt D.cut x.2 = 1)
    (one : ∀ e, edgeWeight e xs = 1) (e : Fin m) (he : touches D.cut e) :
    total xs (fun x => if port D.cut x.2 = e then x.1 else 0) = 1 := by
  rw [← one e,coord_total,total,total]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [D.port_bit x.2 (perfect x hx) e he]
  simp

/-- Give a compatible pair the product of its two integer coefficients.
On each of the three cut edges the coefficients in either shore sum to one.
The product therefore preserves both shore marginals, including negative weights. -/
theorem lattice_one_iff : G.MatchingLatticeOne ↔
    D.leftGraph.MatchingLatticeOne ∧ D.rightGraph.MatchingLatticeOne := by
  classical
  constructor
  · rintro ⟨xs,perfect,one⟩
    exact ⟨⟨xs,fun x hx => (D.restricts x.2 (perfect x hx)).1,one⟩,
      ⟨xs,fun x hx => (D.restricts x.2 (perfect x hx)).2,one⟩⟩
  rintro ⟨⟨xs,hx,ox⟩,⟨ys,hy,oy⟩⟩
  let keep (x y : Term m) := decide (port D.cut x.2 = port D.cut y.2)
  let join (x y : Term m) : Term m := (x.1*y.1,D.merge x.2 y.2)
  let pairs := xs.flatMap fun x => (ys.filter (keep x)).map (join x)
  have leftFibre (y : Term m) : total xs (fun x => if keep x y then x.1 else 0) = 1 := by
    simpa only [keep,decide_eq_true_eq] using D.port_weight xs
      (fun x h => (matching_at_star_iff D.distinct).mp (hx x h _ List.mem_cons_self)) ox _ (port_mem _ y.2)
  have rightFibre (x : Term m) : total ys (fun y => if keep x y then y.1 else 0) = 1 := by
    simpa only [keep,decide_eq_true_eq,eq_comm (a := port D.cut x.2)] using D.port_weight ys
      (fun y h => (matching_at_star_iff D.distinct).mp (hy y h _ List.mem_cons_self)) oy _ (port_mem _ x.2)
  refine ⟨pairs,?_,fun e => ?_⟩
  · intro t ht
    obtain ⟨x,hx',ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp ht
    obtain ⟨hy',agree⟩ := List.mem_filter.mp hy'
    exact D.merge_perfect (hx x hx') (hy y hy') (of_decide_eq_true agree)
  · dsimp only [pairs]
    rw [coord_total,total_pairs]
    by_cases active : incident D.left e
    · simp only [join,D.merge_bit,ite_eq_left active]
      have row (x : Term m) : total ys (fun y => if keep x y then
          (if x.2.getLsbD e.val then x.1*y.1 else 0) else 0) =
          if x.2.getLsbD e.val then x.1 else 0 := by
        cases x.2.getLsbD e.val
        · simp [total]
        · simp only [ite_true,scale,rightFibre,mul_one]
      simp only [row]
      exact (coord_total xs e).symm.trans (ox e)
    · simp only [join,D.merge_bit,ite_eq_right active]
      rw [interchange]
      have row (y : Term m) : total xs (fun x => if keep x y then
          (if y.2.getLsbD e.val then x.1*y.1 else 0) else 0) =
          if y.2.getLsbD e.val then y.1 else 0 := by
        cases y.2.getLsbD e.val
        · simp [total]
        · simp only [ite_true,mul_comm _ y.1,scale,leftFibre,mul_one]
      simp only [row]
      exact (coord_total ys e).symm.trans (oy e)

end Split

private noncomputable def setInactive (G : Presentation m) (x : BitVec m) (b : Bool) : BitVec m := by
  classical
  exact BipartiteCovers.bits (Finset.univ.filter fun e =>
    (if incident G.stars e then x.getLsbD e.val else b) = true)

private theorem inactive_bit (G : Presentation m) (x : BitVec m) (b : Bool) (e : Fin m) :
    (setInactive G x b).getLsbD e.val =
      @ite Bool (incident G.stars e) (Classical.propDecidable _) (x.getLsbD e.val) b := by
  classical
  unfold setInactive
  rw [BipartiteCovers.bits_at]
  by_cases he : incident G.stars e <;> simp [he]

/-- An integer certificate on retained edges extends to the common ambient labels
of a contraction. The two extra signed copies of a matching cancel on the graph. -/
theorem lattice_one_of_active {G : Presentation m} {p : BitVec m} (hp : G.PerfectMatching p)
    (xs : List (ℤ × BitVec m)) (valid : ∀ t ∈ xs, G.PerfectMatching t.2)
    (one : ∀ e, incident G.stars e → edgeWeight e xs = 1) : G.MatchingLatticeOne := by
  classical
  have keep {x} (hx : G.PerfectMatching x) (b) : G.PerfectMatching (setInactive G x b) := by
    intro s hs
    rw [Split.same_at_star s _ x (fun e he => (inactive_bit G x b e).trans (ite_eq_left ⟨s,hs,he⟩))]
    exact hx s hs
  let trim (t : ℤ × BitVec m) := (t.1,setInactive G t.2 false)
  have project (ys : List (ℤ × BitVec m)) (e : Fin m) :
      edgeWeight e (ys.map trim) = if incident G.stars e then edgeWeight e ys else 0 := by
    induction ys with
    | nil => simp [edgeWeight]
    | cons t ys ih =>
      simp only [List.map_cons,trim,edgeWeight,inactive_bit,ih]
      by_cases he : incident G.stars e <;> simp [he]
  refine ⟨(1,setInactive G p true) :: (-1,setInactive G p false) :: xs.map trim,?_,fun e => ?_⟩
  · simp only [List.forall_mem_cons,List.forall_mem_map]
    exact ⟨keep hp _,keep hp _,fun t h => keep (valid t h) _⟩
  · simp only [edgeWeight,inactive_bit,project]
    by_cases he : incident G.stars e
    · cases p.getLsbD e.val <;> simp [he,one e he]
    · simp [he]

theorem lattice_one_of_bipartition {G : Presentation m} (P : BipartiteCovers.Bipartition G l r) :
    G.MatchingLatticeOne := by
  obtain ⟨a,b,c,ha,hb,hc,once⟩ := BipartiteCovers.three_matchings P
  refine ⟨[(1,a),(1,b),(1,c)],by simp [ha,hb,hc],fun e => ?_⟩
  have h := once e
  clear once
  simp only [multiplicity,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  simp only [edgeWeight]
  cases h₁ : a.getLsbD e.val <;> cases h₂ : b.getLsbD e.val <;> cases h₃ : c.getLsbD e.val <;>
    simp_all

private def signedCount (a b c d : Bool) : ℤ :=
  (if a then 1 else 0) + ((if b then 1 else 0) + ((if c then 1 else 0) +
    ((if d then 1 else 0) + (if !(a ^^ b ^^ c ^^ d) then -1 else 0))))

private theorem covered_counts (a b c d : Bool × Bool × Bool) :
    let one := fun (x : Bool × Bool × Bool) => x.1.toNat + x.2.1.toNat + x.2.2.toNat = 1
    one a → one b → one c → one d →
    (a.1 || b.1 || c.1 || d.1) = true → (a.2.1 || b.2.1 || c.2.1 || d.2.1) = true →
    (a.2.2 || b.2.2 || c.2.2 || d.2.2) = true →
    signedCount a.1 b.1 c.1 d.1 = 1 ∧ signedCount a.2.1 b.2.1 c.2.1 d.2.1 = 1 ∧
      signedCount a.2.2 b.2.2 c.2.2 d.2.2 = 1 := by
  obtain ⟨a₀,a₁,a₂⟩ := a
  obtain ⟨b₀,b₁,b₂⟩ := b
  obtain ⟨c₀,c₁,c₂⟩ := c
  obtain ⟨d₀,d₁,d₂⟩ := d
  decide +revert +kernel

/-- Subtract the twice-covered matching from the four matching vectors. -/
theorem lattice_one_of_four {G : Presentation m} (dist : DistinctStars G) (four : FourCover G) :
    G.MatchingLatticeOne := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,cov⟩ := four
  let w := ~~~(a ^^^ b ^^^ c ^^^ d)
  have hw : G.PerfectMatching w := fifth_matching dist ha hb hc hd cov
  apply lattice_one_of_active ha [(1,a),(1,b),(1,c),(1,d),(-1,w)] (by simp [ha,hb,hc,hd,hw])
  rintro e ⟨s,hs,hit⟩
  let row (x : BitVec m) := (x.getLsbD s.1.val,x.getLsbD s.2.1.val,x.getLsbD s.2.2.val)
  have atStar {x} (hx : G.PerfectMatching x) := (matching_at_star_iff (dist s hs)).mp (hx s hs)
  have counts := covered_counts (row a) (row b) (row c) (row d) (atStar ha) (atStar hb) (atStar hc)
    (atStar hd) (cov s.1) (cov s.2.1) (cov s.2.2)
  rcases hit with rfl|rfl|rfl
  · simpa [edgeWeight,w,BitVec.getLsbD_xor,signedCount,row] using counts.1
  · simpa [edgeWeight,w,BitVec.getLsbD_xor,signedCount,row] using counts.2.1
  · simpa [edgeWeight,w,BitVec.getLsbD_xor,signedCount,row] using counts.2.2

theorem lattice_one_iff_all_leaves {G : Presentation m} (t : Tree G) :
    G.MatchingLatticeOne ↔ AllLeaves Presentation.MatchingLatticeOne t := by
  induction t with
  | leaf => rfl
  | branch d _ _ l r => exact d.lattice_one_iff.trans (and_congr l r)

open BridgelessMatching in
theorem lattice_one_excludes_petersen {G : Presentation m} (I : EdgeIncidence G)
    (conn : (supportGraph (edgeList I)).Connected) (t : Tree G) (one : G.MatchingLatticeOne) :
    ¬ SomeLeaf IsPetersen t := by
  obtain ⟨v⟩ := conn.nonempty
  let s := G.stars[v.val]
  have hs : s ∈ G.stars := List.getElem_mem v.isLt
  obtain ⟨ab,ac,bc⟩ := I.distinct s hs
  have vertex : G.HasCubicVertex := ⟨s.1,s.2.1,s.2.2,hs,
    fun h => ab (Fin.ext h),fun h => ac (Fin.ext h),fun h => bc (Fin.ext h)⟩
  have odd := (odd_sum_iff_odd_matching_cover G).mp (matching_lattice_odd_zero_sum vertex one)
  exact fun found => (rank_one_iff_no_odd_matching_cover G).mp (rank_one_of_petersen_leaf t found) odd

open BridgelessMatching in
/-- The only integer-lattice input needed for Theorem 2.3 is unit-vector
membership on each non-Petersen terminal component. -/
theorem lattice_one_iff_petersen_free_of_terminal {G : Presentation m} (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected) (t : Tree G)
    (terminal : ∀ H : Presentation m, TerminalComponent H → ¬ IsPetersen H → H.MatchingLatticeOne) :
    G.MatchingLatticeOne ↔ ¬ SomeLeaf IsPetersen t := by
  refine ⟨lattice_one_excludes_petersen I conn t,fun free => (lattice_one_iff_all_leaves t).mpr ?_⟩
  have go {H : Presentation m} (tree : Tree H) : AllLeaves TerminalComponent tree →
      (¬ SomeLeaf IsPetersen tree) → AllLeaves Presentation.MatchingLatticeOne tree := by
    induction tree with
    | leaf => exact terminal _
    | branch _ _ _ left right =>
      exact fun h no => ⟨left h.1 (fun p => no (.inl p)),right h.2 (fun p => no (.inr p))⟩
  exact go t (connected_matching_covered_leaves I hb conn t) free

end HomologicalSnark.CutDecomposition
