import HomologicalSnark.MatchingCover

/-! The binary hyperplane criterion for arbitrary cubic presentations.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark
open Presentation

def OddFactorSum (G : Presentation m) :=
  ∃ xs : List (BitVec m), (∀ x ∈ xs, G.Factor x) ∧ xs.length % 2 = 1 ∧ cycleListSum xs = 0

/-- The graph of a linear functional on a subspace, given as a relation. Excluding
(0,true) ensures uniqueness of the assigned bit. -/
private structure PartialForm (m : Nat) where
  holds : BitVec m → Bool → Prop
  zero : holds 0 false
  add : ∀ {x y a b}, holds x a → holds y b → holds (x ^^^ y) (a ^^ b)
  consistent : ¬ holds 0 true

private theorem PartialForm.unique (R : PartialForm m) {x a b} (h : R.holds x a) (k : R.holds x b) :
    a = b := by
  have sum := R.add h k
  cases a <;> cases b <;> first | rfl | exact False.elim (R.consistent (by simpa using sum))

private theorem extend_one (R : PartialForm m) (x : BitVec m) :
    ∃ S : PartialForm m, (∀ z b, R.holds z b → S.holds z b) ∧ ∃ b, S.holds x b := by
  classical
  by_cases assigned : ∃ b, R.holds x b
  · exact ⟨R,fun _ _ h => h,assigned⟩
  let S : PartialForm m := {
    holds := fun z b => R.holds z b ∨ R.holds (x ^^^ z) b
    zero := .inl R.zero
    add := by
      rintro p q a b (hp|hp) (hq|hq)
      · exact .inl (R.add hp hq)
      · have e : p ^^^ (x ^^^ q) = x ^^^ (p ^^^ q) := by ac_rfl
        exact .inr (e ▸ R.add hp hq)
      · exact .inr (BitVec.xor_assoc x p q ▸ R.add hp hq)
      · have e : (x ^^^ p) ^^^ (x ^^^ q) = p ^^^ q := by
          calc _ = (x ^^^ x) ^^^ (p ^^^ q) := by ac_rfl
               _ = _ := by simp
        exact .inl (e ▸ R.add hp hq)
    consistent := by
      rintro (h|h)
      · exact R.consistent h
      · exact assigned ⟨true,by simpa using h⟩ }
  exact ⟨S,fun _ _ h => .inl h,false,.inr (by simpa using R.zero)⟩

private theorem extend_list (R : PartialForm m) (xs : List (BitVec m)) :
    ∃ S : PartialForm m, (∀ z b, R.holds z b → S.holds z b) ∧ ∀ z ∈ xs, ∃ b, S.holds z b := by
  induction xs generalizing R with
  | nil => exact ⟨R,fun _ _ h => h,by simp⟩
  | cons x xs ih =>
    obtain ⟨T,embed,bit,hbit⟩ := extend_one R x
    obtain ⟨S,embed',total⟩ := ih T
    exact ⟨S,fun z b h => embed' z b (embed z b h),
      List.forall_mem_cons.mpr ⟨⟨bit,embed' _ _ hbit⟩,total⟩⟩

private theorem sum_append (xs ys : List (BitVec m)) :
    cycleListSum (xs ++ ys) = cycleListSum xs ^^^ cycleListSum ys := by
  induction xs with
  | nil => simp [cycleListSum]
  | cons x xs ih => simp only [List.cons_append,cycleListSum,ih,BitVec.xor_assoc]

private def oddLength (xs : List α) := decide (xs.length % 2 = 1)

private theorem append_parity (xs ys : List α) : oddLength (xs ++ ys) = (oddLength xs ^^ oddLength ys) := by
  unfold oddLength
  rw [List.length_append]
  by_cases x : xs.length % 2 = 1 <;> by_cases y : ys.length % 2 = 1 <;>
    simp [x,y] <;> omega

private def factorForm (G : Presentation m) (consistent : ¬ OddFactorSum G) : PartialForm m where
  holds x b := ∃ xs : List (BitVec m), (∀ y ∈ xs, G.Factor y) ∧ cycleListSum xs = x ∧ oddLength xs = b
  zero := ⟨[],by simp,rfl,rfl⟩
  add := by
    rintro x y a b ⟨xs,hx,rfl,rfl⟩ ⟨ys,hy,rfl,rfl⟩
    exact ⟨xs++ys,List.forall_mem_append.mpr ⟨hx,hy⟩,sum_append _ _,append_parity _ _⟩
  consistent := by
    rintro ⟨xs,h,sum,odd⟩
    exact consistent ⟨xs,h,of_decide_eq_true odd,sum⟩

/-- Every actual factor receives the value one precisely when there is no odd
dependence. The functional is defined on the whole cycle space. -/
theorem factor_form_iff_no_odd_sum (G : Presentation m) :
    (∃ L : G.CycleMap 1, ∀ x, G.Factor x → L.read x = 1) ↔ ¬ OddFactorSum G := by
  constructor
  · rintro ⟨L,one⟩ ⟨xs,hx,odd,zero⟩
    apply odd_zero_sum_no_low_rank xs hx odd zero (by decide) (by decide) L
    intro a b c ha hb hc
    rw [one _ ha,one _ hb,one _ hc]; decide
  · intro h
    classical
    obtain ⟨S,contains,total⟩ := extend_list (factorForm G h) (vectors m)
    let ell (x : BitVec m) := (total x (mem_vectors x)).choose
    have val (x : BitVec m) : S.holds x (ell x) := (total x (mem_vectors x)).choose_spec
    let L : G.CycleMap 1 := {
      eval := fun z => BitVec.ofBool (ell z.val)
      add := fun a b => by
        change BitVec.ofBool (ell (a.val ^^^ b.val)) = _
        rw [S.unique (val _) (S.add (val a.val) (val b.val)),BitVec.ofBool_xor_ofBool] }
    refine ⟨L,fun x hx => ?_⟩
    have generator : (factorForm G h).holds x true :=
      ⟨[x],by simpa using hx,by simp [cycleListSum],rfl⟩
    have one := S.unique (val x) (contains x true generator)
    simp only [CycleMap.read,dite_eq_left hx.isCycle,L,one]; rfl

/-- In the presence of a two-factor, the value-one level set in the preceding
criterion is a genuine affine hyperplane avoiding the zero cycle. -/
theorem hyperplane_iff_no_odd_sum (G : Presentation m) (nonempty : ∃ x, G.Factor x) :
    (∃ L : G.CycleMap 1, (∃ z : G.Cycle, L.eval z = 1) ∧ ∀ x, G.Factor x → L.read x = 1) ↔
      ¬ OddFactorSum G := by
  constructor
  · rintro ⟨L,_,one⟩; exact (factor_form_iff_no_odd_sum G).mp ⟨L,one⟩
  · intro h
    obtain ⟨L,one⟩ := (factor_form_iff_no_odd_sum G).mpr h
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨L,⟨⟨x,hx.isCycle⟩,by simpa only [CycleMap.read,dite_eq_left hx.isCycle] using one x hx⟩,one⟩

/-- An odd number of perfect matchings covering each edge an odd number of times. -/
def OddMatchingCover (G : Presentation m) :=
  ∃ ms : List (BitVec m), (∀ x ∈ ms, G.PerfectMatching x) ∧ ms.length % 2 = 1 ∧
    ∀ e : Fin m, multiplicity ms e % 2 = 1

private theorem sum_bit (xs : List (BitVec m)) (e : Fin m) :
    (cycleListSum xs).getLsbD e.val = decide (multiplicity xs e % 2 = 1) := by
  induction xs with
  | nil => simp [cycleListSum,multiplicity]
  | cons x xs ih =>
    have mult : multiplicity (x::xs) e = (x.getLsbD e.val).toNat + multiplicity xs e := by
      simp only [multiplicity,List.map_cons,List.sum_cons]
    rw [cycleListSum,BitVec.getLsbD_xor,ih,mult]
    cases bit : x.getLsbD e.val <;> by_cases odd : multiplicity xs e % 2 = 1 <;> simp [odd] <;> omega

theorem odd_edges_iff (xs : List (BitVec m)) :
    (∀ e : Fin m, multiplicity xs e % 2 = 1) ↔ cycleListSum xs = BitVec.allOnes m := by
  constructor
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact (sum_bit xs ⟨i,hi⟩).trans (by simp [all,hi])
  · intro sum e
    have bit := sum_bit xs e
    rw [sum,BitVec.getLsbD_allOnes,decide_eq_true e.isLt] at bit
    exact of_decide_eq_true bit.symm

theorem odd_sum_iff_odd_matching_cover (G : Presentation m) : OddFactorSum G ↔ OddMatchingCover G := by
  constructor
  · rintro ⟨xs,factors,odd,sum⟩
    refine ⟨xs.map (fun x => ~~~x),?_,by simpa using odd,(odd_edges_iff _).mpr ?_⟩
    · rintro _ hx
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hx
      simpa only [PerfectMatching,BitVec.not_not] using factors x mem
    · rw [cycleListSum_complements,ite_eq_right (show xs.length % 2 ≠ 0 by omega),sum]
      exact BitVec.not_zero
  · rintro ⟨ms,matchings,odd,edges⟩
    refine ⟨ms.map (fun x => ~~~x),?_,by simpa using odd,?_⟩
    · rintro _ hx
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hx
      exact matchings x mem
    · rw [cycleListSum_complements,ite_eq_right (show ms.length % 2 ≠ 0 by omega),(odd_edges_iff _).mp edges]
      exact BitVec.not_allOnes

theorem hyperplane_iff_no_odd_matching_cover (G : Presentation m) (nonempty : ∃ x, G.Factor x) :
    (∃ L : G.CycleMap 1, (∃ z : G.Cycle, L.eval z = 1) ∧ ∀ x, G.Factor x → L.read x = 1) ↔
      ¬ OddMatchingCover G := by
  rw [hyperplane_iff_no_odd_sum G nonempty,odd_sum_iff_odd_matching_cover]

theorem odd_cover_no_low_rank {G : Presentation m} (cover : OddMatchingCover G)
    (L : G.CycleMap r) (small : r ≤ 3) : ¬ L.SumFreeImage := by
  obtain ⟨xs,fac,odd,zero⟩ := (odd_sum_iff_odd_matching_cover G).mpr cover
  cases r with
  | zero =>
    cases xs with
    | nil => simp at odd
    | cons f fs =>
      intro sf
      have hf := fac f (List.mem_cons_self)
      exact sf f f f hf hf hf BitVec.of_length_zero
  | succ r => exact odd_zero_sum_no_low_rank xs fac odd zero (by omega) small L

theorem rank_one_iff_no_odd_matching_cover (G : Presentation m) :
    G.HasRank 1 ↔ ¬ OddMatchingCover G := by
  constructor
  · intro rank cover
    obtain ⟨L,sf⟩ := rank.2.1
    exact odd_cover_no_low_rank cover L (by decide) sf
  · intro no
    obtain ⟨L,one⟩ := (factor_form_iff_no_odd_sum G).mpr
      (fun h => no ((odd_sum_iff_odd_matching_cover G).mp h))
    refine ⟨by decide,⟨L,?_⟩,fun _ pos _ => pos⟩
    intro a b c ha hb hc
    rw [one _ ha,one _ hb,one _ hc]; decide

/-- The algebraic conclusion applies to any class map whose values have injective
binary coordinates in which it is additive, including target dimension zero. -/
theorem odd_cover_class_relation {G : Presentation m} (cover : OddMatchingCover G)
    (small : r ≤ 3) {H : Type} (φ : G.Cycle → H) (coord : H → BitVec r)
    (inj : ∀ a b, coord a = coord b → a = b)
    (add : ∀ a b, coord (φ (cycleSum a b)) = coord (φ a) ^^^ coord (φ b)) :
    ∃ a b c : G.Cycle, G.Factor a.val ∧ G.Factor b.val ∧ G.Factor c.val ∧ φ (cycleSum a b) = φ c := by
  classical
  let L : G.CycleMap r := ⟨fun a => coord (φ a),add⟩
  apply Classical.byContradiction
  intro no
  apply odd_cover_no_low_rank cover L small
  intro x y z hx hy hz zero
  let a : G.Cycle := ⟨x,hx.isCycle⟩
  let b : G.Cycle := ⟨y,hy.isCycle⟩
  let c : G.Cycle := ⟨z,hz.isCycle⟩
  apply no
  refine ⟨a,b,c,hx,hy,hz,inj _ _ ?_⟩
  rw [add]
  apply BitVec.xor_eq_zero_iff.mp
  rw [show (0#r) = (0 : BitVec r) from BitVec.eq_of_toNat_eq (by simp)]
  simpa only [L,CycleMap.read,dite_eq_left hx.isCycle,dite_eq_left hy.isCycle,
    dite_eq_left hz.isCycle,a,b,c] using zero

end HomologicalSnark
