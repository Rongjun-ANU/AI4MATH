import HomologicalSnark.FactorHyperplane
import HomologicalSnark.Certificates

/-! Constructing parity covers by binary elimination with matching indices as
coefficients. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.OddCoverSearch
open Presentation

private def selected (cols : Fin n → α) (c : BitVec n) :=
  ((List.finRange n).filter (fun i => c.getLsbD i.val)).map cols

private def combine (cols : Fin n → BitVec w) (c : BitVec n) := cycleListSum (selected cols c)

private theorem xor_swap (a b c : BitVec w) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by ac_rfl

private theorem xor_remove (a b : BitVec w) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

private theorem combine_zero (cols : Fin n → BitVec w) : combine cols 0 = 0 := by
  have h : (List.finRange n).filter (fun i => (0 : BitVec n).getLsbD i.val) = [] :=
    List.filter_eq_nil_iff.mpr (by simp)
  rw [combine,selected,h]; rfl

private theorem combine_single (cols : Fin n → BitVec w) (i : Fin n) :
    combine cols (BitVec.twoPow n i.val) = cols i := by
  have f : (fun j : Fin n => (BitVec.twoPow n i.val).getLsbD j.val) = (fun j => decide (j = i)) := by
    funext j
    simp [Fin.ext_iff,eq_comm]
  rw [combine,selected,f,List.filter_eq,
    List.nodup_iff_count_of_mem.mp (List.nodup_finRange _) i (List.mem_finRange _)]
  simp [cycleListSum]

private theorem combine_xor (cols : Fin n → BitVec w) (a b : BitVec n) :
    combine cols (a ^^^ b) = combine cols a ^^^ combine cols b := by
  unfold combine selected
  induction List.finRange n with
  | nil => simp [cycleListSum]
  | cons i rest ih =>
    simp at ih
    simp only [List.filter_cons,BitVec.getLsbD_xor]
    cases ha : a.getLsbD i.val <;> cases hb : b.getLsbD i.val <;>
      simp [ih,cycleListSum,BitVec.xor_assoc,xor_swap,xor_remove]

private structure Row (w n : Nat) where
  pivot : Fin w
  value : BitVec w
  coeff : BitVec n

private def Row.step (p : Row w n) (v : BitVec w × BitVec n) :=
  if v.1.getLsbD p.pivot.val then (v.1 ^^^ p.value, v.2 ^^^ p.coeff) else v

private def reduce (basis : List (Row w n)) (v : BitVec w × BitVec n) :=
  basis.foldr Row.step v

private def insertCol (cols : Fin n → BitVec w) (i : Fin n) (basis : List (Row w n)) :=
  let v := reduce basis (cols i, BitVec.twoPow n i.val)
  match (List.finRange w).find? (fun j => v.1.getLsbD j.val) with
  | none => basis
  | some j => ⟨j,v.1,v.2⟩ :: basis

private def basisFor (cols : Fin n → BitVec w) (ids : List (Fin n)) :=
  ids.foldr (insertCol cols) []

private def residual (basis : List (Row w n)) (x : BitVec w) := (reduce basis (x,0)).1

private theorem fst_reduce (basis : List (Row w n)) (x : BitVec w) (b : BitVec n) :
    (reduce basis (x,b)).1 = residual basis x := by
  induction basis with
  | nil => rfl
  | cons p bs ih =>
    change (p.step (reduce bs (x,b))).1 = (p.step (reduce bs (x,0))).1
    have eq : (reduce bs (x,b)).1 = (reduce bs (x,0)).1 := ih
    simp only [Row.step,apply_ite Prod.fst,eq]

private theorem residual_cons (p : Row w n) (bs : List (Row w n)) (x : BitVec w) :
    residual (p::bs) x =
      if (residual bs x).getLsbD p.pivot.val then residual bs x ^^^ p.value else residual bs x := by
  simp only [residual,reduce,List.foldr_cons,Row.step,apply_ite Prod.fst]
  rfl

private theorem residual_zero (bs : List (Row w n)) : residual bs 0 = 0 := by
  induction bs with
  | nil => rfl
  | cons p bs ih => rw [residual_cons,ih]; simp

private theorem residual_xor (bs : List (Row w n)) (x y : BitVec w) :
    residual bs (x ^^^ y) = residual bs x ^^^ residual bs y := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    simp only [residual_cons,ih,BitVec.getLsbD_xor]
    cases (residual bs x).getLsbD p.pivot.val <;> cases (residual bs y).getLsbD p.pivot.val <;>
      simp [BitVec.xor_assoc,xor_swap,xor_remove,BitVec.xor_comm]

private theorem no_pivot {x : BitVec w}
    (h : (List.finRange w).find? (fun j => x.getLsbD j.val) = none) : x = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hb := List.find?_eq_none.mp h ⟨j,hj⟩ (List.mem_finRange _)
  simpa using hb

private theorem basis_kills (cols : Fin n → BitVec w) (ids : List (Fin n)) :
    ∀ i ∈ ids, residual (basisFor cols ids) (cols i) = 0 := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    intro j hj
    let bs := basisFor cols ids
    let v := reduce bs (cols i, BitVec.twoPow n i.val)
    have val : v.1 = residual bs (cols i) := fst_reduce ..
    change residual (insertCol cols i bs) (cols j) = 0
    unfold insertCol
    change residual (match (List.finRange w).find? (fun k => v.1.getLsbD k.val) with
      | none => bs | some k => ⟨k,v.1,v.2⟩ :: bs) (cols j) = 0
    split
    next h =>
      rcases List.mem_cons.mp hj with rfl | mem
      · exact val.symm.trans (no_pivot h)
      · exact ih j mem
    next k h =>
      rw [residual_cons]
      rcases List.mem_cons.mp hj with rfl | mem
      · have bit := List.find?_some h
        simp only [← val,bit,ite_true,BitVec.xor_self]
        rfl
      · have killed : residual bs (cols j) = 0 := ih j mem
        simp [killed]

private theorem recover (cols : Fin n → BitVec w) (bs : List (Row w n))
    (valid : ∀ p ∈ bs, combine cols p.coeff = p.value) (v : BitVec w × BitVec n) :
    (reduce bs v).1 ^^^ combine cols (reduce bs v).2 = v.1 ^^^ combine cols v.2 := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    change (p.step (reduce bs v)).1 ^^^ combine cols (p.step (reduce bs v)).2 = _
    have keep := ih (fun q h => valid q (List.mem_cons_of_mem _ h))
    unfold Row.step
    split
    · rw [combine_xor,valid p List.mem_cons_self]
      simpa [BitVec.xor_assoc,xor_swap,xor_remove,BitVec.xor_comm] using keep
    · exact keep

private theorem basis_valid (cols : Fin n → BitVec w) (ids : List (Fin n)) :
    ∀ p ∈ basisFor cols ids, combine cols p.coeff = p.value := by
  induction ids with
  | nil => simp [basisFor]
  | cons i ids ih =>
    let bs := basisFor cols ids
    let v := reduce bs (cols i, BitVec.twoPow n i.val)
    have h : v.1 ^^^ combine cols v.2 = 0 := by
      simpa [v,combine_single] using recover cols bs ih (cols i,BitVec.twoPow n i.val)
    intro p hp
    change p ∈ insertCol cols i bs at hp
    unfold insertCol at hp
    dsimp only at hp
    split at hp
    next => exact ih _ hp
    next k _ =>
      rcases List.mem_cons.mp hp with rfl | mem
      · exact (BitVec.xor_eq_zero_iff.mp h).symm
      · exact ih _ mem

/-- Each set bit of a successful answer indexes one input column. -/
def solve (cols : Fin n → BitVec w) (target : BitVec w) : Option (BitVec n) :=
  let v := reduce (basisFor cols (List.finRange n)) (target,0)
  if v.1 = 0 then some v.2 else none

private theorem solve_sound {cols : Fin n → BitVec w} {target c} (h : solve cols target = some c) :
    combine cols c = target := by
  unfold solve at h
  dsimp only at h
  split at h
  next zero =>
    cases h
    have eq := recover cols _ (basis_valid cols (List.finRange n)) (target,0)
    rw [zero,combine_zero] at eq
    simpa using eq
  next => contradiction

private theorem solve_complete (cols : Fin n → BitVec w) (xs : List (BitVec w))
    (mem : ∀ x ∈ xs, ∃ i, cols i = x) : (solve cols (cycleListSum xs)).isSome := by
  let bs := basisFor cols (List.finRange n)
  have zero : residual bs (cycleListSum xs) = 0 := by
    induction xs with
    | nil => exact residual_zero bs
    | cons x xs ih =>
      obtain ⟨i,rfl⟩ := mem x List.mem_cons_self
      rw [cycleListSum,residual_xor,basis_kills cols _ i (List.mem_finRange _),
        ih (fun y hy => mem y (List.mem_cons_of_mem _ hy))]
      simp
  unfold solve
  dsimp only
  rw [show (reduce bs (cycleListSum xs,0)).1 = 0 from zero]
  rfl

private def tag (x : BitVec m) := BitVec.cons true x

private theorem tagged_sum (xs : List (BitVec m)) :
    cycleListSum (xs.map tag) = BitVec.cons (decide (xs.length % 2 = 1)) (cycleListSum xs) := by
  induction xs with
  | nil =>
    apply BitVec.eq_of_toNat_eq
    simp [cycleListSum,BitVec.cons]
  | cons x xs ih =>
    simp only [List.map_cons,cycleListSum,ih,tag,BitVec.cons_xor_cons,List.length_cons]
    apply congrArg (fun b => BitVec.cons b _)
    by_cases h : xs.length % 2 = 1
    · have even : (xs.length + 1) % 2 ≠ 1 := by omega
      simp [h,even]
    · have odd : (xs.length + 1) % 2 = 1 := by omega
      simp [h,odd]

private def factors (G : Presentation m) := (enumerateFactors G.stars).filter fun x =>
  G.stars.all (fun s => decide (x &&& s.mask ∈ s.pairs))

private theorem restrict_factor {G : Presentation m} {x : BitVec m} (h : G.Factor x) :
    x &&& support G.stars ∈ factors G := by
  apply List.mem_filter.mpr
  refine ⟨factor_restriction_mem h,List.all_eq_true.mpr ?_⟩
  intro s hs
  apply decide_eq_true
  have bit (ss : List (Star m)) (mem : s ∈ ss) (j : Nat) (on : s.mask.getLsbD j = true) :
      (support ss).getLsbD j = true := by
    induction ss with
    | nil => simp at mem
    | cons t ts ih =>
      rcases List.mem_cons.mp mem with rfl | later
      · simp [support,on]
      · simp [support,ih later]
  have same : support G.stars &&& s.mask = s.mask := by
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    rw [BitVec.getLsbD_and]
    cases on : s.mask.getLsbD j
    · simp
    · rw [bit _ hs j on]; rfl
  rw [BitVec.and_assoc,same]
  exact h s hs

private theorem sum_restrict (xs : List (BitVec m)) (s : BitVec m) :
    cycleListSum (xs.map (· &&& s)) = cycleListSum xs &&& s := by
  induction xs with
  | nil => simp [cycleListSum]
  | cons x xs ih =>
    simp only [List.map_cons,cycleListSum,ih]
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor]
    cases s.getLsbD j <;> simp

/-- A successful search returns the actual perfect matchings. The input enumeration
uses only the labelled vertex stars, including on contracted leaves. -/
def findCover (G : Presentation m) : Option (List (BitVec m)) :=
  (solve (fun i => tag ((factors G).get i)) (tag 0)).map fun c =>
    (selected (factors G).get c).map (fun x => ~~~x)

theorem findCover_sound {G : Presentation m} {ms} (found : findCover G = some ms) :
    (∀ x ∈ ms, G.PerfectMatching x) ∧ ms.length % 2 = 1 ∧ ∀ e : Fin m, multiplicity ms e % 2 = 1 := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp found
  let fs := selected (factors G).get c
  have sum := solve_sound hc
  change cycleListSum (((List.finRange _).filter _).map (fun i => tag ((factors G).get i))) = tag 0 at sum
  have tagged : cycleListSum (fs.map tag) = tag 0 := by
    simpa only [fs,selected,List.map_map,Function.comp_def] using sum
  rw [tagged_sum] at tagged
  have parity := congrArg BitVec.msb tagged
  have value := congrArg (BitVec.setWidth m) tagged
  simp only [tag,BitVec.msb_cons,decide_eq_true_eq] at parity
  simp only [tag,BitVec.setWidth_cons] at value
  refine ⟨?_,by simpa only [List.length_map] using parity,(odd_edges_iff _).mpr ?_⟩
  · rintro _ hx
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    have valid := List.mem_filter.mp ((factors G).get_mem i)
    intro s hs
    simpa only [BitVec.not_not] using of_decide_eq_true (List.all_eq_true.mp valid.2 s hs)
  · change cycleListSum (fs.map (fun x => ~~~x)) = _
    rw [cycleListSum_complements,ite_eq_right (show fs.length % 2 ≠ 0 by omega),value]
    exact BitVec.not_zero

/-- The solver succeeds exactly when an odd cover exists, at every finite
width. Completeness permits arbitrary values on inactive contraction labels. -/
theorem findCover_iff (G : Presentation m) : (findCover G).isSome = true ↔ OddMatchingCover G := by
  constructor
  · intro h
    obtain ⟨ms,found⟩ := Option.isSome_iff_exists.mp h
    exact ⟨ms,findCover_sound found⟩
  · intro cover
    obtain ⟨xs,hx,odd,zero⟩ := (odd_sum_iff_odd_matching_cover G).mpr cover
    let fs := xs.map (· &&& support G.stars)
    have tagged : cycleListSum (fs.map tag) = tag 0 := by
      rw [tagged_sum,show fs.length = xs.length from List.length_map _,odd,sum_restrict,zero]
      simp [tag]
    have complete := solve_complete (fun i => tag ((factors G).get i)) (fs.map tag) (by
      rintro _ ht
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ht
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (restrict_factor (hx y hy))
      exact ⟨⟨j,hj⟩,congrArg tag eq⟩)
    rw [tagged] at complete
    simpa only [findCover,Option.isSome_map] using complete

end HomologicalSnark.OddCoverSearch
