import HomologicalSnark.PetersenModel
import HomologicalSnark.BagMatching

/-! Parity of a deleted face and the two possible types of expanded vertices.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

theorem realize_cast {z} (m : z ∈ integralSpace H) : castZ z ∈ realSpace H := by
  unfold integralSpace at m
  induction m using Submodule.span_induction with
  | mem _ a =>
    obtain ⟨M,rfl⟩ := a
    exact Submodule.subset_span ⟨M,by funext d; simp [indicator,imatch,castZ]⟩
  | zero =>
    rw [show castZ (0 : E → ℤ) = 0 by funext; simp [castZ]]
    exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [castZ_add]; exact Submodule.add_mem _ a b
  | smul r _ _ a => rw [castZ_smul]; exact Submodule.smul_mem _ _ a

theorem project_support {e} (coord : Coordinate H e) {z} (real : castZ z ∈ realSpace H)
    (zero : z e = 0) :
    (∀ d ∉ allowed H e, z d = 0) ∧
    castZ (fun d : ↥(allowed H e) => z d.val) ∈ realSpace (deletion H e) := by
  obtain ⟨off,mem⟩ := projection_of_face H coord real (by simp [castZ,zero])
  exact ⟨fun d hd => Int.cast_eq_zero.mp (off d hd),mem⟩

theorem projected_test {e} (coord : Coordinate H e) {π} (test : ParityTest (deletion H e) π)
    (z : E → ℤ) (real : castZ z ∈ realSpace H) (zero : z e = 0) (even : Even (fiveSum H π z)) :
    z ∈ integralSpace H := by
  obtain ⟨off,mem⟩ := project_support H coord real zero
  have eq : fiveSum (deletion H e) π (fun d => z d.val) = fiveSum H π z := by
    let f (d) := if (π (H.left d)).1 = false ∧ (π (H.right d)).1 = false ∧
      π (H.left d) ≠ π (H.right d) then z d else 0
    change (∑ d : ↥(allowed H e), f d.val) = ∑ d, f d
    rw [← Finset.sum_subtype (allowed H e) (p:=fun d => d ∈ allowed H e) (fun _ => Iff.rfl)]
    exact Finset.sum_subset (Finset.subset_univ _) (fun d _ hd => by simp [f,off d hd])
  have inside := extend_integral H (test _ mem (eq.symm ▸ even))
  have lift : zeroExtend (allowed H e) (fun d => z d.val) = z := by
    funext d
    by_cases h : d ∈ allowed H e
    · simp [zeroExtend,h]
    · simp [zeroExtend,h,off d h]
  rwa [lift] at inside

theorem even_off (fail : Failure H) {e} (coord : Coordinate H e) {π}
    (test : ParityTest (deletion H e) π)
    {w} (mem : w ∈ integralSpace H) (off : w e = 0) : Even (fiveSum H π w) := by
  by_contra no
  have odd := Int.not_even_iff_odd.mp no
  obtain ⟨M,hit⟩ := fail.covered e
  apply fail.fails
  intro z real
  let y := z - z e • imatch H M
  let n := fiveSum H π y
  have sub : z e • imatch H M + n • w ∈ integralSpace H :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨M,rfl⟩))
      (Submodule.smul_mem _ _ mem)
  have fin : z - (z e • imatch H M + n • w) ∈ integralSpace H := by
    apply projected_test H coord test
    · rw [castZ_sub]
      exact (realSpace H).sub_mem real (realize_cast H sub)
    · simp [imatch,hit,off]
    · rw [← sub_sub,map_sub _ (_ - _),map_smul,smul_eq_mul]
      exact parity_shift _ _ odd
  simpa only [sub_add_cancel] using (integralSpace H).add_mem fin sub

/-- The expansion as seen in the original graph. Only one label can
violate the signs or adjacency. -/
structure DeletedExpansion (e : E) (π : V → Site) (s : V → ℤ) : Prop where
  no : ∀ S, ¬ InternalTight H S
  large : 12 ≤ Fintype.card V
  base : Expansion (deletion H e) π s
  rest : ∀ d, d ≠ e → d ∈ allowed H e
  one : ∃ M, ∀ p, M ∈ onCut H (bag π p)

theorem deleted_expansion (fail : Failure H) (no : ∀ S, ¬ InternalTight H S)
    (large : 12 ≤ Fintype.card V) {e} (coord : Coordinate H e) {π s}
    (c : Expansion (deletion H e) π s) : DeletedExpansion H e π s := by
  have rest := single_drop H fail (by omega) no coord
  obtain ⟨d⟩ := (coordinate_descent H fail coord).2.edges
  obtain ⟨N,_⟩ := deletion_covered H e d
  obtain ⟨M,eq⟩ := matching_extend H N
  refine ⟨no,large,c,rest,M,fun p => ?_⟩
  rw [one_port]
  obtain ⟨x,⟨hx,hc⟩,uniq⟩ := (one_port _ _ _).mp (c.once N p)
  have iff (a : ↥(allowed H e)) : a.val ∈ M.val ↔ a ∈ N.val := by
    have h := congrFun eq a.val
    rw [zeroExtend_mem] at h
    simp only [imatch] at h
    split_ifs at h <;> simp_all only [iff_true,iff_false,not_false_eq_true] <;> omega
  refine ⟨x.val,⟨(iff x).mpr hx,hc⟩,?_⟩
  rintro a ⟨ha,hc'⟩
  have h : a ∈ allowed H e := by
    by_contra bad
    have := congrFun eq a
    simp [imatch,ha,zeroExtend,bad] at this
  exact congrArg Subtype.val (uniq ⟨a,h⟩ ⟨(iff _).mp ha,hc'⟩)

namespace DeletedExpansion
variable {H : LooplessGraph V E} {e : E} {π : V → Site} {s : V → ℤ}
  (c : DeletedExpansion H e π s)
include c

theorem same (d) (ne : d ≠ e) (eq : π (H.left d) = π (H.right d)) :
    s (H.left d) + s (H.right d) = 0 := c.base.same ⟨d,c.rest d ne⟩ eq

theorem diff (d) (ne : d ≠ e) (eq : π (H.left d) ≠ π (H.right d)) :
    fiveAdj (π (H.left d)) (π (H.right d)) ∧ s (H.left d) = 1 ∧ s (H.right d) = 1 :=
  c.base.diff ⟨d,c.rest d ne⟩ eq

theorem link (p q) (h : fiveAdj p q) : ∃ d, AtSites H π d p q := by
  obtain ⟨d,h⟩ := c.base.link _ _ h
  exact ⟨d.val,h⟩

theorem single {p} (l : π (H.left e) = p → s (H.left e) = 1)
    (r : π (H.right e) = p → s (H.right e) = 1)
    (out : π (H.left e) ≠ p ∨ π (H.right e) ≠ p) :
    ∀ v w, π v = p → π w = p → v = w := by
  have pol : Polar H (bag π p) s := by
    refine ⟨c.base.unit,?_,?_,?_⟩ <;> simp only [in_bag]
    · intro d a b
      exact c.same d (by rintro rfl; tauto) (a.trans b.symm)
    · intro d a b
      by_cases h : d = e
      · subst d; exact l a
      exact (c.diff d h (fun k => b (k.symm.trans a))).2.1
    · intro d a b
      by_cases h : d = e
      · subst d; exact r b
      exact (c.diff d h (fun k => a (k.trans b))).2.2
  obtain ⟨M,one⟩ := c.one
  exact fun _ _ => collapse_bag H c.no M c.base.onto (polar_once H pol (one p))

theorem away (p) (l : p ≠ π (H.left e)) (r : p ≠ π (H.right e)) :
    ∀ v w, π v = p → π w = p → v = w :=
  c.single (fun h => False.elim (l h.symm)) (fun h => False.elim (r h.symm)) (.inl l.symm)

theorem same_exchange (swap : NineExchange H) (h : π (H.left e) = π (H.right e)) :
    ExchangeAt H π (π (H.left e)) := by
  apply swap _ _ c.base.onto _ _ c.link
  · intro v w ne eq
    exact c.away (π v) ne (h ▸ ne) v w rfl eq.symm
  intro d ne
  exact (c.diff d (by rintro rfl; contradiction) ne).1

end DeletedExpansion

end HomologicalSnark.ActiveEdmonds
end

/-! Choosing distinct positive endpoints for an expanded site.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical Topology
open Filter
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (H : LooplessGraph V E)

open PortPairs

def plus (π : V → Site) (s : V → ℤ) (a : Site) := (bag π a).filter fun v => s v = 1
def minus (π : V → Site) (s : V → ℤ) (a : Site) := (bag π a).filter fun v => s v = -1
@[simp] theorem plus_iff (π : V → Site) (s : V → ℤ) (a v) :
    v ∈ plus π s a ↔ π v = a ∧ s v = 1 := by simp [plus]
@[simp] theorem minus_iff (π : V → Site) (s : V → ℤ) (a v) :
    v ∈ minus π s a ↔ π v = a ∧ s v = -1 := by simp [minus]

def Tip (π : V → Site) (s : V → ℤ) (a p : Site) (v : V) :=
  v ∈ plus π s a ∧ ∃ w, π w = p ∧ linked H v w

def EndsOf (e : E) (x y : V) :=
  (H.left e = x ∧ H.right e = y) ∨ (H.left e = y ∧ H.right e = x)

theorem EndsOf.flip {H : LooplessGraph V E} {e x y} (h : EndsOf H e x y) :
    EndsOf H e y x := h.symm

theorem linked_ends {x y} (h : linked H x y) : ∃ d, EndsOf H d x y := by
  obtain ⟨ne,d,l,r⟩ := h
  refine ⟨d,?_⟩
  unfold Incident at l r
  unfold EndsOf
  grind

theorem both_outside {π : V → Site} (onto : Function.Surjective π) (a t : Site) :
    8 ≤ (bag π a ∪ bag π t)ᶜ.card := by
  let S := (Finset.univ.erase a).erase t
  have h : S ⊆ (bag π a ∪ bag π t)ᶜ.image π := by
    intro q h
    obtain ⟨v,rfl⟩ := onto q
    simp only [S,Finset.mem_erase] at h
    exact Finset.mem_image.mpr ⟨v,by simp [h.1,h.2.1],rfl⟩
  have ge := (Finset.card_le_card h).trans Finset.card_image_le
  have b : (Finset.univ.erase a).card ≤ S.card + 1 := by
    by_cases h : t ∈ Finset.univ.erase a
    · rw [show S.card = _ from Finset.card_erase_of_mem h]; omega
    · simp [S,Finset.erase_eq_of_notMem h]
  have n : (Finset.univ.erase a).card = 9 := by simp [Finset.card_erase_of_mem,Fintype.card_prod]
  omega

theorem third_site (a p q : Site) (ap : fiveAdj a p) (aq : fiveAdj a q) (pq : p ≠ q) :
    ∃ t, t ≠ a ∧ ∀ u, fiveAdj a u → u = p ∨ u = q ∨ u = t := by
  have three : ∀ x : Site, (Finset.univ.filter (fiveAdj x)).card = 3 := by decide
  let T := Finset.univ.filter (fiveAdj a)
  have left : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ap⟩
  have right : q ∈ T.erase p := Finset.mem_erase.mpr ⟨pq.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,aq⟩⟩
  have one : ((T.erase p).erase q).card = 1 := by
    rw [Finset.card_erase_of_mem right,Finset.card_erase_of_mem left,show T.card = 3 from three a]
  obtain ⟨t,h⟩ := Finset.card_eq_one.mp one
  have eq (u) : u ≠ q ∧ u ≠ p ∧ fiveAdj a u ↔ u = t := by
    simpa [T] using Finset.ext_iff.mp h u
  exact ⟨t,(five_ne _ _ ((eq t).mpr rfl).2.2).symm,fun u hu => by
    by_cases p' : u = p
    · exact Or.inl p'
    by_cases q' : u = q
    · exact Or.inr (Or.inl q')
    exact Or.inr (Or.inr ((eq _).mp ⟨q',p',hu⟩))⟩

namespace DeletedExpansion
variable {H : LooplessGraph V E} {e : E} {π : V → Site} {s : V → ℤ}
  (c : DeletedExpansion H e π s)
include c

theorem split_site (a) : Disjoint (plus π s a) (minus π s a) ∧
    plus π s a ∪ minus π s a = bag π a ∧ (plus π s a).card = (minus π s a).card + 1 := by
  have dis : Disjoint (plus π s a) (minus π s a) := by
    simp only [Finset.disjoint_left,plus_iff,minus_iff]
    intro v h k
    omega
  have join : plus π s a ∪ minus π s a = bag π a := by
    ext v
    have := c.base.unit v
    simp only [Finset.mem_union,plus_iff,minus_iff,in_bag]
    tauto
  refine ⟨dis,join,?_⟩
  obtain ⟨d,_⟩ := c.base.link (false,0) (true,0) (by decide)
  obtain ⟨M,_⟩ := deletion_covered H e d
  have h := c.base.once M a
  rw [onCut_iff,cut_number,Nat.cast_eq_one] at h
  have sum := polar_count _ (c.base.polar a) M
  rw [h,← join,Finset.sum_union dis] at sum
  rw [Finset.sum_eq_card_nsmul (fun v hv => ((plus_iff _ _ _ _).mp hv).2),
    Finset.sum_eq_card_nsmul (fun v hv => ((minus_iff _ _ _ _).mp hv).2)] at sum
  simp only [nsmul_eq_mul,mul_one,mul_neg,Int.natCast_one] at sum
  omega

theorem bag_size (a) : (bag π a).card = 2 * (minus π s a).card + 1 := by
  obtain ⟨d,h,r⟩ := c.split_site a
  have eq := Finset.card_union_of_disjoint d
  rw [h,r] at eq
  omega

theorem adj_ends {d u v} (h : EndsOf H d u v) (ne : d ≠ e) :
    (π u = π v ∧ s u + s v = 0) ∨ (fiveAdj (π u) (π v) ∧ s u = 1 ∧ s v = 1) := by
  have raw : (π (H.left d) = π (H.right d) ∧ s (H.left d) + s (H.right d) = 0) ∨
      (fiveAdj (π (H.left d)) (π (H.right d)) ∧ s (H.left d) = 1 ∧ s (H.right d) = 1) :=
    if eq : π (H.left d) = π (H.right d) then .inl ⟨eq,c.same d ne eq⟩ else .inr (c.diff d ne eq)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact raw
  rcases raw with ⟨h,z⟩|⟨a,b,t⟩
  · exact .inl ⟨h.symm,by rw [add_comm,z]⟩
  exact .inr ⟨five_rev _ _ a,t,b⟩

theorem link_pair {a b} (h : fiveAdj a b) :
    ∃ v w, v ∈ plus π s a ∧ w ∈ plus π s b ∧ linked H v w := by
  obtain ⟨d,hit⟩ := c.base.link a b h
  have ne := five_ne _ _ h
  change AtSites H π d.val a b at hit
  have eq : π (H.left d.val) ≠ π (H.right d.val) := by unfold AtSites at hit; grind
  have pos := (c.base.diff d eq).2
  rcases hit with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨_,_,(plus_iff ..).mpr ⟨l,pos.1⟩,(plus_iff ..).mpr ⟨r,pos.2⟩,
      H.loopless d.val,d.val,.inl rfl,.inr rfl⟩
  · exact ⟨_,_,(plus_iff ..).mpr ⟨r,pos.2⟩,(plus_iff ..).mpr ⟨l,pos.1⟩,
      (H.loopless d.val).symm,d.val,.inr rfl,.inl rfl⟩

theorem neg_neighbour {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y) :
    ∀ v ∈ minus π s (π x), v ≠ x → ∀ w, linked H v w → w ∈ plus π s (π x) := by
  intro v hv ne w link
  obtain ⟨site,sign⟩ := (minus_iff ..).mp hv
  obtain ⟨d,hd⟩ := linked_ends H link
  have dn : d ≠ e := by rintro rfl; unfold EndsOf at *; grind
  simp only [plus_iff]
  rcases c.adj_ends hd dn with ⟨a,b⟩|⟨_,a,_⟩
  · exact ⟨a.symm.trans site,by omega⟩
  · omega


theorem tip {a p} (h : fiveAdj a p) : ∃ v, Tip H π s a p v := by
  obtain ⟨v,w,hv,hw,h⟩ := c.link_pair h
  exact ⟨v,hv,w,((plus_iff ..).mp hw).1,h⟩

theorem two_tips {x y} (ends : EndsOf H e x y) (diff : π x ≠ π y) (neg : s x = -1)
    {p q} (ap : fiveAdj (π x) p) (aq : fiveAdj (π x) q) (pq : p ≠ q) :
    ∃ v w, Tip H π s (π x) p v ∧ Tip H π s (π x) q w ∧ v ≠ w := by
  by_contra! same
  obtain ⟨m,hm⟩ := c.tip ap
  obtain ⟨n,hn⟩ := c.tip aq
  have eq := same m n hm hn
  subst n
  obtain ⟨t,ta,all⟩ := third_site _ _ _ ap aq pq
  let J := (plus π s (π x)).erase m ∪ minus π s t
  let B := minus π s (π x) ∪ plus π s t
  have dis : Disjoint J B := by
    simp only [Finset.disjoint_left,J,B,Finset.mem_union,Finset.mem_erase,plus_iff,minus_iff]
    grind
  have size (a b : Site) (ne : b ≠ a) : Disjoint (bag π a) (bag π b) := by
    simp only [Finset.disjoint_left,in_bag]
    grind
  have j : J.card = (minus π s (π x)).card + (minus π s t).card := by
    have d : Disjoint ((plus π s (π x)).erase m) (minus π s t) :=
      (size _ _ ta).mono ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    unfold J
    rw [Finset.card_union_of_disjoint d,Finset.card_erase_of_mem hm.1,(c.split_site _).2.2]
    omega
  have b : B.card = J.card + 1 := by
    have d : Disjoint (minus π s (π x)) (plus π s t) :=
      (size _ _ ta).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    unfold B
    rw [Finset.card_union_of_disjoint d,(c.split_site t).2.2,j]
    omega
  have pos : J.Nonempty := by
    have := Finset.card_pos.mpr (show (minus π s (π x)).Nonempty from ⟨x,by simp [neg]⟩)
    exact Finset.card_pos.mp (by omega)
  have small : 2*J.card+3 < Fintype.card V := by
    have outside := both_outside c.base.onto (π x) t
    rw [Finset.card_compl,Finset.card_union_of_disjoint (size _ _ ta),c.bag_size,c.bag_size] at outside
    omega
  suffices ge : J.card + 2 ≤ B.card by omega
  apply surplus_two H c.no pos small dis
  intro v hv w vw
  obtain ⟨d,hd⟩ := linked_ends H vw
  have bad (he : d = e) : (v = x ∧ w = y) ∨ (v = y ∧ w = x) := by
    subst d
    unfold EndsOf at hd ends
    grind
  simp only [B,Finset.mem_union,plus_iff,minus_iff]
  rcases Finset.mem_union.mp hv with h|h
  · obtain ⟨ne,vh⟩ := Finset.mem_erase.mp h
    obtain ⟨a,sign⟩ := (plus_iff ..).mp vh
    have dne : d ≠ e := by intro he; have := bad he; grind
    rcases c.adj_ends hd dne with ⟨l,r⟩|⟨l,_,r⟩
    · exact .inl ⟨l.symm.trans a,by omega⟩
    rw [a] at l
    rcases all _ l with wp|wq|wt
    · exact False.elim (ne (same v m ⟨vh,w,wp,vw⟩ hn))
    · exact False.elim (ne (same m v hm ⟨vh,w,wq,vw⟩).symm)
    exact .inr ⟨wt,r⟩
  · obtain ⟨a,sign⟩ := (minus_iff ..).mp h
    by_cases he : d = e
    · have := bad he
      grind
    rcases c.adj_ends hd he with ⟨l,r⟩|⟨_,l,_⟩
    · exact .inr ⟨l.symm.trans a,by omega⟩
    · omega


end DeletedExpansion

end HomologicalSnark.ActiveEdmonds
end
