import HomologicalSnark.BrickSpan
import HomologicalSnark.OrderTen

/-! The small-order case for arbitrary loopless matching models. Parallel
edges are allowed. A non-saturated model through order ten must have two
complementary pentagons joined by five spokes after suppressing multiplicities.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical
noncomputable section
namespace HomologicalSnark.ActiveEdmonds
open OAI.MatchingEntropy OAI.MatchingEntropy.LooplessGraph
open CutDecomposition

variable {V E : Type} (H : LooplessGraph V E)

/-- Adjacency after suppressing edge multiplicities. -/
def linked (v w : V) : Prop := v ≠ w ∧ ∃ e, H.Incident v e ∧ H.Incident w e

def fiveAdj (a b : Bool × Fin 5) : Prop :=
  if a.1 = b.1 then
    a.2 + (if a.1 then 2 else 1) = b.2 ∨ b.2 + (if a.1 then 2 else 1) = a.2
  else a.2 = b.2

def PetersenShape : Prop :=
  ∃ p : V ≃ Bool × Fin 5, ∀ v w, linked H v w ↔ fiveAdj (p v) (p w)

namespace SmallBricks
private abbrev P := Bool × Fin 5
variable {H}

private theorem symm {a b} (h : linked H a b) : linked H b a := by
  obtain ⟨ne,e,l,r⟩ := h
  exact ⟨ne.symm,e,r,l⟩

private theorem ends {a b : V} {e : E} (ne : a ≠ b)
    (ha : H.Incident a e) (hb : H.Incident b e) :
    (H.left e = a ∧ H.right e = b) ∨ (H.left e = b ∧ H.right e = a) := by
  unfold Incident at *
  grind

private theorem at_end {a b c : V} {e : E} (ne : a ≠ b)
    (ha : H.Incident a e) (hb : H.Incident b e) (hc : H.Incident c e) :
    c = a ∨ c = b := by
  have h := ends ne ha hb
  unfold Incident at hc
  grind

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private structure Frame (H : LooplessGraph V E) (S : Finset V) where
  v : P ≃ V
  side : ∀ a, decide (v a ∈ S) = a.1
  spoke : ∀ s i, linked H (v (s,i)) (v (!s,i))

variable {S : Finset V}

/-- In a matching missed by a maximal cut, at least five edges cross.
At order ten these edges pair the whole of one shore with the other. -/
private theorem frame (h : MaximalCut H S) (none : NoTriple H)
    (small : Fintype.card V ≤ 10) : Nonempty (Frame H S) := by
  obtain ⟨M,out⟩ := h.proper
  rw [onCut_iff,cut_number,Nat.cast_eq_one] at out
  have no := none S h M
  rw [cut_number] at no
  have not3 : (M.val ∩ H.cut S).card ≠ 3 := fun eq => no (by norm_num [eq])
  obtain ⟨k,hk⟩ := matching_cut_size H M S
  obtain ⟨l,hl⟩ := h.odd
  have card := H.matching_incidence_count M Finset.univ
  simp only [Finset.mem_univ,ite_true,Finset.sum_const,smul_eq_mul,Finset.card_univ] at card
  have le := Finset.card_le_card (Finset.inter_subset_left (s₁:=M.val) (s₂:=H.cut S))
  have ten : Fintype.card V = 10 := by omega
  have size : M.val.card = 5 := by omega
  have sub : M.val ⊆ H.cut S := by
    have eq := Finset.eq_of_subset_of_card_le
      (show M.val ∩ H.cut S ⊆ M.val from Finset.inter_subset_left) (by omega)
    exact Finset.inter_eq_left.mp eq
  let p : Fin 5 ≃ ↥M.val := (Fintype.equivFinOfCardEq ((Fintype.card_coe M.val).trans size)).symm
  let e (i) := (p i).val
  have on (i) : e i ∈ M.val := (p i).property
  have cross (i) : H.Crosses S (e i) := (H.mem_cut _ _).mp (sub (on i))
  let f (a : P) :=
    if decide (H.left (e a.2) ∈ S) = a.1 then H.left (e a.2) else H.right (e a.2)
  have inc (a : P) : H.Incident (f a) (e a.2) := by
    unfold Incident f
    split <;> simp
  have side (a : P) : decide (f a ∈ S) = a.1 := by
    obtain ⟨s,i⟩ := a
    rcases cross i with ⟨hl,hr⟩|⟨hl,hr⟩ <;> cases s <;> simp [f,hl,hr]
  have inj : Function.Injective f := by
    intro a b eq
    have same : e a.2 = e b.2 := (M.property (f b)).unique
      ⟨on _,eq ▸ inc a⟩ ⟨on _,inc b⟩
    exact Prod.ext ((side a).symm.trans ((congrArg (fun v => decide (v ∈ S)) eq).trans (side b)))
      (p.injective (Subtype.ext same))
  let v := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [P,ten]⟩)
  refine ⟨⟨v,side,fun s i => ⟨?_,e i,inc (s,i),inc (!s,i)⟩⟩⟩
  exact fun eq => (show s ≠ !s by cases s <;> decide) (congrArg Prod.fst (v.injective eq))

private def row (w : Frame H S) (s : Bool) (i j : Fin 5) :=
  linked H (w.v (s,i)) (w.v (s,j))

omit [Fintype V] [DecidableEq E] in
private theorem cross (w : Frame H S) {a b : P} {e : E} (ne : a ≠ b)
    (l : H.Incident (w.v a) e) (r : H.Incident (w.v b) e) :
    e ∈ H.cut S ↔ a.1 ≠ b.1 := by
  have side (x : P) : w.v x ∈ S ↔ x.1 = true := by rw [← w.side]; simp
  rw [H.mem_cut,Crosses]
  rcases ends (w.v.injective.ne ne) l r with ⟨l,r⟩|⟨l,r⟩ <;>
    rw [l,r,side,side] <;> cases a.1 <;> cases b.1 <;> decide

/-- Expose any prescribed vertex on a shore by taking just its spoke.
Every other vertex has an internal neighbour avoiding the exposed one. -/
private theorem avoid (w : Frame H S) (h : MaximalCut H S) (s : Bool)
    (i j : Fin 5) (ij : i ≠ j) : ∃ k, k ≠ j ∧ row w s i k := by
  obtain ⟨ne,e,l,r⟩ := w.spoke s j
  obtain ⟨M,hm,hit⟩ := h.covers e
  rw [onCut_iff,cut_number,Nat.cast_eq_one] at hm
  have only : M.val ∩ H.cut S = {e} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
      (Finset.mem_inter.mpr ⟨hit,?_⟩)) (by simp [hm])).symm
    exact (cross w (fun eq => ne (congrArg w.v eq)) l r).mpr (by cases s <;> simp)
  obtain ⟨d,⟨hd,atI⟩,_⟩ := M.property (w.v (s,i))
  have diff : d ≠ e := by
    intro eq
    have he : H.Incident (w.v (s,i)) e := eq ▸ atI
    rcases at_end ne l r he with eq|eq <;> exact ij (congrArg Prod.snd (w.v.injective eq))
  have other : ∃ u : V, w.v (s,i) ≠ u ∧ H.Incident u d := by
    rcases atI with l|r
    · exact ⟨H.right d,by rw [← l]; exact H.loopless d,.inr rfl⟩
    · exact ⟨H.left d,by rw [← r]; exact (H.loopless d).symm,.inl rfl⟩
  obtain ⟨u,du,hu⟩ := other
  obtain ⟨⟨t,k⟩,rfl⟩ := w.v.surjective u
  have st : s = t := by
    by_contra no
    have inc := (cross w (fun eq => du (congrArg w.v eq)) atI hu).mpr no
    exact diff (Finset.mem_singleton.mp (only ▸ Finset.mem_inter.mpr ⟨hd,inc⟩))
  subst t
  refine ⟨k,?_,du,d,atI,hu⟩
  rintro rfl
  exact diff ((M.property _).unique ⟨hd,hu⟩ ⟨hit,l⟩)

private theorem two (w : Frame H S) (h : MaximalCut H S) (s : Bool) (i : Fin 5) :
    ∃ j k, j ≠ k ∧ row w s i j ∧ row w s i k := by
  obtain ⟨j,_,hj⟩ := avoid w h s i (i+1) (by omega)
  obtain ⟨k,hk,a⟩ := avoid w h s i j (fun eq => hj.1 (by rw [eq]))
  exact ⟨j,k,hk.symm,hj,a⟩

private def permute (p : Equiv.Perm (Fin 5)) : Equiv.Perm P :=
  ⟨fun x => (x.1,if x.1 then p x.2 else x.2),
   fun x => (x.1,if x.1 then p.symm x.2 else x.2),
   by rintro ⟨s,i⟩; cases s <;> simp,
   by rintro ⟨s,i⟩; cases s <;> simp⟩

/-- Two horizontal edges and three edges between the shores. Reindex the
second shore by p, then exchange two endpoints to form the horizontal pair. -/
private theorem forbidden (w : Frame H S) (h : MaximalCut H S) (none : NoTriple H)
    (p : Equiv.Perm (Fin 5)) {i j : Fin 5} (ij : i ≠ j)
    (l : row w false i j) (r : row w true (p i) (p j))
    (rest : ∀ k, k ≠ i → k ≠ j → linked H (w.v (false,k)) (w.v (true,p k))) : False := by
  let z := (Equiv.swap (true,i) (false,j)).trans (permute p)
  let v := z.trans w.v
  have f (k) (ne : k ≠ j) : z (false,k) = (false,k) := by
    rw [show z (false,k) = permute p (Equiv.swap (true,i) (false,j) (false,k)) from rfl,
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [ne])]
    rfl
  have g (k) (ne : k ≠ i) : z (true,k) = (true,p k) := by
    rw [show z (true,k) = permute p (Equiv.swap (true,i) (false,j) (true,k)) from rfl,
      Equiv.swap_apply_of_ne_of_ne (by simp [ne]) (by simp)]
    rfl
  have zi : z (true,i) = (false,j) := by
    change permute p (Equiv.swap (true,i) (false,j) (true,i)) = _
    rw [Equiv.swap_apply_left]; rfl
  have zj : z (false,j) = (true,p i) := by
    change permute p (Equiv.swap (true,i) (false,j) (false,j)) = _
    rw [Equiv.swap_apply_right]; rfl
  have adj (k) : linked H (v (false,k)) (v (true,k)) := by
    change linked H (w.v (z (false,k))) (w.v (z (true,k)))
    by_cases a : k = i
    · rw [a,zi,f _ ij]; exact l
    by_cases b : k = j
    · rw [b,zj,g _ ij.symm]; exact r
    rw [f _ b,g _ a]; exact rest k a b
  choose e left right using fun k => (adj k).2
  have incident (s : Bool) (k) : H.Incident (v (s,k)) (e k) := by
    cases s
    · exact left k
    · exact right k
  have unique (s : Bool) (k t) (inc : H.Incident (v (s,k)) (e t)) : k = t := by
    rcases at_end (adj t).1 (left t) (right t) inc with eq|eq <;>
      exact congrArg Prod.snd (v.injective eq)
  have inj : Function.Injective e := by
    intro k t eq
    exact unique false k t (eq ▸ left k)
  have perfect : H.IsPerfectMatching (Finset.univ.image e) := by
    intro x
    obtain ⟨⟨s,k⟩,rfl⟩ := v.surjective x
    refine ⟨e k,⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),incident s k⟩,?_⟩
    rintro d ⟨hd,inc⟩
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hd
    exact congrArg e (unique s k t inc).symm
  let M : H.Matching := ⟨_,perfect⟩
  have cuts (k) : e k ∈ H.cut S ↔ k ≠ i ∧ k ≠ j := by
    rw [cross w (z.injective.ne (show (false,k) ≠ (true,k) by simp)) (left k) (right k)]
    by_cases a : k = i
    · simp [a,zi,f _ ij]
    by_cases b : k = j
    · simp [b,zj,g _ ij.symm]
    simp [f _ b,g _ a,a,b]
  have eq : M.val ∩ H.cut S = (Finset.univ \ {i,j}).image e := by
    ext d
    simp only [Finset.mem_inter,M,Finset.mem_image,Finset.mem_univ,true_and,
      Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or]
    constructor
    · rintro ⟨⟨k,rfl⟩,hc⟩
      exact ⟨k,(cuts k).mp hc,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨⟨k,rfl⟩,(cuts k).mpr hk⟩
  apply none S h M
  rw [cut_number,eq,Finset.card_image_of_injective _ inj,
    Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  norm_num [ij]

private theorem disjoint (w : Frame H S) (h : MaximalCut H S) (none : NoTriple H)
    (i j) (a : row w false i j) (b : row w true i j) : False :=
  forbidden w h none (Equiv.refl _) (fun e => a.1 (by rw [e])) a b
    (fun k _ _ => w.spoke false k)

private theorem polygon (w : Frame H S) (h : MaximalCut H S) (none : NoTriple H) :
    Five.Polygon (row w false) ∧
      ∀ i j, row w true i j ↔ i ≠ j ∧ ¬ row w false i j := by
  have both (i) : (∃ a b, a ≠ b ∧ ∀ x, row w false i x ↔ x = a ∨ x = b) ∧
      (∀ j, row w true i j ↔ i ≠ j ∧ ¬ row w false i j) := by
    obtain ⟨a,b,ab,la,lb⟩ := two w h false i
    obtain ⟨c,d,cd,rc,rd⟩ := two w h true i
    have ia : i ≠ a := fun e => la.1 (by rw [e])
    have ib : i ≠ b := fun e => lb.1 (by rw [e])
    have ic : i ≠ c := fun e => rc.1 (by rw [e])
    have id : i ≠ d := fun e => rd.1 (by rw [e])
    have ac : a ≠ c := fun e => disjoint w h none i c (e ▸ la) rc
    have ad : a ≠ d := fun e => disjoint w h none i d (e ▸ la) rd
    have bc : b ≠ c := fun e => disjoint w h none i c (e ▸ lb) rc
    have bd : b ≠ d := fun e => disjoint w h none i d (e ▸ lb) rd
    have all := Five.unpack (a:=i) (b:=a) (c:=b) (d:=c) (e:=d) (Fintype.card_fin _)
      (by simp [ia,ib,ic,id,ab,ac,ad,bc,bd,cd])
    constructor
    · refine ⟨a,b,ab,fun x => ⟨?_,?_⟩⟩
      · intro link
        rcases all x with rfl|rfl|rfl|rfl|rfl
        · exact (link.1 rfl).elim
        · exact .inl rfl
        · exact .inr rfl
        · exact (disjoint w h none _ _ link rc).elim
        · exact (disjoint w h none _ _ link rd).elim
      · rintro (rfl|rfl)
        · exact la
        · exact lb
    intro j
    refine ⟨fun t => ⟨fun e => t.1 (by rw [e]),fun a => disjoint w h none _ _ a t⟩,?_⟩
    rintro ⟨ne,no⟩
    rcases all j with rfl|rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact (no la).elim
    · exact (no lb).elim
    · exact rc
    · exact rd
  exact ⟨⟨fun h => symm h,fun _ h => h.1 rfl,fun i => (both i).1⟩,fun i => (both i).2⟩

private def near (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i
private def skip (i j : Fin 5) : Prop := i + 2 = j ∨ j + 2 = i

private theorem rules :
    (∀ i : Fin 5, i+1 ≠ i+4 ∧ i+4+1 = i) ∧
    (∀ i j : Fin 5, near i j ↔ j = i+1 ∨ j = i+4) ∧
    (∀ i j : Fin 5, skip i j ↔ i ≠ j ∧ ¬ near i j) ∧
    (∀ i j : Fin 5, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ near j k ∧ skip i k) := by
  unfold near skip
  decide

private theorem ordered (w : Frame H S) (h : MaximalCut H S) (none : NoTriple H) :
    ∃ p : Equiv.Perm (Fin 5), (∀ i j, row w false (p i) (p j) ↔ near i j) ∧
      (∀ i j, row w true (p i) (p j) ↔ skip i j) := by
  obtain ⟨poly,other⟩ := polygon w h none
  obtain ⟨a,_,_,ha,_⟩ := two w h false 0
  obtain ⟨p,_,_,next⟩ := Five.order poly (Fintype.card_fin _) ha
  have first (i j) : row w false (p i) (p j) ↔ near i j := by
    have back := poly.symm (next (i+4))
    rw [(rules.1 i).2] at back
    rw [Five.exactly poly (next i) back (p.injective.ne (rules.1 i).1),rules.2.1]
    simp
  refine ⟨p,first,fun i j => ?_⟩
  rw [other,first,rules.2.2.1]
  simp

/-- An extra crossing edge takes the place of one spoke and changes
the endpoints of the internal pair. -/
private theorem across (w : Frame H S) (h : MaximalCut H S) (none : NoTriple H)
    (p : Equiv.Perm (Fin 5)) (l : ∀ i j, row w false (p i) (p j) ↔ near i j)
    (r : ∀ i j, row w true (p i) (p j) ↔ skip i j) (i j) :
    linked H (w.v (false,p i)) (w.v (true,p j)) ↔ i = j := by
  refine ⟨fun a => ?_,fun eq => by rw [eq]; exact w.spoke false _⟩
  by_contra ne
  obtain ⟨k,ki,kj,jk,ik⟩ := rules.2.2.2 i j ne
  refine forbidden w h none (Equiv.swap (p i) (p j)) (p.injective.ne kj.symm)
    ((l j k).mpr jk) ?_ ?_
  · rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (p.injective.ne ki) (p.injective.ne kj)]
    exact (r i k).mpr ik
  intro t tj _
  by_cases ti : t = p i
  · rw [ti,Equiv.swap_apply_left]; exact a
  rw [Equiv.swap_apply_of_ne_of_ne ti tj]; exact w.spoke false _

private theorem from_frame (w : Frame H S) (h : MaximalCut H S) (none : NoTriple H) :
    PetersenShape H := by
  obtain ⟨p,l,r⟩ := ordered w h none
  let v := (Equiv.prodCongr (Equiv.refl Bool) p).trans w.v
  refine ⟨v.symm,fun a b => ?_⟩
  obtain ⟨⟨s,i⟩,rfl⟩ := v.surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := v.surjective b
  rw [v.symm_apply_apply,v.symm_apply_apply]
  change linked H (w.v (s,p i)) (w.v (t,p j)) ↔ fiveAdj (s,i) (t,j)
  cases s <;> cases t
  · exact l i j
  · exact across w h none p l r i j
  · have c := across w h none p l r j i
    exact ⟨fun e => (c.mp (symm e)).symm,fun eq => symm (c.mpr eq.symm)⟩
  · exact r i j

end SmallBricks

variable [Fintype V]

theorem PetersenShape.card {H : LooplessGraph V E} (p : PetersenShape H) : Fintype.card V = 10 := by
  obtain ⟨v,_⟩ := p
  rw [Fintype.card_congr v]; decide

variable [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Any failure through order ten has Petersen's underlying simple graph.
Tight cuts and maximal cuts with triple crossings both descend to smaller
loopless models, so this also covers graphs containing internal tight cuts. -/
theorem small_failure (failure : Failure H) (small : Fintype.card V ≤ 10) :
    PetersenShape H := by
  suffices aux : ∀ n : ℕ, ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (H : LooplessGraph V E), Failure H → Fintype.card V = n → n ≤ 10 → PetersenShape H from
    aux _ H failure rfl small
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W F _ _ _ _ G fail eq le
    by_cases step : ∃ T, Step G T
    · obtain ⟨T,t⟩ := step
      obtain ⟨a,b,f⟩ := descend G fail t
      rw [eq] at a b
      rcases f with f|f
      · have size := (ih _ a _ f rfl (by omega)).card
        omega
      · have size := (ih _ b _ f rfl (by omega)).card
        omega
    obtain ⟨_,_,⟨T,t⟩,none⟩ := no_step G fail (not_exists.mp step)
    obtain ⟨w⟩ := SmallBricks.frame t none (by omega)
    exact SmallBricks.from_frame w t none

theorem small_dichotomy [Nonempty E] (covered : Covered H) (even : Even (Fintype.card V))
    (small : Fintype.card V ≤ 10) : Saturated H ∨ PetersenShape H := by
  by_cases s : Saturated H
  · exact .inl s
  · exact .inr (small_failure H ⟨inferInstance,even,covered,s⟩ small)

theorem saturated_lt_ten [Nonempty E] (covered : Covered H) (even : Even (Fintype.card V))
    (small : Fintype.card V < 10) : Saturated H :=
  (small_dichotomy H covered even small.le).resolve_right fun p => small.ne p.card

end HomologicalSnark.ActiveEdmonds
end
