-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.SatelliteData
import FiveCDC.Reachability
namespace FiveCDC.B1
open Graph
set_option maxHeartbeats 3000000
variable {b d : Sheet} {u v : Node} {i j : Col} {k : Key}

def pt (b : Sheet) (u : Node) := state (G := code star) ⟨A b u,good b u⟩

theorem eqm {l : Col} (h : A b u i = A d v l) : m b u i = m d v l := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases t : r < 27
  · exact congrFun h ⟨r,t⟩
  · have p : 2^27 ≤ (2:Nat)^r := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bound b u i) p),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bound d v l) p)]

theorem inj (h : pt b u = pt d v) : b = d ∧ u = v := by
  obtain ⟨σ,q⟩ := state_eq.mp h
  exact separate b u d v fun l => ⟨σ.symm l,eqm (by simpa using (q (σ.symm l)).symm)⟩

theorem move_to (a : Match b u i j k v) (p : Move (code star) (A b u) i j (X k)) :
    Same (flip (A b u) i j (X k)) (A b v) := by
  choose f h using a
  have g (l) : A b v l = flip (A b u) i j (X k) (f l) := by
    unfold A
    rw [h]
    split
    · next t =>
      have e : bits (m b u (f l) ^^^ circuitMask k) = addB (bits (m b u (f l))) (X k) := by
        funext a; exact Nat.testBit_xor _ _ _
      rw [e]
      rcases t with t|t
      · rw [t]; exact (flip_first p.2).symm
      · rw [t]; exact (flip_second p.2).symm
    · next t => exact (flip_other (A := A b u) (x := X k) (fun r => t (.inl r))
        (fun r => t (.inr r))).symm
  have f_inj : Function.Injective f := by
    intro l r t
    apply unique b v
    apply eqm; rw [g,g,t]
  exact ⟨permOf f f_inj,g⟩

theorem covers (h : i ≠ j) (e : E) :
    (X (lo b u i j) e || X (hi b u i j) e) = diff (A b u) i j e := by
  have q := congrArg (fun t : Nat => t.testBit e.val) (split_table b u i j h).2.1
  simp only [Nat.testBit_or,Nat.testBit_xor] at q
  exact q
theorem lowmove (h : i ≠ j) : Move (code star) (A b u) i j (X (lo b u i j)) :=
  ⟨sound _ (split_table b u i j h).1,fun e t => by rw [← covers h,t]; rfl⟩

theorem all_moves {x} (m : Move (code star) (A b u) i j x)
    (n : ¬Same (A b u) (flip (A b u) i j x)) :
    ∃ v, P.incidenceB u v = true ∧ Same (flip (A b u) i j x) (A b v) := by
  have p := lowmove (b := b) (u := u) m.ne
  have ev := (code star).plus ((good b u).1 i) ((good b u).1 j)
  have w : hi b u i j ≠ 0 := by
    intro z
    have f : diff (A b u) i j = X (lo b u i j) := by
      funext e
      rw [← covers m.ne,z,show X 0 e = false by exact Nat.zero_testBit _,Bool.or_false]
    have q : Circuit (code star) (diff (A b u) i j) := f.symm ▸ p.1
    exact n (m.trivial_iff.mpr (q.2.2 x m.1.1 m.2 m.1.2.1))
  obtain ⟨t,h,g⟩ := (split_table b u i j m.ne).2.2 w
  refine ⟨_,t,?_⟩
  obtain ⟨e,a⟩ := witness m.1.2.1
  have k := (covers (b := b) (u := u) m.ne e).trans (m.2 e a)
  rcases Bool.or_eq_true _ _ |>.mp k with l|l
  · rw [Graph.intersect ev m.1 p.1 m.2 p.2 e a l]
    exact move_to h p
  · have q : Move (code star) (A b u) i j (X (hi b u i j)) :=
      ⟨sound _ w, fun y t => by rw [← covers m.ne,t,Bool.or_true]⟩
    rw [Graph.intersect ev m.1 q.1 m.2 q.2 e a l]
    exact move_to g q

theorem closed {y} (a : Adj (pt b u) y) : ∃ v, P.incidenceB u v = true ∧ y = pt b v := by
  have t := (adj_state (G := code star) ⟨_,good b u⟩ y.out).mp (by
    rw [show state y.out = y from y.out_eq]; exact a)
  rcases t.2 with h|⟨i,j,x,m,h⟩
  · exact (t.1 h).elim
  obtain ⟨v,e,g⟩ := all_moves m (fun k => t.1 (k.trans h))
  exact ⟨_,e,y.out_eq.symm.trans (state_eq.mpr (h.symm.trans g))⟩

theorem realizes (b : Sheet) (e : P.incidenceB u v = true) : Adj (pt b u) (pt b v) := by
  obtain ⟨i,j,p,q,rfl⟩ := edges b u v e
  obtain ⟨_,a,_⟩ := (split_table b u i j p).2.2 q
  have m := lowmove (b := b) (u := u) p
  apply (adj_state _ _).mpr
  refine ⟨fun s => ?_,.inr ⟨i,j,_,m,move_to a m⟩⟩
  have k := (inj (b := b) (u := u) (d := b) (v := dest b u i j) (state_eq.mpr s)).2
  rw [← k] at e
  exact (show ∀ v, P.incidenceB v v ≠ true by decide +kernel) _ e

theorem adjacency : Adj (pt b u) (pt d v) ↔ b = d ∧ P.incidenceB u v = true := by
  constructor
  · intro a
    obtain ⟨w,t,h⟩ := closed a
    obtain ⟨rfl,rfl⟩ := inj h
    exact ⟨rfl,t⟩
  · rintro ⟨rfl,h⟩; exact realizes _ h

theorem same_part (b : Sheet) (u : Node) : part (pt b u) = part (pt b 0) := by
  have h (v : Node) : part (pt b v) = part (pt b (P.parent v)) := by
    rcases (show ∀ v : Node, v = P.parent v ∨ P.incidenceB v (P.parent v) = true by decide +kernel) v with r|r
    · rw [← r]
    exact (connected_iff _ _).mpr (.single (realizes b r))
  have k : ∀ v : Node, P.parent (P.parent (P.parent (P.parent (P.parent v)))) = 0 := by decide +kernel
  exact (((((h u).trans (h _)).trans (h _)).trans (h _)).trans (h _)).trans (by rw [k])

theorem exact_component (b : Sheet) (y : State (code star)) :
    part (pt b 0) = part y ↔ ∃ v, y = pt b v := by
  rw [connected_iff]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ a ih =>
      obtain ⟨u,rfl⟩ := ih
      obtain ⟨v,_,e⟩ := closed a
      exact ⟨v,e⟩
  · rintro ⟨v,rfl⟩; exact (connected_iff _ _).mp (same_part b v).symm
theorem distinct_components : Function.Injective (fun b => part (pt b 0)) := by
  intro b d h
  obtain ⟨u,r⟩ := (exact_component b _).mp h
  exact (inj r).1.symm

theorem satellite (b : Sheet) :
    ∃ f : Node ≃ {y : State (code star) // part (pt b 0) = part y},
      ∀ u v, Adj (f u).val (f v).val ↔ P.incidenceB u v = true := by
  let f : Node → {y : State (code star) // part (pt b 0) = part y} :=
    fun u => ⟨pt b u,(same_part b u).symm⟩
  have h : Function.Bijective f := by
    constructor
    · exact fun _ _ e => (inj (congrArg Subtype.val e)).2
    · rintro ⟨y,q⟩
      obtain ⟨u,rfl⟩ := (exact_component b y).mp q
      exact ⟨u,rfl⟩
  exact ⟨Equiv.ofBijective f h, fun u v => adjacency.trans (and_iff_right rfl)⟩
end FiveCDC.B1
