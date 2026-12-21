import HomologicalSnark.MaskCardinality
import HomologicalSnark.TraceGenus

/-! Interpret the packed equations on arbitrary rotations of a labelled cubic graph.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open scoped Classical
noncomputable section
namespace HomologicalSnark.RotationMasks
open Presentation RotationCensus BlanusaCensus TruthMasks CutElimination
open RotationGenus (genus faceTurn)
open TraceGenus (Cubic Turn DartCut TurnFree rev rev_rev triples rootPaths SupportsRotation)

theorem valid_iff (p : Turn) (x : X) : (∃ u, Valid u p x) ↔ DartCut p x := by
  constructor
  · rintro ⟨u,opp,same⟩
    refine ⟨u,?_,fun e => (opp e).symm⟩
    intro s
    have eq : (u (rev s) ^^ u s) = x.getLsbD (rev s).1.val := by
      rw [TraceGenus.rev_at]
      obtain ⟨e,i⟩ := s
      fin_cases i
      · change (u (e,1) ^^ u (e,0)) = _
        rw [Bool.xor_comm]
        exact opp e
      · exact opp e
    change u (p (rev s)) = u s
    have h := (same (rev s)).trans eq.symm
    exact Bool.xor_right_inj.mp h
  · rintro ⟨u,step,edge⟩
    refine ⟨u,fun e => (edge e).symm,?_⟩
    intro s
    have eq : u (p s) = u (rev s) := by
      have h := step (rev s)
      change u (p (rev (rev s))) = _ at h
      rwa [rev_rev] at h
    rw [eq,TraceGenus.rev_at,edge]
    obtain ⟨e,i⟩ := s
    fin_cases i
    · rfl
    · exact Bool.xor_comm ..

variable {v : Origin} {t : Order} (ok : Regular v t) {c : Chart} {G : Presentation 27}

open Rotations in
def EdgeOrder (es : Edges) (v : Origin) (t : Order) := ∀ s : Point,
  let d := address (rev s)
  target es[d / 2]! d = (v s).val ∧
    nextDart es 0 d = some (address (t s)) ∧
    ((v s).val ≠ 0 → nextDart es (BitVec.allOnes 17) d = some (address (t (t s))))

private instance (es v t) : Decidable (EdgeOrder es v t) := by
  unfold EdgeOrder
  dsimp only
  infer_instance

set_option maxHeartbeats 2000000 in
theorem first_order : EdgeOrder (blanusaEdges 7 9) originOne firstNext := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem second_order : EdgeOrder (blanusaEdges 2 3) originTwo secondNext := by decide +kernel

open Rotations in
theorem spin_follows {es : Edges} (len : es.length = 27) (order : EdgeOrder es v t)
    (i : Bits) (s : Point) :
    nextDart es i (address (rev s)) = some (address (spin ok i s)) := by
  let d := address (rev s)
  have small : d < 2 * es.length := by
    rw [len]
    have := (rev s).1.isLt
    have := (rev s).2.isLt
    unfold d address
    omega
  have entry : (moves es)[d]? =
      some ⟨target es[d/2]! d,nextDart es 0 d,nextDart es (BitVec.allOnes 17) d⟩ := by
    simp [moves,small]
  obtain ⟨loc,p,n⟩ := order s
  change target es[d/2]! d = (v s).val at loc
  rw [← advance_correct es i small,spin_apply]
  simp only [advance,entry,bind,Option.bind,loc]
  split
  · next h =>
      exact n (by intro e; simp [reversed,e] at h)
  · exact p

theorem spin_cut (i : Bits) (x : X) : test v t i x = true ↔ DartCut (spin ok i) x :=
  (test_eq ok i x).trans (valid_iff _ _)

theorem no_bad (i : Bits) (G : Presentation 27) :
    (¬ ∃ x, G.Forbidden x ∧ test v t i x = true) ↔ TurnFree G (spin ok i) := by
  simp only [spin_cut ok]
  constructor
  · intro no a b d ha hb hd eq
    exact no ⟨_,⟨a.val,b.val,d.val,ha,hb,hd,rfl⟩,eq⟩
  · rintro h ⟨x,⟨a,b,d,ha,hb,hd,e⟩,cut⟩
    subst x
    exact h ⟨_,ha.isCycle⟩ ⟨_,hb.isCycle⟩ ⟨_,hd.isCycle⟩ ha hb hd cut

theorem all_spins (size : triples v) (p : Turn) (cubic : Cubic v p) :
    ∃! i, spin ok i = p ∨ spin ok i = p⁻¹ :=
  TraceGenus.representative size _ (spin_choice ok) (spin_valid ok) p cubic

theorem any_genus (frame : triples v ∧ ∃ d, rootPaths v d) (i : Bits) :
    2 * genus (spin ok i) + Fintype.card (RotationGenus.Orbits (faceTurn (spin ok i))) = 11 ∧
      genus (spin ok i) ≤ 5 := by
  have c := spin_valid ok i
  have eq := (RotationGenus.genus_count _ (TraceGenus.connected frame c)).2
  have vert := TraceGenus.count _ _ (TraceGenus.onto_vertices frame.1) c.1
    (TraceGenus.at_cycle frame.1 c)
  rw [vert,Fintype.card_fin,Fintype.card_fin] at eq
  have hv : Fintype.card TraceGenus.Vertex = 18 := Fintype.card_fin _
  omega

theorem spectrum_iff (frame : triples v ∧ ∃ d, rootPaths v d) (G : Presentation 27) (g : Nat) :
    SupportsRotation G v g ↔ ∃ i, genus (spin ok i) = g ∧ TurnFree G (spin ok i) := by
  constructor
  · rintro ⟨p,hp,e,sf⟩
    obtain ⟨i,hi,_⟩ := all_spins ok frame.1 p hp
    refine ⟨i,?_⟩
    rcases hi with h|h
    · rw [h]
      exact ⟨e,sf⟩
    rw [h,TraceGenus.genus_inverse frame hp,TraceGenus.free_inverse]
    exact ⟨e,sf⟩
  · rintro ⟨i,e,sf⟩
    exact ⟨_,spin_valid ok i,e,sf⟩

variable {z : X}
  (frame : triples v ∧ ∃ d, rootPaths v d)
  (size : ∀ i : Bits, (codewords c z).countP (test v t i) = 2^(10-2*genus (spin ok i)))
  (h : FullChart G c z)

/-- Counts of actual rotations. The predicate only refers to the local
permutation, its cellular genus and the cut test on its face cycles. -/
def totals (g : Nat) (i : Nat) :=
  decide (genus (spin ok (BitVec.ofNat 17 i)) = g)

def successes (G : Presentation 27) (g : Nat) (i : Nat) :=
  decide (genus (spin ok (BitVec.ofNat 17 i)) = g ∧ TurnFree G (spin ok (BitVec.ofNat 17 i)))

def byGenus (G : Presentation 27) (g : Nat) :=
  ((assignments 17).countP (totals ok g),(assignments 17).countP (successes ok G g))

include size frame in
theorem at_genus {g : Nat} (hg : g ≤ 5) (i : Bits) :
    (supported (forms v t) c z g).testBit i.toNat = true ↔ genus (spin ok i) = g := by
  rw [supported_bit,size,Nat.pow_right_inj (by decide : 1 < (2:Nat))]
  have := (any_genus ok frame i).2
  omega

include size frame h in
theorem favourable {g : Nat} (hg : g ≤ 5) (i : Bits) :
    (successful (forms v t) c z g).testBit i.toNat = true ↔
      genus (spin ok i) = g ∧ TurnFree G (spin ok i) := by
  rw [successful_bit _ _ h.1,← supported_bit,at_genus ok frame size hg,no_bad ok]

include size frame in
theorem total_count {g : Nat} (hg : g ≤ 5) :
    population (supported (forms v t) c z g) = (assignments 17).countP (totals ok g) := by
  rw [population_count]
  unfold assignments
  apply List.countP_congr
  intro i hi
  have q := at_genus ok frame size hg (BitVec.ofNat 17 i)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (List.mem_range.mp hi)] at q
  exact q.trans decide_eq_true_eq.symm.to_iff

include size frame h in
theorem success_count {g : Nat} (hg : g ≤ 5) :
    population (successful (forms v t) c z g) = (assignments 17).countP (successes ok G g) := by
  rw [population_count]
  unfold assignments
  apply List.countP_congr
  intro i hi
  have q := favourable ok frame size h hg (BitVec.ofNat 17 i)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (List.mem_range.mp hi)] at q
  exact q.trans decide_eq_true_eq.symm.to_iff

include size frame h in
theorem rows_exact : table (forms v t) c z = [1,2,3,4,5].map (byGenus ok G) := by
  apply List.map_congr_left
  intro g hg
  have le : g ≤ 5 := by simp at hg; omega
  exact Prod.ext (total_count ok frame size le) (success_count ok frame size h le)

include frame in
theorem spectrum_row (g : Nat) :
    SupportsRotation G v g ↔ 0 < (byGenus ok G g).2 := by
  rw [spectrum_iff ok frame]
  simp only [byGenus,List.countP_pos_iff,successes,decide_eq_true_eq]
  constructor
  · rintro ⟨i,q⟩
    refine ⟨i.toNat,?_,by simpa using q⟩
    unfold assignments
    exact List.mem_range.mpr i.isLt
  · rintro ⟨i,_,good⟩
    exact ⟨_,good⟩

include size frame h in
theorem bit_exact {g : Nat} (hg : g ≤ 5) (xs : List Bits)
    (check : successful (forms v t) c z g = mark (xs.map BitVec.toNat)) (i : Bits) :
    i ∈ xs ↔ genus (spin ok i) = g ∧ TurnFree G (spin ok i) := by
  rw [← favourable ok frame size h hg,check,mark_bit,List.mem_map]
  exact ⟨fun hi => ⟨_,hi,rfl⟩,fun ⟨_,m,e⟩ => (BitVec.eq_of_toNat_eq e) ▸ m⟩

include size frame h in
theorem spectrum (g : Nat) (a b d e f : Nat × Nat)
    (rows : table (forms v t) c z = [a,b,d,e,f])
    (sphere : population (supported (forms v t) c z 0) = 0) :
    SupportsRotation G v g ↔
      (g = 1 ∧ 0 < a.2) ∨ (g = 2 ∧ 0 < b.2) ∨ (g = 3 ∧ 0 < d.2) ∨
      (g = 4 ∧ 0 < e.2) ∨ (g = 5 ∧ 0 < f.2) := by
  have exacts := (rows_exact ok frame size h).symm.trans rows
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at exacts
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := exacts
  have rangeG (sf : SupportsRotation G v g) : 1 ≤ g ∧ g ≤ 5 := by
    obtain ⟨i,rfl,_⟩ := (spectrum_iff ok frame G _).mp sf
    refine ⟨?_,(any_genus ok frame i).2⟩
    rw [total_count ok frame size (by decide)] at sphere
    have out := List.countP_eq_zero.mp sphere i.toNat
      (by unfold assignments; exact List.mem_range.mpr i.isLt)
    simp [totals] at out
    omega
  rw [spectrum_row ok frame]
  by_cases good : 1 ≤ g ∧ g ≤ 5
  · have : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> simp [r₁,r₂,r₃,r₄,r₅]
  constructor
  · exact fun h' => (good (rangeG ((spectrum_row ok frame g).mpr h'))).elim
  · omega

end HomologicalSnark.RotationMasks
end
