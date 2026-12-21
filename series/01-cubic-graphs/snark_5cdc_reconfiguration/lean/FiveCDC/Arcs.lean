-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.UniqueKeys
import FiveCDC.Reachability
namespace FiveCDC.Parallel
open Graph
open scoped Classical
variable {n m w : Nat} {C : Matrix (Fin m)} {L : Stars (Fin n) (Fin m)}
variable {l : List (Fin m)} {D : Record} {k t h : List Nat} {z : Nat}

noncomputable def arcs {E : Type} [Fintype E] (G : Code E) :=
  (Finset.univ.filter (fun p : State G × State G => Adj p.1 p.2)).card
noncomputable def forward (w : Nat) (R : Fin w → Fin w → Prop) :=
  (Finset.univ.filter (fun p : Fin w × Fin w => p.1 < p.2 ∧ R p.1 p.2)).card
theorem twice (R : Fin w → Fin w → Prop) (s : ∀ i j, R i j → R j i) :
    (Finset.univ.filter (fun p : Fin w × Fin w => p.1 ≠ p.2 ∧ R p.1 p.2)).card =
      2 * forward w R := by
  let A := Finset.univ.filter (fun p : Fin w × Fin w => p.1 < p.2 ∧ R p.1 p.2)
  let B := Finset.univ.filter (fun p : Fin w × Fin w => p.2 < p.1 ∧ R p.1 p.2)
  have e : (Finset.univ.filter (fun p : Fin w × Fin w => p.1 ≠ p.2 ∧ R p.1 p.2)) = A ∪ B := by
    ext ⟨x,y⟩; simp only [A,B,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,ne_iff_lt_or_gt,or_and_right]
  have u : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p a b
    exact (Finset.mem_filter.mp a).2.1.not_ge (Finset.mem_filter.mp b).2.1.le
  have b : B.card = A.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp; have q := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,q.1,s _ _ q.2⟩
    · exact fun _ _ _ _ g => congrArg Prod.swap g
    · intro p hp; have q := (Finset.mem_filter.mp hp).2
      exact ⟨p.swap,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q.1,s _ _ q.2⟩,rfl⟩
  rw [e,Finset.card_union_of_disjoint u,b,Nat.two_mul]; rfl

theorem near_iff (r s : Fin w) :
    near C r.val s.val = true ↔ ∃ i j, tri (read C r.val) i = tri (read C s.val) j := by
  have p (i j) : trio C r.val i = trio C s.val j ↔
      tri (read C r.val) i = tri (read C s.val) j := by
    rw [trio,trio,List.map_inj_left]
    constructor
    · intro q; funext b
      have z := q b (List.mem_finRange b)
      rw [slot,slot,serial_map,serial_map] at z
      exact word_inj z
    intro q b _
    rw [slot,slot,serial_map,serial_map]
    exact congrArg word (congrFun q b)
  simp only [near,List.any_eq_true,List.mem_finRange,true_and,beq_iff_eq,p]

theorem small_edges (pr : Processed w D (keyCols w C l)) (u : Narrow w D (keyCols w C l))
    (a : Checked L C w) (b : total (code L) ≤ w) (d : Determines L l) :
    arcs (code L) = 2 * pairs w C := by
  let f := a.equiv b
  let R := fun r s : Fin w => Adj (f r) (f s)
  have q : arcs (code L) = (Finset.univ.filter (fun p : Fin w × Fin w =>
      p.1 ≠ p.2 ∧ R p.1 p.2)).card := by
    symm
    apply Finset.card_bij (fun p _ => (f p.1,f p.2))
    · exact fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.2⟩
    · exact fun _ _ _ _ p => Prod.ext (f.injective (congrArg Prod.fst p)) (f.injective (congrArg Prod.snd p))
    · rintro ⟨x,y⟩ h
      have p : Adj x y := (Finset.mem_filter.mp h).2
      refine ⟨(f.symm x,f.symm y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.symm.injective.ne p.1,?_⟩,?_⟩
      · simpa [R] using p
      · simp
  rw [q,twice R (fun i j => (simple _ _).2.mp),pairs,sum_eq,forward,Finset.card_filter,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_eq]
  apply Finset.sum_congr rfl
  intro j _
  have e : i < j ∧ R i j ↔ i < j ∧ near C i.val j.val = true := by
    change i < j ∧ Adj (a.atRow i) (a.atRow j) ↔ _
    simp only [pr.criterion u a b d,near_iff,key_iff a d]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.ne,h.2⟩⟩
  exact if_congr e rfl rfl
end FiveCDC.Parallel
