-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Cuts
import FiveCDC.Subdivision

namespace FiveCDC.Graph
open scoped Classical
variable {V E : Type} {L : Stars V E}

def Colorable (L : Stars V E) (k : ℕ) :=
  ∃ f : E → Fin k, ∀ v, Function.Injective (f ∘ L v)
def IndexFour (L : Stars V E) := Colorable L 4 ∧ ¬Colorable L 3

theorem coloring_trunc {k : ℕ} (h : Colorable L k) (v : V) : Colorable (trunc L v) k := by
  obtain ⟨f,h⟩ := h
  refine ⟨Sum.elim f (f ∘ L v),?_⟩
  rintro (u|a)
  · exact h u.val
  · have eq : Sum.elim f (f ∘ L v) ∘ trunc L v (.inr a) = (f ∘ L v) ∘ (a + ·) := by
      funext i; fin_cases i <;> simp [trunc,corner]
    rw [eq]
    exact (h v).comp (fun {i j} h => (show ∀ a i j : Port, a+i = a+j → i=j by decide) a i j h)

theorem not_tait (n : NoFour (code L)) : ¬Colorable L 3 := by
  rintro ⟨f,h⟩
  let A : Lab E := fun i e => patternB i (f e)
  have v : Valid (code L) A := by
    constructor
    · intro i w
      have q : ∀ a b c : Port, a ≠ b → a ≠ c → b ≠ c → ∀ j : Col,
          (patternB j a ^^ patternB j b ^^ patternB j c) = false := by decide
      exact q (f (L w 0)) (f (L w 1)) (f (L w 2))
        ((h w).ne (by decide)) ((h w).ne (by decide)) ((h w).ne (by decide)) i
    · intro e
      exact two_eq.mpr ((show ∀ a : Port, weight5 (fun i => patternB i a) = 2 by decide) (f e))
  exact n A v 4 (by funext e; simp [A,patternB,zeroB])

theorem p_cubic : Cubic P.star := by
  constructor
  · have f : ∀ u i j, P.star u i = P.star u j → i = j := by decide +kernel
    exact fun v _ _ => f v _ _
  · intro e
    exact ⟨(P.ends e).1,(P.ends e).2,
      (show ∀ e, (P.ends e).1 ≠ (P.ends e).2 by decide +kernel) e,
      fun w => (P.incidence w e).trans (or_congr eq_comm eq_comm)⟩
  · intro u v e f n he ke hf kf
    have flip (u v : P.V) (e : P.E) (n : u ≠ v) (a : hit P.star u e) (b : hit P.star v e) :
        (u,v) = P.ends e ∨ (v,u) = P.ends e := by
      have := (P.incidence u e).mp a
      have := (P.incidence v e).mp b
      grind
    have k : ∀ e f, P.ends e = P.ends f ∨ P.ends e = (P.ends f).swap → e = f := by decide +kernel
    apply k
    rcases flip _ _ e n he ke with h|h <;> rcases flip _ _ f n hf kf with q|q <;>
      rw [← h,← q] <;> first | exact .inl rfl | exact .inr rfl

def four (e : P.E) : Fin 4 :=
  match e.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 3
  | 6 => 0
  | 7 => 2
  | 8 => 3
  | 9 => 2
  | 10 => 3
  | 11 => 1
  | 12 => 1
  | 13 => 2
  | _ => 3
theorem p_four : Colorable P.star 4 := by
  have q : ∀ u i j, four (P.star u i) = four (P.star u j) → i = j := by decide +kernel
  exact ⟨four, fun u _ _ => q u _ _⟩

def coloring10 (a b c d e f g h i j : Bool) (u : P.V) : Bool :=
  match u.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
  | 5 => f | 6 => g | 7 => h | 8 => i | _ => j
def crossingP (g : Bits P.V) :=
  (List.finRange 15).filter fun e => g (P.ends e).1 != g (P.ends e).2

set_option maxHeartbeats 6000000 in
theorem p_strong : Strong P.star := by
  have check : ∀ a b c d e f g h i j : Bool,
      let z := coloring10 a b c d e f g h i j
      3 ≤ (crossingP z).length ∨ ∀ u, z u = a := by decide +kernel
  intro z e f cut u v
  have zz : coloring10 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) = z :=
    by funext w; fin_cases w <;> rfl
  have k := check (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9)
  dsimp only at k
  rw [zz] at k
  rcases k with large|same
  · have sub : crossingP z ⊆ [e,f] := by
      intro d hd
      have ne := (List.mem_filter.mp hd).2
      have cross : Cross P.star z d := ⟨_,_,(P.incidence _ d).mpr (.inl rfl),
        (P.incidence _ d).mpr (.inr rfl), by simpa using ne⟩
      simpa using cut d cross
    have le := (List.Nodup.filter _ (List.nodup_finRange 15)).length_le_of_subset sub
    exact False.elim ((by decide : ¬ 3 ≤ 2) (large.trans le))
  · exact (same u).trans (same v).symm

inductive Sequence : {W D : Type} → [Fintype W] → [Fintype D] → Stars W D → ℕ → Prop
  | start : Sequence P.star 0
  | more {W D : Type} [Fintype W] [Fintype D] {S : Stars W D} {t : ℕ}
      (v : W) : Sequence S t → Sequence (trunc S v) (t+1)

structure Result {W D : Type} [Fintype W] [Fintype D] (S : Stars W D) (t : ℕ) : Prop where
  order : Fintype.card W = 10 + 2*t
  cubic : Cubic S
  strong : Strong S
  index : IndexFour S
  obstruction : NoFour (code S)
  covers : ∃ A, Valid (code S) A
  counts : Counts (code S) t
  cut : t ≥ 1 → CyclicThree S

theorem petersen_family [Fintype V] [Fintype E] {t : ℕ} (h : Sequence L t) :
    Result L t := by
  induction h with
  | start =>
    exact ⟨by decide,p_cubic,p_strong,⟨p_four,not_tait P.noFour⟩,P.noFour,
      ⟨_,P.good (false,0)⟩,P.initial,by omega⟩
  | @more W D _ _ S k v _ ih =>
    have s := star S v
    have n : NoFour (code (trunc S v)) := by rw [code_trunc]; exact expand_noFour ih.obstruction
    obtain ⟨A,hA⟩ := ih.covers
    refine ⟨?_,cubic_trunc ih.cubic v,strong_trunc ih.cubic ih.strong v,
      ⟨coloring_trunc ih.index.1 v,not_tait n⟩,n,?_,?_,fun _ =>
        cyclic_three ih.cubic ih.strong v ih.obstruction hA⟩
    · unfold New
      rw [Fintype.card_sum,Fintype.card_subtype_compl (fun u => u = v),
        Fintype.card_subtype_eq,Fintype.card_fin,ih.order]
      omega
    · rw [code_trunc]
      obtain ⟨σ,fr⟩ := frame_exists s hA
      exact ⟨_,lift_valid hA fr 0⟩
    · rw [code_trunc]
      exact next_counts ih.counts s (cover ih.cubic) ih.obstruction

end FiveCDC.Graph
