import SnarkRank.Domain
import SnarkRank.Parity
import SnarkRank.Instances
/-! Definition 1.1, K4, and the Petersen rank-one witness.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank
open Bl
namespace Colour
variable {m : Nat}

def complementOf (f : Fin m → Hue) (c : Hue) : BitVec m :=
  (BitVec.ofBoolListLE (List.ofFn fun i => f i != c)).cast (by simp)

theorem complementOf_bit (f : Fin m → Hue) (c : Hue) (i : Fin m) :
    (complementOf f c).getLsbD i.val = (f i != c) := by
  simp only [complementOf,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

theorem regularStars (ss : List (Star m)) : (ambient ss).Regular := by
  constructor
  · intro x h s hs
    have t := h s hs
    simp only [meets,star,Bool.and_eq_true] at t ⊢
    exact ⟨t.1,rfl⟩
  · intro x y hx hy s hs
    have add : ∀ (a b c d e f : Bool), star false a b c → star false d e f →
        star false (a ^^ d) (b ^^ e) (c ^^ f) := by decide
    change meets false (x ^^^ y) s = true
    simp only [meets,BitVec.getLsbD_xor]
    exact add _ _ _ _ _ _ (hx s hs) (hy s hs)

theorem colourable_no_rank {ss : List (Star m)} (d : Delete ss 0) (r : Nat) :
    ¬(ambient ss).Admits r := by
  obtain ⟨f,bad,paint,del,h⟩ := d
  have nz (i : Fin m) : f i ≠ 3 := by
    have e : bad = [] := List.length_eq_zero_iff.mp (by omega)
    intro he
    simpa [e] using del _ he
  have localOK : ∀ a b c v : Hue, proper a b c → a ≠ 3 → b ≠ 3 → c ≠ 3 → v ≠ 3 →
      star true (a != v) (b != v) (c != v) = true := by unfold proper OK; decide
  have factor (c : Hue) (hc : c ≠ 3) : (ambient ss).factor (complementOf f c) := by
    intro s hs
    simp only [meets,complementOf_bit]
    exact localOK _ _ _ _ (paint _ hs) (nz _) (nz _) (nz _) hc
  apply (ambient ss).no_quotient (regularStars ss) 0 (by intro s _; simp [meets,star])
    (by change 0 ^^^ (0 : BitVec m) = 0; simp)
  refine ⟨complementOf f 0,complementOf f 1,complementOf f 2,factor 0 (by decide),factor 1 (by decide),
    factor 2 (by decide),?_⟩
  change complementOf f 0 ^^^ complementOf f 1 ^^^ complementOf f 2 = 0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have t : ∀ a : Hue, a ≠ 3 → ((a != 0) ^^ (a != 1) ^^ (a != 2)) = false := by decide
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_xor,complementOf_bit f 0 ⟨i,hi⟩,
    complementOf_bit f 1 ⟨i,hi⟩,complementOf_bit f 2 ⟨i,hi⟩]
  simpa using t _ (nz ⟨i,hi⟩)
end Colour

namespace Examples
open Colour Domain

def K4 : List (Star 6) := [(0,1,2),(0,3,4),(1,3,5),(2,4,5)]
theorem K4_infinite (r : Nat) : ¬(ambient K4).Admits r := by
  apply colourable_no_rank
  refine ⟨fun i => [0,1,2,2,1,0].getD i.val 3,[],?_,?_,by decide⟩
  · unfold Paints proper OK
    decide
  · decide

private theorem k4f (x : BitVec 6) :
    (ambient K4).factor x ↔ x = 30 ∨ x = 45 ∨ x = 51 := by
  change (∀ s ∈ K4, meets true x s = true) ↔ _
  decide +revert

theorem K4_critical : Avoids (ambient K4) 2 ∧ ∀ r, Avoids (ambient K4) r → 2 ≤ r := by
  constructor
  · refine ⟨fun x => x.extractLsb' 0 2,fun _ _ _ _ => BitVec.extractLsb'_xor,?_⟩
    rintro _ ne ⟨a,b,c,ha,hb,hc,rfl⟩
    rcases (k4f _).mp ha with rfl|rfl|rfl <;>
      rcases (k4f _).mp hb with rfl|rfl|rfl <;>
      rcases (k4f _).mp hc with rfl|rfl|rfl <;> first | decide | exact (ne rfl).elim
  · rintro r ⟨f,lin,h⟩
    have t (a : BitVec 6) (ha : a = 30 ∨ a = 45 ∨ a = 51) : f a ≠ 0 := by
      have g := (k4f _).mpr ha
      exact h a (by rcases ha with rfl|rfl|rfl <;> decide)
        ⟨a,a,a,g,g,g,by change a ^^^ a ^^^ a = a; simp⟩
    have x := t 30 (by decide)
    have y := t 45 (by decide)
    have z := t 51 (by decide)
    have l : f 51 = f 30 ^^^ f 45 :=
      lin 30 45 ((regularStars _).1 _ ((k4f _).mpr (by decide)))
        ((regularStars _).1 _ ((k4f _).mpr (by decide)))
    rw [l] at z
    match r with
    | 0 => exact (x (by exact BitVec.eq_of_getLsbD_eq (by intros; omega))).elim
    | 1 =>
      have impossible : ∀ a b : BitVec 1, a ≠ 0 → b ≠ 0 → a ^^^ b ≠ 0 → False := by decide
      exact (impossible _ _ x y z).elim
    | _+2 => omega

open HomologicalSnark.Presentation Census
theorem petersen : P10.HasRank 1 := by
  refine ⟨by decide,⟨P10.formMap [[0,3,6,9,12]],?_⟩,fun _ h _ => h⟩
  have complete := (exactEnumeration P10 (by decide +kernel)).2
  apply forms_give_upper_bound _ (fun x => (complete x).mpr)
  have t : (enumerateFactors P10.stars).all (fun x =>
    linearForms [[0,3,6,9,12]] x == 1) := by decide +kernel
  intro a ha b hb c hc
  rw [beq_iff_eq.mp (List.all_eq_true.mp t _ ha),beq_iff_eq.mp (List.all_eq_true.mp t _ hb),
    beq_iff_eq.mp (List.all_eq_true.mp t _ hc)]
  decide
end Examples
end SnarkRank
