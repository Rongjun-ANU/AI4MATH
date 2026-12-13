import SnarkRank.Examples
/-! Binary triples and Tait colourings in the same star model.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Colour
open Bl
variable {m : Nat} {ss : List (Star m)}

private def missing (a b : Bool) : Hue := if !a then 0 else if !b then 1 else 2

private theorem turn : ∀ a b c d e f g h i : Bool,
    star true a b c → star true d e f → star true g h i →
    (a ^^ d ^^ g) = false → (b ^^ e ^^ h) = false → (c ^^ f ^^ i) = false →
    proper (missing a d) (missing b e) (missing c f) := by
  unfold proper OK
  decide +kernel

theorem tripleOfColour (d : Delete ss 0) : (ambient ss).Forbidden 0 := by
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
  refine ⟨complementOf f 0,complementOf f 1,complementOf f 2,factor 0 (by decide),factor 1 (by decide),
    factor 2 (by decide),?_⟩
  change complementOf f 0 ^^^ complementOf f 1 ^^^ complementOf f 2 = 0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have t : ∀ a : Hue, a ≠ 3 → ((a != 0) ^^ (a != 1) ^^ (a != 2)) = false := by decide
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_xor,complementOf_bit f 0 ⟨i,hi⟩,
    complementOf_bit f 1 ⟨i,hi⟩,complementOf_bit f 2 ⟨i,hi⟩]
  simpa using t _ (nz ⟨i,hi⟩)

theorem colourOfTriple (h : (ambient ss).Forbidden 0) : Delete ss 0 := by
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := h
  change x ^^^ y ^^^ z = 0 at eq
  have bits (i : Fin m) :
      (x.getLsbD i.val ^^ y.getLsbD i.val ^^ z.getLsbD i.val) = false := by
    have e := congrArg (fun a : BitVec m => a.getLsbD i.val) eq
    simpa using e
  refine ⟨fun i => missing (x.getLsbD i.val) (y.getLsbD i.val),[],?_,?_,by simp⟩
  · intro s hs
    exact turn _ _ _ _ _ _ _ _ _ (hx _ hs) (hy _ hs) (hz _ hs)
      (bits s.1) (bits s.2.1) (bits s.2.2)
  · intro i h
    have t : ∀ a b, missing a b ≠ 3 := by decide
    exact (t _ _ h).elim

theorem tait (ss : List (Star m)) : Delete ss 0 ↔ (ambient ss).Forbidden 0 :=
  ⟨tripleOfColour,colourOfTriple⟩

theorem finite_iff (ss : List (Star m)) : (∃ r, (ambient ss).Admits r) ↔ ¬Delete ss 0 := by
  constructor
  · rintro ⟨r,yes⟩ h
    exact colourable_no_rank h r yes
  · intro no
    refine ⟨m,id,fun _ _ _ _ => rfl,?_⟩
    intro a b c ha hb hc eq
    exact no (colourOfTriple ⟨a,b,c,ha,hb,hc,eq⟩)
end SnarkRank.Colour
