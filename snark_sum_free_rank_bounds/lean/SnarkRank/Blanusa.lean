import SnarkRank.Upper
import SnarkRank.Case10
import SnarkRank.Case12
import SnarkRank.Case13
import SnarkRank.Case14
import SnarkRank.Case20
import SnarkRank.Case22
import SnarkRank.Case23
import SnarkRank.Case24

/-! Theorem 1.3 and Lemma 3.2. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/
namespace SnarkRank.Bl
open Model
def family (second : Bool) (k : Nat) := graph second (k-2)

theorem localRanks : (localModel false).HasRank 5 ∧ (localModel true).HasRank 6 :=
  ⟨⟨by decide,upper1,Case10.lower⟩,⟨by decide,upper2,Case20.lower⟩⟩

theorem two : (family false 2).HasRank 4 ∧ (family true 2).HasRank 5 :=
  ⟨⟨by decide,shortUpper1,Case12.lower⟩,⟨by decide,shortUpper2,Case22.lower⟩⟩

theorem reflection (s : Bool) {k r} (hk : 2 ≤ k) :
    (family s (k+2)).Admits r → (family s k).Admits r := by
  unfold family
  rw [show k+2-2 = k-2+2 by omega]
  exact reflected

theorem plateaux (k : Nat) (large : 3 ≤ k) :
    (family false k).HasRank 5 ∧ (family true k).HasRank 6 :=
  ⟨propagate false 5 (by decide) upper1 Case13.lower Case14.lower (k-2) (by omega),
   propagate true 6 (by decide) upper2 Case23.lower Case24.lower (k-2) (by omega)⟩

theorem restriction {m : Nat} (ss : List (Star m)) (s b : Bool) (e : Fin 29 → Fin m)
    (copy : ∀ a ∈ localStars s, relabel e a ∈ ss)
    (x : BitVec m) (h : ∀ a ∈ ss, meets b x a = true) : valid s b (restrictTo e x) := by
  apply (stars_ok s b _).mp
  intro a ha
  simpa only [meets,relabel,restrictBit] using h _ (copy a ha)

theorem universal {m r : Nat} {ss : List (Star m)} {s} (e : Fin 29 → Fin m)
    (copy : ∀ a ∈ localStars s, relabel e a ∈ ss)
    (h : (localModel s).Admits r) : (ambient ss).Admits r :=
  (ambient ss).pull (localModel s) (restrictTo e) (restriction ss s false e copy)
    (restriction ss s true e copy) (fun x y _ _ => restrictAdd e x y) h

theorem first_bound {m} {ss : List (Star m)} (e : Fin 29 → Fin m)
    (copy : ∀ a ∈ localStars false, relabel e a ∈ ss) : (ambient ss).Admits 5 :=
  universal e copy upper1

theorem second_bound {m} {ss : List (Star m)} (e : Fin 29 → Fin m)
    (copy : ∀ a ∈ localStars true, relabel e a ∈ ss) : (ambient ss).Admits 6 :=
  universal e copy upper2
end SnarkRank.Bl
