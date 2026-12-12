-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Completion

-- A retained flip per nontarget completion suffices, even in a union with
-- an arbitrary second move relation and after projecting away layer order.
namespace SnarkCovers.Completion
open Relation
set_option autoImplicit false
variable {E V X : Type}
abbrev Remainder (E : Type) := Fin 4 → Mark E
variable (I : V → E → Prop) (pack : Remainder E → Mark E → X)
    (target : Remainder E → Mark E) (keep : Remainder E → Mark E → E → Prop)
    (extra : X → X → Prop)

def fullMoves (a b : X) :=
  extra a b ∨ ∃ w x y, ordinaryFive I w x ∧ ordinaryFive I w y ∧
    connected I x y ∧ pack w x = a ∧ pack w y = b

def retained (a b : X) :=
  extra a b ∨ ∃ w x i, ordinaryFive I w x ∧ x i ≠ target w i ∧ keep w x i ∧
    pack w x = a ∧ pack w (splice I x (target w) i) = b

theorem reductions [Fintype E]
    (goal : ∀ w x, ordinaryFive I w x → ordinaryFive I w (target w))
    (choose : ∀ w x, ordinaryFive I w x → x ≠ target w →
      ∃ i, x i ≠ target w i ∧ keep w x i) (a b : X) :
    EqvGen (fullMoves I pack extra) a b ↔ EqvGen (retained I pack target keep extra) a b := by
  have lift {P Q : X → X → Prop} (h : ∀ u v, P u v → EqvGen Q u v)
      (e : EqvGen P a b) : EqvGen Q a b := by
    induction e with
    | rel u v p => exact h u v p
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ l r => exact .trans _ _ _ l r
  constructor
  · apply lift
    rintro u v (h|⟨w,x,y,hx,hy,_,rfl,rfl⟩)
    · exact .rel _ _ (Or.inl h)
    refine same_component (pack w) _ ((fifth_iff hx.1).mp (goal w x hx)) ?_
      ((fifth_iff hx.1).mp hx) ((fifth_iff hx.1).mp hy)
    intro z hz ne
    have ord := (fifth_iff hx.1).mpr hz
    obtain ⟨i,g,p⟩ := choose w z ord ne
    exact ⟨i,g,Or.inr (Or.inr ⟨w,z,i,ord,g,p,rfl,rfl⟩)⟩
  · apply lift
    rintro u v (h|⟨w,x,i,hx,g,_,rfl,rfl⟩)
    · exact .rel _ _ (Or.inl h)
    have ord := fifth_iff (I := I) (x := splice I x (target w) i) hx.1
    have hy := ord.mpr (preserves ((fifth_iff hx.1).mp hx)
      ((fifth_iff hx.1).mp (goal w x hx)) i)
    exact .rel _ _ (Or.inr ⟨w,x,_,hx,hy,splice_flip I g,rfl,rfl⟩)

end SnarkCovers.Completion
