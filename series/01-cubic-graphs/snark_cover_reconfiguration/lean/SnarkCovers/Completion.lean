-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Graph

/-! A flip certificate for a fixed remainder of an ordinary cover, on any
finite edge set. Each completion may choose any one component of its
difference from the same target. The proof permits repeated layers. -/

set_option autoImplicit false
namespace SnarkCovers.Completion
open Finset Relation
noncomputable section
open scoped Classical
variable {V E : Type} (I : V → E → Prop)
abbrev Mark (E : Type) := E → Bool
def perfect (x : Mark E) := ∀ v, ∃! e, I v e ∧ x e = true
def covers (req : E → Prop) (x : Mark E) :=
  perfect I x ∧ ∀ e, req e → x e = true

def adj (x y : Mark E) (a b : E) :=
  x a ≠ y a ∧ x b ≠ y b ∧ ∃ v, I v a ∧ I v b
def connected (x y : Mark E) :=
  (∃ e, x e ≠ y e) ∧ ∀ a b, x a ≠ y a → x b ≠ y b → EqvGen (adj I x y) a b
def splice (x y : Mark E) (a : E) : Mark E :=
  fun e => if EqvGen (adj I x y) a e then y e else x e

variable {I} {x y : Mark E} {a b : E} {req : E → Prop}

theorem diff_mem (h : EqvGen (adj I x y) a b) : x a ≠ y a ↔ x b ≠ y b := by
  induction h with
  | rel _ _ p => exact iff_of_true p.1 p.2.1
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ g h => exact g.trans h

theorem changed (h : x a ≠ y a) :
    x b ≠ splice I x y a b ↔ EqvGen (adj I x y) a b := by
  unfold splice
  split
  · rename_i g; exact iff_of_true ((diff_mem g).mp h) g
  · rename_i g; simp [g]

theorem local_splice (v : V) (x y : Mark E) (a : E) (I : V → E → Prop) :
    (∀ e, I v e → splice I x y a e = x e) ∨ (∀ e, I v e → splice I x y a e = y e) := by
  by_cases g : ∃ e, I v e ∧ x e ≠ y e ∧ EqvGen (adj I x y) a e
  · obtain ⟨e,he,c,d⟩ := g
    right
    intro f hf
    unfold splice
    by_cases h : x f = y f
    · simp [h]
    · exact ite_eq_left (EqvGen.trans _ _ _ d (.rel e f ⟨c,h,v,he,hf⟩))
  · left
    intro f hf
    unfold splice
    split
    · rename_i h
      exact (of_not_not fun p => g ⟨f,hf,p,h⟩).symm
    · rfl

theorem preserves (hx : covers I req x) (hy : covers I req y) (a : E) :
    covers I req (splice I x y a) := by
  constructor
  · intro v
    have keep (z : Mark E) (p : perfect I z) (h : ∀ e, I v e → splice I x y a e = z e) :
        ∃! e, I v e ∧ splice I x y a e = true := by
      obtain ⟨e,⟨he,ze⟩,u⟩ := p v
      exact ⟨e,⟨he,(h e he).trans ze⟩,fun f hf =>
        u f ⟨hf.1,(h f hf.1).symm.trans hf.2⟩⟩
    exact (local_splice v x y a I).elim (keep x hx.1) (keep y hy.1)
  · intro e he; simp [splice,hx.2 e he,hy.2 e he]

theorem splice_flip (I : V → E → Prop) (h : x a ≠ y a) :
    connected I x (splice I x y a) := by
  have reach {b} (hb : EqvGen (adj I x y) a b) :
      EqvGen (adj I x (splice I x y a)) a b := by
    suffices lift : ∀ i j, EqvGen (adj I x y) i j → EqvGen (adj I x y) a i →
        EqvGen (adj I x (splice I x y a)) i j from lift a b hb (.refl _)
    intro i j p
    induction p with
    | rel i j p =>
      intro q
      exact .rel _ _ ⟨(changed h).mpr q,(changed h).mpr (.trans _ _ _ q (.rel i j p)),p.2.2⟩
    | refl => exact fun _ => .refl _
    | symm i j p ih => exact fun q => .symm _ _ (ih (.trans _ _ _ q (.symm i j p)))
    | trans i j l p _ ih ik => exact fun q => .trans _ _ _ (ih q) (ik (.trans _ _ _ q p))
  exact ⟨⟨a,(changed h).mpr (.refl _)⟩,fun i j hi hj =>
    .trans _ _ _ (.symm _ _ (reach ((changed h).mp hi))) (reach ((changed h).mp hj))⟩

variable [Fintype E]
def distance (x y : Mark E) := (univ.filter fun e => x e ≠ y e).card

theorem decreases (I : V → E → Prop) (h : x a ≠ y a) :
    distance (splice I x y a) y < distance x y := by
  apply card_lt_card
  constructor
  · intro i hi
    simp only [mem_filter,mem_univ,true_and] at *
    intro e; apply hi; simp [splice,e]
  · intro hsub
    have q := (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ _,h⟩))).2
    exact q (ite_eq_left (EqvGen.refl a))

-- A projection may collapse a permutation of layers to a loop.
theorem to_target {X : Type} (f : Mark E → X) (R : X → X → Prop)
    (hy : covers I req y)
    (move : ∀ z, covers I req z → z ≠ y → ∃ i, z i ≠ y i ∧
        (f z = f (splice I z y i) ∨ R (f z) (f (splice I z y i))))
    (hx : covers I req x) : EqvGen R (f x) (f y) := by
  generalize hm : distance x y = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases he : x = y
    · rw [he]; exact .refl _
    obtain ⟨i,hi,step⟩ := move x hx he
    have d := decreases I hi
    rw [hm] at d
    have rest := ih _ d (preserves hx hy i) rfl
    rcases step with e|p
    · rwa [e]
    · exact .trans _ _ _ (.rel _ _ p) rest

theorem same_component {X : Type} (f : Mark E → X) (R : X → X → Prop)
    {t : Mark E} (ht : covers I req t)
    (move : ∀ z, covers I req z → z ≠ t → ∃ i, z i ≠ t i ∧
        (f z = f (splice I z t i) ∨ R (f z) (f (splice I z t i))))
    (hx : covers I req x) (hy : covers I req y) : EqvGen R (f x) (f y) :=
  .trans _ _ _ (to_target f R ht move hx) (.symm _ _ (to_target f R ht move hy))

def flip (I : V → E → Prop) (req : E → Prop) (s t : Mark E) :=
  covers I req s ∧ covers I req t ∧ connected I s t

theorem path (hx : covers I req x) (hy : covers I req y) :
    EqvGen (flip I req) x y := by
  apply to_target id _ hy _ hx
  intro z hz ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact ⟨i,hi,Or.inr ⟨hz,preserves hz hy _,splice_flip I hi⟩⟩

def required (w : Fin 4 → Mark E) (e : E) := ∀ j, w j e ≠ true
def ordinaryFive (I : V → E → Prop) (w : Fin 4 → Mark E) (z : Mark E) :=
  (∀ j, perfect I (w j)) ∧ perfect I z ∧ ∀ e, z e = true ∨ ∃ j, w j e = true

omit [Fintype E] in
theorem fifth_iff {w : Fin 4 → Mark E} (hw : ∀ j, perfect I (w j)) :
    ordinaryFive I w x ↔ covers I (required w) x := by
  constructor
  · rintro ⟨_,h,c⟩
    exact ⟨h,fun e r => (c e).resolve_right (fun ⟨j,g⟩ => r j g)⟩
  · rintro ⟨h,c⟩
    exact ⟨hw,h,fun e => or_iff_not_imp_right.mpr fun no => c e fun j u => no ⟨j,u⟩⟩

theorem fifth_path {w : Fin 4 → Mark E} (hx : ordinaryFive I w x)
    (hy : ordinaryFive I w y) : EqvGen (flip I (required w)) x y :=
  path ((fifth_iff hx.1).mp hx) ((fifth_iff hy.1).mp hy)

end
end SnarkCovers.Completion
