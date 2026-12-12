-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import SnarkCovers.Completion

set_option autoImplicit false
namespace SnarkCovers.Completion
open Relation
open scoped Classical
variable {V E : Type} {I : V → E → Prop} {x y : Mark E} {a : E}

-- At a changed incidence there is exactly one other changed edge and
-- that edge belongs to the other matching.
private theorem opposite_true (hx : perfect I x) (hy : perfect I y) {v : V}
    (ha : I v a) (u : x a = true) (w : y a = false) :
    ∃! b, I v b ∧ b ≠ a ∧ x b ≠ y b ∧ x b = y a ∧ y b = x a := by
  obtain ⟨b,⟨i,h⟩,p⟩ := hy v
  obtain ⟨c,_,q⟩ := hx v
  have ne : b ≠ a := by intro e; subst b; simp [w] at h
  have t : x b = false := by
    cases g : x b
    · rfl
    · exact (ne ((q b ⟨i,g⟩).trans (q a ⟨ha,u⟩).symm)).elim
  refine ⟨b,⟨i,ne,by simp [t,h],t.trans w.symm,h.trans u.symm⟩,?_⟩
  exact fun d hd => p d ⟨hd.1,hd.2.2.2.2.trans u⟩

theorem opposite (hx : perfect I x) (hy : perfect I y) {v : V}
    (ha : I v a) (ne : x a ≠ y a) :
    ∃! b, I v b ∧ b ≠ a ∧ x b ≠ y b := by
  have find {s t : Mark E} (hs : perfect I s) (ht : perfect I t)
      (u : s a = true) (w : t a = false) : ∃! b, I v b ∧ b ≠ a ∧ s b ≠ t b := by
    obtain ⟨b,⟨i,n,h,_,_⟩,p⟩ := opposite_true hs ht ha u w
    refine ⟨b,⟨i,n,h⟩,?_⟩
    rintro d ⟨j,m,g⟩
    obtain ⟨c,_,q⟩ := hs v
    have l : s d = false := by
      cases e : s d
      · rfl
      · exact (m ((q d ⟨j,e⟩).trans (q a ⟨ha,u⟩).symm)).elim
    apply p
    exact ⟨j,m,g,l.trans w.symm,by cases r : t d <;> simp_all⟩
  cases u : x a <;> cases w : y a
  · exact (ne (u.trans w.symm)).elim
  · simpa only [ne_comm (a := y _)] using find hy hx w u
  · exact find hx hy u w
  · exact (ne (u.trans w.symm)).elim

def swapOn (s : E → Bool) (x y : Mark E) : Mark E :=
  fun e => if s e then y e else x e

theorem undo (s : E → Bool) (x y : Mark E) :
    swapOn s (swapOn s x y) (swapOn s y x) = x ∧
    swapOn s (swapOn s y x) (swapOn s x y) = y := by
  constructor <;> funext e <;> cases h : s e <;> simp [swapOn,h]

-- The minimum-index test discards only one orientation of a proper switch.
theorem orient (id : Mark E → Nat) (inj : Function.Injective id)
    (s : E → Bool) (u : ∃ i, x i ≠ y i ∧ s i = true) (v : ∃ j, x j ≠ y j ∧ s j = false) :
    min (id x) (id y) ≠ min (id (swapOn s x y)) (id (swapOn s y x)) := by
  obtain ⟨i,hi,si⟩ := u
  obtain ⟨j,hj,sj⟩ := v
  have neq (a b : Mark E) (e : E) (h : a e ≠ b e) : id a ≠ id b :=
    fun q => h (congrFun (inj q) e)
  have a := neq x (swapOn s x y) i (by simpa [swapOn,si] using hi)
  have b := neq y (swapOn s x y) j (by simpa [swapOn,sj] using hj.symm)
  have c := neq x (swapOn s y x) j (by simpa [swapOn,sj] using hj)
  have d := neq y (swapOn s y x) i (by simpa [swapOn,si] using hi.symm)
  omega

end SnarkCovers.Completion
