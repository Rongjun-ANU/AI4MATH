-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Family
set_option autoImplicit false
namespace Cyclic
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : Net V}

def changed (r : P) (f g : V → Z) (v : V) := zv (f v) r ≠ zv (g v) r
-- Count once at the positive end of the first flow.
def edges (r : P) (f g : V → Z) :=
  (univ.filter fun v => changed r f g v ∧ (f v).2 = true).card

theorem edgeCount (h : Painted G) (r : P) {f g : V → Z}
    (hf : Valid G ZR f) (hg : Valid G ZR g)
    (p : ∀ v, (f v).1 ≠ (g v).1) (l : ∀ v, r ≠ (f v).1) (k : ∀ v, r ≠ (g v).1) :
    cost ZR f g = 2 * edges r f g := by
  let t := fun v => (G.link (v,r)).1
  have e (v) : G.link (v,r) = (t v,r) := Prod.ext rfl (h v r)
  have inv (v) : t (t v) = v := by
    have z := G.inv (v,r)
    rw [e v,e (t v)] at z
    exact congrArg Prod.fst z
  have sign (v) : (f (t v)).2 = !(f v).2 ∧ (g (t v)).2 = !(g v).2 := by
    have a := hf v r
    have b := hg v r
    rw [e v] at a b
    exact ⟨((zpair _ _ _ _).mp a).2 (l v),((zpair _ _ _ _).mp b).2 (k v)⟩
  have char (v) : changed r f g v ↔ (f v).2 ≠ (g v).2 := by
    simp [changed,zv,l v,k v,unit]
    cases (f v).2 <;> cases (g v).2 <;> decide
  have other (v) : changed r f g (t v) ↔ changed r f g v := by
    rw [char,char,(sign v).1,(sign v).2]
    simp
  let S := univ.filter (changed r f g)
  let pos := fun v => (f v).2 = true
  have equal : (S.filter pos).card = (S.filter fun v => ¬pos v).card := by
    apply card_bij (fun v _ => t v)
    · intro v hv
      simp [S,pos,other,(sign v).1] at *
      exact hv
    · intro v _ w _ he
      exact (inv v).symm.trans ((congrArg t he).trans (inv w))
    · intro v hv
      refine ⟨t v,?_,inv v⟩
      simpa [S,pos,other,(sign v).1] using hv
  have total : cost ZR f g = S.card := by
    unfold cost
    congr 1
    ext v
    simp only [S,mem_filter,mem_univ,true_and,char]
    exact (branched (f v) (g v)).trans (and_iff_right (p v))
  rw [total,← card_filter_add_card_filter_not (s := S) pos,← equal,Nat.two_mul]
  simp only [S,filter_filter,edges,pos]

theorem edgeRecurrence (h : Painted G) (r : P) {f g : V → Z}
    (hf : Valid G ZR f) (hg : Valid G ZR g)
    (p : ∀ v, (f v).1 ≠ (g v).1) (l : ∀ v, r ≠ (f v).1) (k : ∀ v, r ≠ (g v).1) :
    edges r (up f) (up g) + edges r f g = Fintype.card V := by
  have a : Painted (tri G) := by
    rintro ⟨v,i⟩ j
    by_cases e : i = j
    · subst j; simp [tri,wire,h v i]
    · simp [tri,wire,e]
  have b := edgeCount h r hf hg p l k
  have c := edgeCount a r (expand hf) (expand hg) (fun v => p v.1) (fun v => l v.1) (fun v => k v.1)
  have d := crossRecurrence p
  omega
end
end Cyclic
