-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Iteration
namespace FiveCDC.Graph

variable {V E : Type}
abbrev Stars (V E : Type) := V → Port → E
def hit (L : Stars V E) (v : V) (e : E) := ∃ a, L v a = e
def code (L : Stars V E) : Code E where
  even x := ∀ v, (x (L v 0) ^^ x (L v 1) ^^ x (L v 2)) = false
  nil := fun _ => rfl
  plus := by
    intro x y hx hy a
    exact (show ∀ a b c d e f : Bool, (a ^^ b ^^ c) = false → (d ^^ e ^^ f) = false →
      ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f)) = false by decide) _ _ _ _ _ _ (hx a) (hy a)
theorem star (L : Stars V E) (v : V) : Star (code L) (L v) := fun _ h => h v

def avoids (p : Port → E) (e : E) := ∀ i, p i ≠ e
structure Cubic (L : Stars V E) : Prop where
  slots : ∀ v, Function.Injective (L v)
  ends : ∀ e, ∃ u v, u ≠ v ∧ ∀ w, hit L w e ↔ w = u ∨ w = v
  unique : ∀ u v e f, u ≠ v → hit L u e → hit L v e → hit L u f → hit L v f → e = f

abbrev New (v : V) := {u : V // u ≠ v} ⊕ Port
def trunc (L : Stars V E) (v : V) : Stars (New v) (Up E)
  | .inl u => Sum.inl ∘ L u.val
  | .inr i => corner (L v) i
def collapse (v : V) : New v → V
  | .inl u => u.val
  | .inr _ => v

variable {L : Stars V E} {v : V}

theorem incidence_old {u : {w : V // w ≠ v}} {e : E} :
    hit (trunc L v) (.inl u) (.inl e) ↔ hit L u.val e := by simp [hit,trunc]
theorem incidence_fresh {i : Port} {e : E} :
    hit (trunc L v) (.inr i) (.inl e) ↔ L v i = e := by
  constructor
  · rintro ⟨a,h⟩
    fin_cases a
    · exact Sum.inl.inj h
    · contradiction
    · contradiction
  · intro h; exact ⟨0,congrArg Sum.inl h⟩
theorem incidence_none {u : {w : V // w ≠ v}} {e : Port} :
    ¬hit (trunc L v) (.inl u) (.inr e) := by simp [hit,trunc]
theorem incidence_internal {i e : Port} :
    hit (trunc L v) (.inr i) (.inr e) ↔ i ≠ e := by
  constructor
  · rintro ⟨a,h⟩ rfl
    fin_cases a
    · contradiction
    · exact (show ∀ a : Port, a+1 ≠ a by decide) i (Sum.inr.inj h)
    · exact (show ∀ a : Port, a+2 ≠ a by decide) i (Sum.inr.inj h)
  · intro h
    fin_cases i <;> fin_cases e <;> first | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | contradiction

theorem cover (c : Cubic L) : Covered (code L) := by
  intro e
  obtain ⟨u,_,_,h⟩ := c.ends e
  exact ⟨L u, star L u, (h u).mpr (.inl rfl)⟩
theorem other (c : Cubic L) {e : E} (h : hit L v e) :
    ∃ u, u ≠ v ∧ hit L u e := by
  obtain ⟨a,b,n,k⟩ := c.ends e
  rcases (k v).mp h with rfl|rfl
  · exact ⟨b,n.symm,(k b).mpr (.inr rfl)⟩
  · exact ⟨a,n,(k a).mpr (.inl rfl)⟩

-- This proves both directions of contraction, including empty supports.
theorem code_trunc (L : Stars V E) (v : V) :
    code (trunc L v) = expand (code L) (L v) := by
  have ext : ∀ (a b : Code (Up E)), a.even = b.even → a = b := by
    rintro ⟨f,_,_⟩ ⟨g,_,_⟩ (h : f = g); subst g; rfl
  apply ext
  funext x
  apply propext
  constructor
  · intro h
    have q : ∀ a b c d e f : Bool, (a ^^ e ^^ f) = false →
        (b ^^ f ^^ d) = false → (c ^^ d ^^ e) = false →
        (a ^^ b ^^ c) = false ∧ e = (b ^^ (a ^^ d)) ∧
        f = (c ^^ (a ^^ d)) ∧ d = (a ^^ (a ^^ d)) := by decide
    obtain ⟨k,he,hf,hd⟩ := q (down x (L v 0)) (down x (L v 1)) (down x (L v 2))
      (x (.inr 0)) (x (.inr 1)) (x (.inr 2)) (h (.inr 0)) (h (.inr 1)) (h (.inr 2))
    constructor
    · intro w
      by_cases eq : w = v
      · subst w; exact k
      exact h (.inl ⟨w,eq⟩)
    · refine ⟨down x (L v 0) ^^ x (.inr 0), fun i => ?_⟩
      fin_cases i
      · exact hd
      · exact he
      · exact hf
  · rintro h (u|a)
    · exact h.1 u.val
    · exact corner_star (star L v) a x h

theorem cubic_trunc (c : Cubic L) (v : V) : Cubic (trunc L v) := by
  constructor
  · rintro (u|a) i j h
    · exact c.slots _ (Sum.inl.inj h)
    · have ne : a + 1 ≠ a + 2 := (show ∀ b : Port, b+1 ≠ b+2 by decide) a
      fin_cases i <;> fin_cases j <;> first | rfl | contradiction |
        exact False.elim (ne (Sum.inr.inj h)) | exact False.elim (ne (Sum.inr.inj h.symm))
  · rintro (e|a)
    · by_cases hv : hit L v e
      · obtain ⟨w,nw,hw⟩ := other c hv
        obtain ⟨u,z,n,h⟩ := c.ends e
        have eq (t : V) : hit L t e ↔ t = w ∨ t = v := by
          rw [h] at hw hv ⊢
          grind
        obtain ⟨i,rfl⟩ := hv
        refine ⟨.inl ⟨w,nw⟩,.inr i,by simp,?_⟩
        rintro (t|j)
        · rw [incidence_old,eq]; simp [t.property,Subtype.ext_iff]
        · rw [incidence_fresh,(c.slots _).eq_iff]; simp
      · obtain ⟨a,b,ab,h⟩ := c.ends e
        have av : a ≠ v := fun e => hv ((h v).mpr (.inl e.symm))
        have bv : b ≠ v := fun e => hv ((h v).mpr (.inr e.symm))
        refine ⟨.inl ⟨a,av⟩,.inl ⟨b,bv⟩,by simp [Subtype.ext_iff,ab],?_⟩
        rintro (t|j)
        · rw [incidence_old,h]; simp [Subtype.ext_iff]
        · rw [incidence_fresh]; simp [show L v j ≠ e from fun k => hv ⟨j,k⟩]
    · refine ⟨.inr (a+1),.inr (a+2),?_,?_⟩
      · exact fun h => (show ∀ b : Port, b+1 ≠ b+2 by decide) a (Sum.inr.inj h)
      rintro (t|j)
      · simp [incidence_none]
      · rw [incidence_internal]; simp only [Sum.inr.injEq]
        exact (show ∀ a j : Port, j ≠ a ↔ j = a+1 ∨ j = a+2 by decide) a j
  · rintro (u|i) (w|j) (e|a) (f|b) n h k r t <;>
      simp only [incidence_internal,incidence_none,incidence_fresh,incidence_old,
        ne_eq,Sum.inr.injEq,Sum.inl.injEq] at *
    · exact c.unique _ _ _ _ (fun e => n (Subtype.ext e)) h k r t
    · exact k.symm.trans t
    · exact h.symm.trans r
    · exact h.symm.trans r
    · exact False.elim (n (c.slots _ (h.trans k.symm)))
    · exact False.elim (n (c.slots _ (r.trans t.symm)))
    · exact (show ∀ i j a b : Port, i ≠ j → i ≠ a → j ≠ a → i ≠ b → j ≠ b → a = b
        by decide) i j a b n h k r t

end FiveCDC.Graph
