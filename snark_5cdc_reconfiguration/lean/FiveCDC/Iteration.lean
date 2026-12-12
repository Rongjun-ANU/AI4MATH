-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Quotients
import Mathlib.Data.Nat.Choose.Basic

namespace FiveCDC
open scoped Classical
noncomputable section
variable {E : Type} {G : Code E} {p : Port → E}

/-- Degree-three stars after expansion. The columns 1 and 2 are the two internal
edges at vertex a. Fin 3 subscripts are read cyclically. -/
def corner (p : Port → E) (a : Port) (k : Port) : Up E :=
  match k.val with
  | 0 => .inl (p a)
  | 1 => .inr (a + 1)
  | _ => .inr (a + 2)

theorem corner_star (s : Star G p) (a : Port) : Star (expand G p) (corner p a) := by
  rintro x ⟨h,d,hx⟩
  change (down x (p a) ^^ x (.inr (a+1)) ^^ x (.inr (a+2))) = false
  rw [hx,hx]
  have k := s _ h
  have e : ∀ a b c d : Bool, (a ^^ b ^^ c) = false →
      (a ^^ (b ^^ d) ^^ (c ^^ d)) = false ∧
      (b ^^ (c ^^ d) ^^ (a ^^ d)) = false ∧
      (c ^^ (a ^^ d) ^^ (b ^^ d)) = false := by decide
  obtain ⟨r,t,u⟩ := e _ _ _ d k
  fin_cases a
  · exact r
  · exact t
  · exact u

theorem expand_covered (s : Star G p) (cov : Covered G) : Covered (expand G p) := by
  rintro (e|a)
  · obtain ⟨q,sq,b,rfl⟩ := cov e
    exact ⟨Sum.inl ∘ q,fun x hx => sq (down x) hx.1,b,rfl⟩
  · refine ⟨_,corner_star s (a+2),1,?_⟩
    fin_cases a <;> rfl

variable [Fintype E]

def frequency (G : Code E) (m : ℕ) : ℕ :=
  ∑ k : Cluster G, if size k = m then 1 else 0

theorem frequency_step (s : Star G p) (cov : Covered G) (n : NoFour G) (m : ℕ) :
    frequency (expand G p) m =
      frequency G m + ∑ k : Cluster G, if size k + size k = m then 1 else 0 := by
  unfold frequency
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (split_bijective s)),
    Fintype.sum_prod_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_bool]
  change (if size (splitC s (k,true)) = m then 1 else 0) +
      (if size (splitC s (k,false)) = m then 1 else 0) = _
  simp [split_size s cov n]

structure Counts (G : Code E) [Fintype E] (t : ℕ) : Prop where
  states : total G = 50 * 3^t
  components : kappa G = 2^(t+1)
  sizes : ∀ r, frequency G (25 * 2^r) = 2 * Nat.choose t r
  exhaustive : ∀ k : Cluster G, ∃ r ≤ t, size k = 25 * 2^r

theorem next_counts {t : ℕ} (h : Counts G t) (s : Star G p) (cov : Covered G) (n : NoFour G) :
    Counts (expand G p) (t+1) := by
  constructor
  · rw [triple_total s cov n, h.states,Nat.pow_succ,← Nat.mul_assoc 50,Nat.mul_comm 3]
  · rw [double_kappa s,h.components,Nat.pow_succ 2 (t+1),Nat.mul_comm 2]
  · intro r
    rw [frequency_step s cov n, h.sizes]
    cases r with
    | zero =>
      have no (k : Cluster G) : size k + size k ≠ 25 := by omega
      simp [no]
    | succ r =>
      have f (k : Cluster G) : size k + size k = 25 * 2^(r+1) ↔ size k = 25 * 2^r := by
        rw [Nat.pow_succ,← Nat.mul_assoc]; omega
      simp_rw [f]
      change _ + frequency G _ = _
      rw [h.sizes,Nat.choose_succ_succ,Nat.mul_add,Nat.add_comm]
  · intro u
    obtain ⟨⟨k,b⟩,rfl⟩ := (split_bijective s).2 u
    obtain ⟨r,lr,q⟩ := h.exhaustive k
    rw [split_size s cov n,q]
    cases b
    · refine ⟨r+1,by omega,?_⟩
      simp only [Bool.false_eq_true,↓reduceIte,Nat.pow_succ,← Nat.mul_assoc]; omega
    · exact ⟨r,by omega,by simp⟩

/-- Each step may choose any marked star in the current code. -/
inductive Expansions {F : Type} [Fintype F] (G₀ : Code F) : {D : Type} → [Fintype D] → Code D → ℕ → Prop
  | start : Expansions G₀ G₀ 0
  | more {D : Type} [Fintype D] {H : Code D} {t : ℕ} {q : Port → D} :
      Expansions G₀ H t → Star H q → Expansions G₀ (expand H q) (t+1)

theorem iterated {F : Type} [Fintype F] {G₀ : Code F} {t : ℕ}
    (cov : Covered G₀) (n : NoFour G₀) (init : Counts G₀ 0)
    (g : Expansions G₀ G t) : Covered G ∧ NoFour G ∧ Counts G t := by
  induction g with
  | start => exact ⟨cov,n,init⟩
  | more _ s ih =>
    obtain ⟨a,b,c⟩ := ih
    exact ⟨expand_covered s a,expand_noFour b,next_counts c s a b⟩

end
end FiveCDC
