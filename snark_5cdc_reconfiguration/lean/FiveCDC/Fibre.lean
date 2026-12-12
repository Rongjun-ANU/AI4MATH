-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Star
namespace FiveCDC
variable {E : Type} {G : Code E} {p : Port → E} {A : Lab E}
variable {B : Lab (Up E)} {σ : Equiv.Perm Col}

def contract (B : Lab (Up E)) : Lab E := fun i => down (B i)
def straight (p : Port → E) (B : Lab (Up E)) :=
  ∀ i a, B i (.inr a) = contract B i (p a)
def tag (t : Fin 3) (i : Col) : Bool :=
  decide (t ≠ 0 ∧ ((t = 1 ∧ i ≠ 4) ∨ (t = 2 ∧ i ≠ 3)))
def liftLab (p : Port → E) (A : Lab E) (σ : Equiv.Perm Col) (t : Fin 3) : Lab (Up E) :=
  fun i => patch p (A i) (tag t (σ.symm i))

theorem contract_valid (v : Valid (expand G p) B) : Valid G (contract B) :=
  ⟨fun i => (v.1 i).1,fun e => v.2 (.inl e)⟩
theorem expand_noFour (n : NoFour G) : NoFour (expand G p) :=
  fun _ v i e => n _ (contract_valid v) i (congrArg down e)
theorem contract_lift (p : Port → E) (A : Lab E) (σ : Equiv.Perm Col) (t : Fin 3) :
    contract (liftLab p A σ t) = A := rfl

def weight5 (r : Bits Col) :=
  (r 0).toNat + (r 1).toNat + (r 2).toNat + (r 3).toNat + (r 4).toNat
theorem two_eq {r : Bits Col} : Two r ↔ weight5 r = 2 := by
  have h : (Finset.univ : Finset Col) = {0,1,2,3,4} := by decide
  unfold Two weight5
  rw [h]
  simp; omega

private def five (a b c d e : Bool) (i : Col) : Bool :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

set_option maxHeartbeats 3000000 in
private theorem local_table (f : Bits Col) :
    (∀ a : Port, weight5 (fun i => patternB i a ^^ f i) = 2) ↔
    ∃ t : Fin 3, ∀ i : Col, f i = tag t i := by
  have H : ∀ b c d e g : Bool,
      (∀ a : Port, weight5 (fun i => patternB i a ^^ five b c d e g i) = 2) ↔
      ∃ t : Fin 3, ∀ i : Col, five b c d e g i = tag t i := by decide +kernel
  have h : f = five (f 0) (f 1) (f 2) (f 3) (f 4) := by funext i; fin_cases i <;> rfl
  exact h.symm ▸ H (f 0) (f 1) (f 2) (f 3) (f 4)

theorem lift_valid (v : Valid G A) (fr : Frame p A σ) (t : Fin 3) :
    Valid (expand G p) (liftLab p A σ t) := by
  constructor
  · exact fun i => ⟨v.1 i, tag t (σ.symm i),fun _ => rfl⟩
  rintro (e|a)
  · exact v.2 e
  · have H := two_eq.mpr ((local_table (tag t)).mpr ⟨t,fun _ => rfl⟩ a)
    have h := H.perm σ.symm
    unfold Frame at fr
    simpa only [liftLab,patch,← fr,Equiv.apply_symm_apply] using h

theorem lift_exhaust (v : Valid (expand G p) B) (fr : Frame p (contract B) σ) :
    ∃ t, B = liftLab p (contract B) σ t := by
  choose f hf using fun i => (v.1 i).2
  have h : ∀ a : Port, weight5 (fun i => patternB i a ^^ f (σ i)) = 2 := by
    intro a
    have h' (i : Col) : B (σ i) (.inr a) = (patternB i a ^^ f (σ i)) :=
      (hf (σ i) a).trans (congrArg (· ^^ f (σ i)) (fr i a))
    simpa only [h'] using two_eq.mp ((v.2 (.inr a)).perm σ)
  obtain ⟨t,ht⟩ := (local_table (f ∘ σ)).mp h
  refine ⟨t,?_⟩
  funext i u
  cases u with
  | inl e => rfl
  | inr a =>
    have t' := ht (σ.symm i)
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at t'
    rw [hf,t']; rfl

theorem lift_inj {t u : Fin 3} (h : liftLab p A σ t = liftLab p A σ u) : t = u := by
  have eq (i : Col) : tag t i = tag u i := by
    have q := congrFun (congrFun h (σ i)) (.inr 0)
    simpa [liftLab,patch] using q
  exact (show ∀ a b : Fin 3, (∀ i : Col, tag a i = tag b i) → a = b by decide) t u eq

theorem lift_separate (inj : Function.Injective A) {t u : Fin 3}
    (h : Same (liftLab p A σ t) (liftLab p A σ u)) : t = u := by
  obtain ⟨τ,h⟩ := h
  apply lift_inj (A := A) (p := p) (σ := σ)
  funext i
  have eq : i = τ i := inj (congrArg down (h i))
  exact (congrArg (liftLab p A σ t) eq).trans (h i).symm

theorem lift_straight {t : Fin 3} : straight p (liftLab p A σ t) ↔ t = 0 := by
  constructor
  · intro h
    have hz : tag t 0 = false := by
      have q := h (σ 0) 0
      simp [contract,liftLab,patch,down] at q
      cases he : A (σ 0) (p 0) <;> simpa [he] using q
    exact (show ∀ u : Fin 3, tag u 0 = false → u = 0 by decide) t hz
  · rintro rfl; intro i a
    simp [liftLab,contract,patch,tag,down]

theorem triangle_switch (fr : Frame p A σ) :
    Move (expand G p) (liftLab p A σ 1) (σ 3) (σ 4) triangle ∧
    flip (liftLab p A σ 1) (σ 3) (σ 4) triangle = liftLab p A σ 2 := by
  unfold Frame at fr
  constructor
  · refine ⟨triangle_circuit G p,?_⟩
    rintro (e|a) he
    · contradiction
    · simp [diff,addB,liftLab,patch,fr,tag,patternB]
  · funext i u
    obtain ⟨k,rfl⟩ := σ.surjective i
    cases u with
    | inl e => rfl
    | inr a =>
      by_cases h : k = 3
      · simp [h,flip,triangle,liftLab,patch,fr,tag,patternB]
      by_cases g : k = 4
      · simp [g,flip,triangle,liftLab,patch,fr,tag,patternB]
      rw [flip_other (σ.injective.ne h) (σ.injective.ne g)]
      simp [liftLab,patch,h,g,tag]

end FiveCDC
