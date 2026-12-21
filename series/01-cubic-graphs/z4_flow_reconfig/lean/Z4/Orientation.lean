-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import Z4.Core
set_option autoImplicit false
namespace Cyclic
open scoped Classical
noncomputable section

-- The two matchings on darts can also be infinite.
private theorem shade {D : Type} (a b : D → D)
    (ia : Function.Involutive a) (ib : Function.Involutive b)
    (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x) :
    ∃ c : D → Bool, (∀ x, c (a x) = !c x) ∧ (∀ x, c (b x) = !c x) := by
  let t := a ∘ b
  have inv (x) : t (b (t x)) = b x := by simp [t,Function.comp_def,ia _,ib _]
  have no (n : Nat) (x : D) : t^[n] x ≠ b x := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      match n with
      | 0 => exact (fb x).symm
      | 1 => exact fa (b x)
      | n+2 =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ← inv x]
        exact fun h => ih n (by omega) (t x) ((ia.injective.comp ib.injective) h)
  let O := fun x y => (∃ n : Nat, t^[n] x = y) ∨ (∃ n : Nat, t^[n] y = x)
  have shift (x) : O (t x) = O x := by
    funext y
    apply propext
    constructor
    · rintro (⟨n,h⟩ | ⟨_|n,h⟩)
      · exact .inl ⟨n+1, by rw [Function.iterate_succ_apply,h]⟩
      · exact .inl ⟨1,h.symm⟩
      · rw [Function.iterate_succ_apply'] at h
        exact .inr ⟨n,(ia.injective.comp ib.injective) h⟩
    · rintro (⟨_|n,h⟩ | ⟨n,h⟩)
      · exact .inr ⟨1,congrArg t h.symm⟩
      · exact .inl ⟨n,by rw [Function.iterate_succ_apply] at h; exact h⟩
      · exact .inr ⟨n+1,by rw [Function.iterate_succ_apply',h]⟩
  have sep (x) : O x ≠ O (b x) := by
    intro h
    have hx : O x (b x) := by rw [h]; exact .inl ⟨0,rfl⟩
    rcases hx with ⟨n,e⟩ | ⟨n,e⟩
    · exact no n x e
    · exact no n (b x) (by rw [ib]; exact e)
  let pair := fun x (o : D → Prop) => O x = o ∨ O (b x) = o
  have ex (x) : ∃ o, pair x o := ⟨O x, .inl rfl⟩
  let c := fun x => decide (O x = Classical.choose (ex x))
  have swap (x y) (h : O y = O (b x)) (k : O (b y) = O x) : c y = !c x := by
    have ep : pair y = pair x := by funext o; simp only [pair,h,k,or_comm]
    have eq : Classical.choose (ex y) = Classical.choose (ex x) := by
      generalize_proofs e₁ e₂
      revert e₁
      rw [ep]
      intros
      rfl
    have ch := Classical.choose_spec (ex x)
    unfold c
    rw [eq,h]
    rcases ch with u | u
    · rw [← u]; simp [(sep x).symm]
    · rw [← u]; simp [sep x]
  refine ⟨c,fun x => swap x (a x) ?_ ?_,fun x => swap x (b x) rfl (by rw [ib])⟩
  · simpa [t,ib _] using shift (b x)
  · simpa [t,ia _,ib _] using (shift (b (a x))).symm

def third (i j : P) : P := ⟨(3 - (i.val + j.val)%3)%3,by omega⟩

theorem thirdFacts : ∀ i j : P, i ≠ j →
    third i j ≠ i ∧ third i j ≠ j ∧ third i (third i j) = j ∧
    third j i = third i j ∧ ∀ k : P, k ≠ i → k ≠ j → k = third i j := by decide

variable {V : Type}
def Matching (G : Net V) (m : V → P) :=
  ∀ v i, let d := G.link (v,i)
         i = m v ↔ d.2 = m d.1

structure Orient (G : Net V) (m : V → P) where
  out : V → P → Bool
  edge : ∀ v i, i ≠ m v → let d := G.link (v,i); out d.1 d.2 = !out v i
  turn : ∀ v i, i ≠ m v → out v (third (m v) i) = !out v i

theorem orient (G : Net V) (m : V → P) (hm : Matching G m) :
    Nonempty (Orient G m) := by
  let D := {d : V × P // d.2 ≠ m d.1}
  let a : D → D := fun d => ⟨G.link d.val, mt (hm d.val.1 d.val.2).mpr d.property⟩
  let b : D → D := fun d =>
    ⟨(d.val.1,third (m d.val.1) d.val.2), (thirdFacts _ _ d.property.symm).1⟩
  have ia : Function.Involutive a := fun x => Subtype.ext (G.inv _)
  have ib : Function.Involutive b := fun x =>
    Subtype.ext (Prod.ext rfl (thirdFacts _ _ x.property.symm).2.2.1)
  have fa : ∀ x, a x ≠ x := fun x h => G.free _ (congrArg Subtype.val h)
  have fb : ∀ x, b x ≠ x := fun x h =>
    (thirdFacts _ _ x.property.symm).2.1 (congrArg (fun y : D => y.val.2) h)
  obtain ⟨c,ca,cb⟩ := shade a b ia ib fa fb
  refine ⟨⟨fun v i => if h : i ≠ m v then c ⟨(v,i),h⟩ else false, ?_, ?_⟩⟩
  · intro v i h
    dsimp only
    rw [dite_eq_left h, dite_eq_left (mt (hm v i).mpr h)]
    exact ca ⟨(v,i),h⟩
  · intro v i h
    rw [dite_eq_left h,dite_eq_left (thirdFacts _ _ h.symm).1]
    exact cb ⟨(v,i),h⟩
end
end Cyclic
