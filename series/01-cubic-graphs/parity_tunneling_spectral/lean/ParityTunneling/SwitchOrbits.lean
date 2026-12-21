import ParityTunneling.Truncation

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Determine exactly when two switches on prescribed supports give the same
vertex after the global permutation of the three color names. -/
namespace ParityTunneling.SwitchOrbits
open Tait ParityTunneling.Truncation
private def transposition (o : Color) : Frame := (⟨1,5,2⟩ : Triple Frame).get o
private def localSwap (o : Color) (active : Bool) (f : Frame) := if active then permute (transposition o) f else f
def applySwitch (o : Color) (A : V → Bool) (x : V → Frame) (v : V) := localSwap o (A v) (x v)

private theorem same_pair_test : ∀ (o : Color) (σ x y : Frame) (a b c d : Bool),
    localSwap o b x=permute σ (localSwap o a x) → localSwap o d y=permute σ (localSwap o c y) →
    (a==b)=(c==d) := by decide
private theorem different_pair_test : ∀ (o p : Color) (σ x y : Frame) (a b c d : Bool), o≠p →
    localSwap p b x=permute σ (localSwap o a x) → localSwap p d y=permute σ (localSwap o c y) →
    a=c ∧ b=d := by native_decide

/-- Switching two distinct cycles of one color pair coincides in the
quotient exactly when the two cycles exhaust the entire factor. -/
theorem same_pair_iff {V : Type} (o : Color) (x : V → Frame) (A B : V → Bool) :
    SameOrbit (applySwitch o A x) (applySwitch o B x) ↔
      A=B ∨ B=(fun v => !(A v)) := by
  constructor
  · rintro ⟨σ,h⟩
    by_cases same : A=B
    · exact Or.inl same
    · have ex : ∃ v, A v≠B v := Classical.byContradiction
        (fun e => same (funext (fun v => Classical.byContradiction (fun ne => e ⟨v,ne⟩))))
      obtain ⟨u,ne⟩ := ex
      right
      funext v
      have bits := same_pair_test o σ (x u) (x v) (A u) (B u) (A v) (B v) (h u) (h v)
      cases a : A u <;> cases b : B u <;> cases c : A v <;> cases d : B v <;> simp_all
  · rintro (rfl|rfl)
    · exact ⟨0,fun v => (by decide : ∀ f : Frame, f=permute 0 f) _⟩
    · exact ⟨transposition o,fun v =>
        (by decide : ∀ (i : Color) (a : Bool) (f : Frame),
          localSwap i (!a) f=permute (transposition i) (localSwap i a f)) o (A v) (x v)⟩

/-- Two different color pairs always give distinct quotient neighbors
when the first chosen cycle is a proper nonempty support. -/
theorem different_pairs {V : Type} {o p : Color} (ne : o≠p) (x : V → Frame) (A B : V → Bool)
    (active : ∃ v, A v=true) (inactive : ∃ v, A v=false) :
    ¬SameOrbit (applySwitch o A x) (applySwitch p B x) := by
  obtain ⟨a,ha⟩ := active
  obtain ⟨b,hb⟩ := inactive
  rintro ⟨σ,h⟩
  have eq := (different_pair_test o p σ (x a) (x b) _ _ _ _ ne (h a) (h b)).1
  rw [ha,hb] at eq
  contradiction
end ParityTunneling.SwitchOrbits
