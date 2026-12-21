-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Radix
namespace FiveCDC.Parallel
open Graph
variable {n m k : Nat} {L : Stars (Fin n) (Fin m)}

-- Every branch has two ports at the same vertex. Every other unknown is
-- forced by the evenness constraint. Rank certificates prevent circularity.
structure Plan (n m k : Nat) where
  root : Fin n
  rank : Fin m → Nat
  pivot : Fin m → Fin n
  gate : Fin k → Fin n
  a : Fin k → Port
  b : Fin k → Port
  plane : Fin m → Col → Nat

def seed (w : Nat) (a : Port) (i : Col) := if patternB i a then ones w else 0
def Plan.ok (P : Plan n m k) (L : Stars (Fin n) (Fin m)) :=
  (∀ j, P.a j ≠ P.b j) ∧
  (∀ a i, P.plane (L P.root a) i = seed (6^k) a i) ∧
  (∀ j i, P.plane (L (P.gate j) (P.b j)) i = pick k j (P.plane (L (P.gate j) (P.a j))) i) ∧
  (∀ e, (∃ a, L P.root a = e) ∨
    (∃ j, L (P.gate j) (P.b j) = e ∧ P.rank (L (P.gate j) (P.a j)) < P.rank e) ∨
    let v := P.pivot e
    (∃ a, L v a = e ∧ ∀ b, b ≠ a → P.rank (L v b) < P.rank e) ∧
    ∀ i, P.plane (L v 0) i ^^^ P.plane (L v 1) i ^^^ P.plane (L v 2) i = 0)
instance (P : Plan n m k) (L : Stars (Fin n) (Fin m)) : Decidable (P.ok L) :=
  by unfold Plan.ok; infer_instance

abbrev Matrix (E : Type) := E → Col → Nat
def read {E : Type} (C : Matrix E) (r : Nat) : Lab E := fun i e => (C e i).testBit r
variable {P : Plan n m k} {A : Lab (Fin m)}
theorem coverRows (h : P.ok L) (v : Valid (code L) A)
    (a : ∀ i b, A i (L P.root b) = patternB i b) :
    ∃ r < 6^k, read P.plane r = A := by
  have force (u : Fin n) (b c : Port) (s : b ≠ c) :
      Two (addB (fun i => A i (L u b)) (fun i => A i (L u c))) := by
    obtain ⟨d,w⟩ := (show ∀ b c : Port, b ≠ c → ∃ d : Port, ∀ x : Bits Port,
      (x 0 ^^ x 1 ^^ x 2) = false → (x b ^^ x c) = x d from by decide +kernel) b c s
    have e : addB (fun i => A i (L u b)) (fun i => A i (L u c)) =
        (fun i => A i (L u d)) := funext fun i => w (fun b => A i (L u b)) (v.1 i u)
    rw [e]; exact v.2 _
  have f (j : Fin k) := choose_gate _ _ (v.2 (L (P.gate j) (P.a j)))
    (v.2 (L (P.gate j) (P.b j))) (force _ _ _ (h.1 j))
  obtain ⟨r,t,s⟩ := rows k (fun j => (f j).choose)
  have z (d : Nat) (e : Fin m) (q : P.rank e < d) : ∀ i, (P.plane e i).testBit r = A i e := by
    induction d generalizing e with
    | zero => omega
    | succ d ih =>
      intro i
      rcases h.2.2.2 e with ⟨b,rfl⟩|⟨j,rfl,u⟩|⟨⟨b,g,w⟩,p⟩
      · rw [h.2.1,a]; unfold seed
        cases patternB i b <;> simp [bit_ones,t]
      · rw [h.2.2.1,pick_spec t _ _ (f j).choose (fun x => s x j),
          funext (ih _ (lt_of_lt_of_le u (Nat.le_of_lt_succ q))),(f j).choose_spec]
      · let u := P.pivot e
        let X := fun b => (P.plane (L u b) i).testBit r ^^ A i (L u b)
        have y : (X 0 ^^ X 1 ^^ X 2) = false := by
          have y := congrArg (fun x : Nat => x.testBit r) (p i)
          simp only [Nat.testBit_xor,Nat.zero_testBit] at y
          exact (show ∀ a b c d e f : Bool, (a ^^ b ^^ c) = false → (d ^^ e ^^ f) = false →
            ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f)) = false by decide) _ _ _ _ _ _ y (v.1 i u)
        have dx (j) (l : j ≠ b) : X j = false := by
          exact (show ∀ x y : Bool, x = y → (x ^^ y) = false by decide) _ _
            (ih _ (lt_of_lt_of_le (w j l) (Nat.le_of_lt_succ q)) i)
        have o : X b = false := by
          fin_cases b
          · simpa [dx 1 (by decide),dx 2 (by decide)] using y
          · simpa [dx 0 (by decide),dx 2 (by decide)] using y
          · simpa [dx 0 (by decide),dx 1 (by decide)] using y
        change (_ ^^ _) = false at o
        unfold u at o
        rw [g] at o
        exact (show ∀ x y : Bool, (x ^^ y) = false → x = y by decide) _ _ o
  exact ⟨r,t,funext fun i => funext fun e => z _ e (Nat.lt_succ_self _) i⟩
end FiveCDC.Parallel
