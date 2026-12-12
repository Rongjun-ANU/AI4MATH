-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Components
namespace FiveCDC
variable {V E : Type} {G : Code E} {A : Lab E} {p : Port → E}

/-- An explicit four-slot definition, allowing empty even sets. -/
def HasFour (G : Code E) := ∃ b : Fin 4 → Bits E,
  (∀ i, G.even (b i)) ∧ ∀ e,
    (b 0 e).toNat + (b 1 e).toNat + (b 2 e).toNat + (b 3 e).toNat = 2

theorem no_four_iff (G : Code E) : NoFour G ↔ ¬ HasFour G := by
  constructor
  · rintro n ⟨b,h,t⟩
    let a : Lab E := fun i => if q : i.val < 4 then b ⟨i.val,q⟩ else zeroB
    have v : Valid G a := by
      constructor
      · intro i; unfold a; split
        · exact h _
        · exact G.nil
      · intro e; exact two_eq.mpr (t e)
    exact n _ v 4 rfl
  · intro n a v i hi
    let σ : Equiv.Perm Col := Equiv.swap 4 i
    have h : Valid G (a ∘ σ) := Same.valid ⟨σ,fun _ => rfl⟩ v
    apply n
    refine ⟨fun k => (a ∘ σ) k.castSucc, fun k => h.1 _,fun e => ?_⟩
    have q := two_eq.mp (h.2 e)
    have zero : (a ∘ σ) 4 e = false := by simp [σ,hi,zeroB]
    simp only [weight5,zero,Bool.toNat_false,Nat.add_zero] at q
    exact q

-- Exactly one face passes through each unordered corner. Thus the vertex
-- link has the three corners of a triangle, each occurring once.
theorem local_link (v : Valid G A) (s : Star G p) (a b : Port) (h : a ≠ b) :
    ∃! i, A i (p a) = true ∧ A i (p b) = true := by
  obtain ⟨σ,f⟩ := frame_exists s v
  have q : ∀ a b : Port, a ≠ b → ∃ i, patternB i a = true ∧ patternB i b = true ∧
      ∀ j, patternB j a = true → patternB j b = true → j = i := by decide
  obtain ⟨i,r,t,u⟩ := q a b h
  refine ⟨σ i, ⟨by rw [f,r],by rw [f,t]⟩,?_⟩
  intro k hk
  obtain ⟨j,rfl⟩ := σ.surjective k
  rw [f,f] at hk
  exact congrArg σ (u j hk.1 hk.2)

-- Hamming weight two after adding e_i + e_j, without fixing the other slots.
def toggle (r : Bits Col) (i j : Col) (k : Col) :=
  if k = i ∨ k = j then !(r k) else r k

theorem eligible : ∀ a b c d e : Bool, ∀ i j : Col, i ≠ j →
    let r : Bits Col := fun k => match k.val with
      | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
    weight5 r = 2 → (weight5 (toggle r i j) = 2 ↔ (r i ^^ r j) = true) := by decide +kernel

theorem flow_step {r : Bits Col} (h : Two r) (i j : Col) (n : i ≠ j) :
    Two (toggle r i j) ↔ (r i ^^ r j) = true := by
  have e : (fun k : Col => match k.val with
      | 0 => r 0 | 1 => r 1 | 2 => r 2 | 3 => r 3 | _ => r 4) = r := by
    funext k; fin_cases k <;> rfl
  have t := eligible (r 0) (r 1) (r 2) (r 3) (r 4) i j n
  dsimp only at t
  rw [e] at t
  have u := t (two_eq.mp h)
  fin_cases i <;> fin_cases j <;> exact two_eq.trans u

theorem flower_arithmetic {m l : ℕ} (h : 5 * l = 12 * m) :
    5 ∣ m ∧ l = 12 * m / 5 := by omega
theorem next_flower {m l : ℕ} (h : 5 * l = 12 * m) (u : m % 2 = 1) (a : m > 5) :
    15 ≤ m ∧ (m = 15 → l = 36) := by
  have q := (flower_arithmetic h).1
  omega
theorem flower_euler : (20 : ℤ) - 30 + 5 = -5 ∧ 2 - (-5 : ℤ) = 7 := by decide
end FiveCDC
