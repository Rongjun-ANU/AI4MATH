/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Evaluation
import JFlat.SplitField

/-! Turn the executable scalar operations into a concrete field.
The array index at zero in finv is unused and is not an inverse. -/
namespace JFlat

structure Scalar64 where
  code : Fin 64
deriving DecidableEq

namespace Scalar64
def word (n : ℕ) : Scalar64 := ⟨⟨n % 64, Nat.mod_lt _ (by decide)⟩⟩
def val (x : Scalar64) := x.code.val

instance : Zero Scalar64 := ⟨word 0⟩
instance : One Scalar64 := ⟨word 1⟩
instance : Add Scalar64 := ⟨fun x y => word (x.val ^^^ y.val)⟩
instance : Mul Scalar64 := ⟨fun x y => word (fmul x.val y.val)⟩
instance : Neg Scalar64 := ⟨id⟩
instance : Inv Scalar64 := ⟨fun x => if x = 0 then 0 else word (finv x.val)⟩

def iterate (x : Scalar64) : ℕ → Scalar64
  | 0 => 1
  | n+1 => iterate x n * x

abbrev Laws :=
  (∀ a b c : Fin 64, let x := mk a; let y := mk b; let z := mk c
    x + y + z = x + (y + z) ∧ x * y * z = x * (y * z) ∧ x * (y+z) = x*y + x*z) ∧
  (∀ a b : Fin 64, let x := mk a; let y := mk b
    x*y = y*x ∧ (x+y).val = (x.val ^^^ y.val) ∧ (x*y).val = fmul x.val y.val ∧
    scale x.val y.val = fmul x.val y.val) ∧
  (∀ a : Fin 64, let x := mk a
    0+x = x ∧ -x+x = 0 ∧ 1*x = x ∧ (x ≠ 0 → x*x⁻¹ = 1 ∧ (x⁻¹).val = finv x.val) ∧
    (word 2 * x).val = ztimes x.val ∧
    ∀ n : Fin 22, (iterate x n.val).val = fpow x.val n.val) ∧
  (0 : Scalar64)⁻¹ = 0 ∧ (0:Scalar64) ≠ 1 ∧
  iterate (word 2) 6 = word 2 + 1 ∧ word 59 * word 59 = word 59 + 1 ∧
  (∀ a : Fin 64, word a.val = 0 ∨ ∃ j : Fin 63, word a.val = iterate (word 2) j.val)

theorem scalar_replay : Laws := by native_decide

instance : Field Scalar64 :=
  let h := scalar_replay
  Field.ofMinimalAxioms Scalar64
    (fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => (h.1 a b c).1)
    (fun ⟨a⟩ => (h.2.2.1 a).1)
    (fun ⟨a⟩ => (h.2.2.1 a).2.1)
    (fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => (h.1 a b c).2.1)
    (fun ⟨a⟩ ⟨b⟩ => (h.2.1 a b).1)
    (fun ⟨a⟩ => (h.2.2.1 a).2.2.1)
    (fun ⟨a⟩ u => ((h.2.2.1 a).2.2.2.1 u).1)
    h.2.2.2.1
    (fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => (h.1 a b c).2.2)
    ⟨0,1,h.2.2.2.2.1⟩

theorem power (x : Scalar64) (n : ℕ) : iterate x n = x^n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [iterate,ih,pow_succ]

theorem primitive :
    (word 2)^6 = word 2 + 1 ∧ ∀ x : Scalar64, x ≠ 0 → ∃ j : Fin 63, x = (word 2)^j.val := by
  refine ⟨by rw [← power]; exact scalar_replay.2.2.2.2.2.1,?_⟩
  rintro ⟨a⟩ ha
  have e : word a.val = mk a := by simp [word,Nat.mod_eq_of_lt a.isLt]
  have t := scalar_replay.2.2.2.2.2.2.2 a
  rw [e] at t
  obtain ⟨j,hj⟩ := t.resolve_left ha
  exact ⟨j,hj.trans (power _ _)⟩

def roots : Disk.Roots Scalar64 := ⟨word 59,by decide,scalar_replay.2.2.2.2.2.2.1⟩

theorem arithmetic (x y : Scalar64) :
    (x+y).val = (x.val ^^^ y.val) ∧ (x*y).val = fmul x.val y.val ∧
    scale x.val y.val = (x*y).val ∧
    (x ≠ 0 → (x⁻¹).val = finv x.val) ∧ (word 2 * x).val = ztimes x.val ∧
    ∀ n < 22, (x^n).val = fpow x.val n := by
  obtain ⟨_,u,v,z⟩ := scalar_replay.2.1 x.code y.code
  obtain ⟨_,_,_,k,m,t⟩ := scalar_replay.2.2.1 x.code
  exact ⟨u,v,z.trans v.symm,fun hx => (k hx).2,m,fun n hn => by
    rw [← power]; exact t ⟨n,hn⟩⟩

end Scalar64
end JFlat
