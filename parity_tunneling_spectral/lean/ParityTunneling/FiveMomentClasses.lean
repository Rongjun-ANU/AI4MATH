import ParityTunneling.FiveMomentTransfer
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Compress the 80 word-and-phase states for the conditioned first moment.
The four columns distinguish the two minority-spoke geometries and the
two compatible phases. Incompatible phases contribute zero to the caps. -/
namespace ParityTunneling.FiveMoment
open Tait.Nanotube Tait.Nanotube.Connectivity GradedWindows Matrix
abbrev Four := Fin 4
private def classes : Array Nat := Array.ofFn (n:=80) fun i =>
  let s := terminal false 1
  if s i>0 then 0 else
    let paths := (matrix false *ᵥ s) i
    if paths=4 then 2 else if paths=8 then (if (matrix true *ᵥ s) i=8 then 1 else 3) else 4
def basis : Matrix State Four Nat := fun i c => if classes[i.val]! = c.val then 1 else 0
def transition : Matrix Four Four Nat := !![0,8,4,8; 8,0,8,4; 4,8,8,12; 8,4,12,8]
def insertion : Matrix Four Four Nat := !![0,8,4,4; 8,0,4,4; 4,4,4,16; 4,4,16,4]
def residueFor (extra high : Bool) : Residue :=
  if extra then (if high then 2 else 0) else (if high then 3 else 1)
def boundary (extra high : Bool) : Four → Nat :=
  if extra then (if high then ![0,2,0,2] else ![2,0,2,0]) else
    (if high then ![0,1,0,0] else ![1,0,0,0])

private theorem compress (b : Bool) : matrix b * basis=basis * (if b then insertion else transition) := by
  ext i j
  exact (by native_decide : ∀ (b : Bool) (i : State) (j : Four), (matrix b * basis) i j =
    (basis * (if b then insertion else transition)) i j) b i j
private theorem caps (e h : Bool) : terminal e (residueFor e h)=basis *ᵥ boundary e h := by
  funext i; exact (by native_decide : ∀ (e h : Bool) (i : State),
    terminal e (residueFor e h) i=(basis *ᵥ boundary e h) i) e h i

def mass4 (n : Nat) := counts n ᵥ* basis
def marks4 (n : Nat) := moments n ᵥ* basis
theorem initial4 : mass4 0=![2,0,0,0] ∧ marks4 0=0 := by
  constructor
  · rw [mass4,initial.1]; funext i
    exact (by native_decide : ∀ i : Four, (start ᵥ* basis) i=(![2,0,0,0] : Four → Nat) i) i
  · simp [marks4,initial.2]
theorem step4 (n : Nat) : mass4 (n+1)=mass4 n ᵥ* transition ∧
    marks4 (n+1)=marks4 n ᵥ* transition + mass4 n ᵥ* insertion := by
  simp only [mass4,marks4,step_counts,step_moments,Matrix.add_vecMul,Matrix.vecMul_vecMul,compress,ite_true,
    Bool.false_eq_true,ite_false,and_self]
theorem closed4 (e h : Bool) (n : Nat) :
    population e (residueFor e h) n=dotProduct (mass4 n) (boundary e h) ∧
    totalMoment e (residueFor e h) n=dotProduct (marks4 n) (boundary e h) := by
  obtain ⟨a,b⟩ := closed e (residueFor e h) n
  simpa only [caps,Matrix.dotProduct_mulVec,mass4,marks4] using And.intro a b
end ParityTunneling.FiveMoment
