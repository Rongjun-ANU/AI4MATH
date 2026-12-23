import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Shared definitions for SATG 02-A1

The interval is represented by `Fin L`: index `i` denotes the integer
`L + i + 1`.  Thus the compact product of closed unit discs is part of the
input type, rather than an external boundedness assumption.
-/

open scoped BigOperators ComplexConjugate
open Complex

namespace SATG

noncomputable section

set_option autoImplicit false

/-- Use one choice of equality for the finite character sums throughout SATG. -/
scoped instance characterDecidableEq (p : ℕ) : DecidableEq (DirichletCharacter ℂ p) :=
  Classical.decEq _

/-- A complex number in the closed unit disc. -/
abbrev UnitDisc := Metric.closedBall (0 : ℂ) 1

/-- One leg of bounded complex weights on `I = {L+1, …, 2L}`. -/
abbrev Weight (L : ℕ) := Fin L → UnitDisc

/-- Exact data for the finite core. -/
structure Data where
  L : ℕ
  p : ℕ
  h : ZMod p
  hL : 0 < L
  hp : p.Prime
  h2L : 2 * L < p
  hh : h ≠ 0

namespace Data

variable (d : Data)

/-- `N = p-1`, as a natural number. -/
def N : ℕ := d.p - 1

instance neZeroP : NeZero d.p := ⟨d.hp.ne_zero⟩
instance factPrime : Fact d.p.Prime := ⟨d.hp⟩

/-- The integer in `I` represented by a finite index. -/
def intervalIndex (i : Fin d.L) : ℕ := d.L + i.val + 1

/-- The corresponding residue modulo `p`. -/
def intervalResidue (i : Fin d.L) : ZMod d.p := intervalIndex d i

/-- The standard positive additive phase `e_p(x)`. -/
def expP (x : ZMod d.p) : ℂ := ZMod.stdAddChar x

/-- The concrete signed trilinear exponential sum. -/
def trilinearSum (u v w : Weight d.L) : ℂ :=
  ∑ i, ∑ j, ∑ k, (u i : ℂ) * (v j : ℂ) * (w k : ℂ) *
    expP d (d.h * intervalResidue d i * intervalResidue d j * intervalResidue d k)

/-- The full set of moduli obtained from the compact product of weight discs. -/
def admissibleNorms : Set ℝ :=
  Set.range (fun t : Weight d.L × Weight d.L × Weight d.L =>
    ‖trilinearSum d t.1 t.2.1 t.2.2‖)

/-- `Q` is the maximum over the whole admissible product. -/
def Q : ℝ := sSup (admissibleNorms d)

/-- The elementary comparison scale `L³ / √(p-1)`. -/
def Q0 : ℝ := (d.L : ℝ) ^ 3 / Real.sqrt (d.N : ℝ)

/-- The normalised maximum, with the manuscript's real exponent `3/2`. -/
def M : ℝ := Q d / (d.L : ℝ) ^ (3 / 2 : ℝ)

/-- Character transform `D_a(χ)`. -/
def D (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) : ℂ :=
  ∑ i, (a i : ℂ) * χ (intervalResidue d i)

/-- Normalised character transform `x_a(χ) = D_a(χ)/L`. -/
def x (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) : ℂ :=
  D d a χ / (d.L : ℂ)

/-- The coefficient `c_χ` in the character expansion. -/
def charCoefficient (χ : DirichletCharacter ℂ d.p) : ℂ :=
  ((d.N : ℂ)⁻¹) * ∑ r : (ZMod d.p)ˣ,
    expP d (d.h * (r : ZMod d.p)) * (starRingEnd ℂ) (χ (r : ZMod d.p))

/-- Mean-square distance with one fixed character and phase. -/
def phaseDistance (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) (ζ : Circle) : ℝ :=
  (d.L : ℝ)⁻¹ * ∑ i, ‖(a i : ℂ) - (ζ : ℂ) *
    (starRingEnd ℂ) (χ (intervalResidue d i))‖ ^ 2

/-- Minimum mean-square distance over the unit phase. -/
def phaseMin (a : Weight d.L) (χ : DirichletCharacter ℂ d.p) : ℝ :=
  sInf (Set.range (phaseDistance d a χ))

/-- Common-character defect: one nonprincipal character, maximum over legs,
and an independently minimised phase for each leg. -/
def defect (u v w : Weight d.L) : ℝ :=
  sInf (Set.range (fun χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1} =>
    max (phaseMin d u χ.1) (max (phaseMin d v χ.1) (phaseMin d w χ.1))))

/-- Pair physical bilinear sum `B(y)`. -/
def bilinear (a b : Weight d.L) (y : ZMod d.p) : ℂ :=
  ∑ j, ∑ k, (a j : ℂ) * (b k : ℂ) *
    expP d (y * intervalResidue d j * intervalResidue d k)

/-- Principal pair coefficient. -/
def A0 (a b : Weight d.L) : ℂ := D d a 1 * D d b 1

/-- Physical energy on `hI`. -/
def energyAt (a b : Weight d.L) : ℝ :=
  ∑ i, ‖bilinear d a b (d.h * intervalResidue d i)‖ ^ 2

/-- Physical energy over all nonzero frequencies. -/
def energyFull (a b : Weight d.L) : ℝ :=
  ∑ y : ZMod d.p, if y = 0 then 0 else ‖bilinear d a b y‖ ^ 2

/-- Centred physical defect. -/
def centredDefect (a b : Weight d.L) : ℝ :=
  (d.N : ℝ) / (d.L : ℝ) ^ 5 * energyAt d a b - energyFull d a b / (d.L : ℝ) ^ 4

/-- Normalised nonprincipal Gauss sum. -/
def gaussNormalised (χ : DirichletCharacter ℂ d.p) : ℂ :=
  (Real.sqrt d.p : ℂ)⁻¹ * ∑ r : (ZMod d.p)ˣ,
    expP d (r : ZMod d.p) * (starRingEnd ℂ) (χ (r : ZMod d.p))

/-- Spectral pair coefficient. -/
def spectralPair (a b : Weight d.L) (χ : DirichletCharacter ℂ d.p) : ℂ :=
  gaussNormalised d χ * χ d.h * x d a χ * x d b χ

/-- Completed dual evaluated at a physical residue. -/
def dualB (a b : Weight d.L) (n : ZMod d.p) : ℂ :=
  ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
    spectralPair d a b χ.1 * χ.1 n

/-- Nonprincipal diagonal pair energy. -/
def P (a b : Weight d.L) : ℝ :=
  ∑ χ : {χ : DirichletCharacter ℂ d.p // χ ≠ 1},
    ‖x d a χ.1 * x d b χ.1‖ ^ 2

/-- Spectral off-diagonal defect. -/
def offDiagonal (a b : Weight d.L) : ℝ :=
  (d.p : ℝ) / ((d.N : ℝ) * d.L) *
      (∑ i, ‖dualB d a b (intervalResidue d i)‖ ^ 2) -
    (d.p : ℝ) / d.N * P d a b

end Data

/-- The exact interval indices have the intended lower and upper bounds. -/
theorem intervalIndex_bounds (d : Data) (i : Fin d.L) :
    d.L + 1 ≤ d.intervalIndex i ∧ d.intervalIndex i ≤ 2 * d.L := by
  constructor
  · simp [Data.intervalIndex]
  · have hi : i.val + 1 ≤ d.L := i.isLt
    dsimp [Data.intervalIndex]
    omega

/-- A tiny kernel-checked theorem used to validate the project setup. -/
example : (2 : ℝ) + 2 = 4 := by norm_num

end

end SATG
