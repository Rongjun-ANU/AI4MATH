/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortRank
import JFlat.PortColors
import JFlat.PortGluing

/-! Section 5. Use the cyclic indexing 0 = L₀, 1 = L₁, 2 = K₀, 3 = K₁.
The statement at j+1 includes the incoming and outgoing differentials. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Polynomial
open scoped Classical

theorem shifts : (stepDegree 0, stepDegree 1, stepDegree 2, stepDegree 3) =
    (1,1,2,1) := by decide

variable {X K : Type} [Field K] [Fintype X] {p : X → Ports} {r : Roots K}

/-- The matrix form needs only the two closed tables at one and their grades. -/
theorem four_corners {n : Fin 4 → ℕ} (S : ∀ j, BasisData p r j (n j))
    (D : ∀ j, Arrow (S j) (S (j+1))) (j : Fin 4) :
    LinearMap.range (D j).one.mulVecLin = LinearMap.ker (D (j+1)).one.mulVecLin ∧
    (D j).one.rank = Nat.card (Shared p j) ∧
    (D j).one.rank + (D (j+1)).one.rank = n (j+1) ∧
    (D (j+1)).integral * (D j).integral = 0 ∧
    (D (j+1)).zero * (D j).zero = 0 ∧
    homDim (D j).zero (D (j+1)).zero =
      n (j+1) - (D j).pairedZero.rank - (D (j+1)).pairedZero.rank := by
  obtain ⟨-,a,b,c,-⟩ := (D j).at_corner (D (j+1))
  exact ⟨(D j).exact_one _,(D j).count,a,b,c,((D j).paired_corner _).2⟩

namespace Exterior
variable (E : Exterior) {w : Web}
local instance exteriorFintype : Fintype E.X := Fintype.ofFinite _

def tait (w : Web) (j : Fin 4) := Nat.card (E.Color w j)

theorem count (h : E.IsCut w) (j : Fin 4) :
    Fintype.card (Slot E.read j) = E.tait w j := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (E.identifyCut h j).symm

/-- No enumeration order or predetermined basis is required. The external
inputs are the homogeneous closed law, the gluing rule in the chosen cyclic
order and saturation of each finite test list. -/
theorem section_five (h : E.IsCut w)
    {A : Fin 4 → Boundary} (C : ∀ j, ClosedFamily E.read r j (A j))
    (D : ∀ j, Saddle (A j) (A (j+1))) (H : ∀ j, Gluing (C j) (C (j+1)) (D j))
    {m : Fin 4 → ℕ} (sample : ∀ j, Fin (m j) → (C j).Label)
    (full : ∀ j, (((C j).table (sample j) (sample j)).map (eval 0)).rank = E.tait w j) :
    ∃ S : ∀ j, Selection (C j) (E.tait w j),
      (∀ j, ∃ s : Fin (E.tait w j) → Fin (m j), (S j).pick = sample j ∘ s) ∧
      ∀ j : Fin 4,
        let d := fun i => ((H i).move (S i)).arrow (S (i+1))
        let f := fun i => (H i).induced (S i) (S (i+1))
        LinearMap.range (E.transfer h r j) = LinearMap.ker (E.transfer h r (j+1)) ∧
        LinearMap.range (d j).one.mulVecLin = LinearMap.ker (d (j+1)).one.mulVecLin ∧
        (d j).one.rank = Nat.card (Shared E.read j) ∧
        (d j).one.rank + (d (j+1)).one.rank = E.tait w (j+1) ∧
        (f (j+1)).comp (f j) = 0 ∧
        (d (j+1)).integral * (d j).integral = 0 ∧
        (d (j+1)).zero * (d j).zero = 0 ∧
        StateCorner (D j).induced (D (j+1)).induced (E.tait w (j+1))
          (d j).pairedZero.rank (d (j+1)).pairedZero.rank
          (E.tait w (j+1) - (d j).pairedZero.rank - (d (j+1)).pairedZero.rank) := by
  choose S hs using fun j => (C j).select (sample j) (E.count h j) (full j)
  refine ⟨S,hs,fun j => ?_⟩
  obtain ⟨a,b,c,d,e,-⟩ := four_corners (fun i => (S i).basis)
    (fun i => ((H i).move (S i)).arrow (S (i+1))) j
  exact ⟨E.exact h r j,a,b,c,(H j).chain _ _ (H (j+1)) _,d,e,
    ((H j).move (S j)).state_corner _ ((H (j+1)).move (S (j+1))) _⟩

end Exterior
end

end JFlat.Disk.Transfer
