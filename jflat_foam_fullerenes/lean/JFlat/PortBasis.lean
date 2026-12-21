/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortFlow
import JFlat.PortProduct
import JFlat.Closing
import JFlat.PortDescent

/-! A full homogeneous Gram test constructs a basis of the coloring space.
The number of columns is the actual number of extendible colorings. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Module
open scoped Classical
variable {X K : Type} [Field K]

def includeBit (r : Roots K) : F →+* K where
  toFun x := if x = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := (r.bit_sum x y).symm
  map_mul' x y := by simp [mul_eq_zero]; split_ifs <;> simp_all

variable [Fintype X]

structure BasisData (p : X → Ports) (r : Roots K) (j : Fin 4) (n : ℕ) where
  degree : Fin n → ℤ
  column : Matrix (Slot p j) (Fin n) K
  gram : Mat n n
  count : Fintype.card (Slot p j) = n
  pair : columnᵀ * column = gram.map (includeBit r)
  sat : Saturated degree gram

variable {p : X → Ports} {r : Roots K} {j : Fin 4} {n : ℕ}

theorem BasisData.bijective (U : BasisData p r j n) :
    Function.Bijective U.column.mulVecLin ∧ Function.Bijective U.columnᵀ.mulVecLin := by
  have h : IsUnit (U.gram.map (includeBit r)) :=
    U.sat.unit_one.map (includeBit r).mapMatrix
  rw [← U.pair] at h
  have inj : Function.Injective U.column.mulVecLin := by
    intro x y hxy
    apply mulVec_injective_of_isUnit h
    rw [← mulVec_mulVec,← mulVec_mulVec,← mulVecLin_apply U.column,
      ← mulVecLin_apply U.column,hxy]
  have surj : Function.Surjective U.columnᵀ.mulVecLin := by
    intro y
    obtain ⟨x,rfl⟩ := mulVec_surjective_iff_isUnit.mpr h y
    exact ⟨U.column *ᵥ x,mulVec_mulVec ..⟩
  have d : finrank K (Fin n → K) = finrank K (Slot p j → K) := by
    rw [finrank_pi,finrank_pi,U.count,Fintype.card_fin]
  exact ⟨⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp inj⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank d.symm).mpr surj,surj⟩⟩

end

end JFlat.Disk.Transfer

/-! Closed image pairings determine the actual coordinate matrix. Each
column intertwines the exterior transfer and the binary Gram solve. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix
open scoped Classical
variable {X K : Type} [Field K] [Fintype X]
  {p : X → Ports} {r : Roots K} {j : Fin 4} {n m : ℕ}

structure Arrow (U : BasisData p r j n) (V : BasisData p r (j+1) m) where
  paired : Mat m n
  grades : Graded U.degree (-V.degree) (stepDegree j) paired
  image : ∀ i k, ∑ y, V.column y i * flow p r j (U.columnᵀ k) y = includeBit r (paired i k)

namespace Arrow
variable {U : BasisData p r j n} {V : BasisData p r (j+1) m} (D : Arrow U V)

def one := solve V.gram D.paired
def integral := polynomial U.degree V.degree (stepDegree j) D.one
def zero := specialize U.degree V.degree (stepDegree j) D.one
def pairedZero := specialize U.degree (-V.degree) (stepDegree j) D.paired

theorem graded : Graded U.degree V.degree (stepDegree j) D.one :=
  V.sat.graded_solution D.grades

theorem at_both :
    D.integral.map (Polynomial.eval 1) = D.one ∧ D.integral.map (Polynomial.eval 0) = D.zero :=
  ⟨at_one ..,D.graded.at_zero⟩

theorem ranks : D.one.rank = D.paired.rank ∧ D.zero.rank = D.pairedZero.rank :=
  V.sat.ranks D.grades

theorem paired_map :
    V.columnᵀ.mulVecLin.comp ((flow p r j).comp U.column.mulVecLin) =
    (D.paired.map (includeBit r)).mulVecLin := by
  apply (Pi.basisFun K (Fin n)).ext
  intro k
  simp only [Pi.basisFun_apply,LinearMap.comp_apply,mulVecLin_apply,mulVec_single_one]
  exact funext fun i => D.image i k

theorem coordinates :
    (flow p r j).comp U.column.mulVecLin =
    V.column.mulVecLin.comp (D.one.map (includeBit r)).mulVecLin := by
  have e := D.paired_map
  have sol : V.gram * D.one = D.paired := V.sat.solve_eq D.paired
  rw [← sol,Matrix.map_mul,← V.pair,mulVecLin_mul,mulVecLin_mul,
    LinearMap.comp_assoc] at e
  exact LinearMap.ext fun x => V.bijective.2.1 (LinearMap.congr_fun e x)

theorem apply (v : Fin n → K) :
    flow p r j (U.column *ᵥ v) = V.column *ᵥ (D.one.map (includeBit r) *ᵥ v) :=
  LinearMap.congr_fun D.coordinates v

end Arrow
end

end JFlat.Disk.Transfer

/-! Exactness at one and the homology dimension at zero, for two successive
arrows at any position of the four-periodic sequence. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix
variable {X K : Type} [Field K] [Fintype X] {p : X → Ports} {r : Roots K}
    {j : Fin 4} {n m l : ℕ} {U : BasisData p r j n}
    {V : BasisData p r (j+1) m} {W : BasisData p r (j+1+1) l}

namespace Arrow
variable (D : Arrow U V) (E : Arrow V W)

theorem exact_one : LinearMap.range D.one.mulVecLin = LinearMap.ker E.one.mulVecLin := by
  apply descend (includeBit r)
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply W.bijective.1.1
    rw [map_zero]
    change W.column *ᵥ (E.one.map (includeBit r) *ᵥ (D.one.map (includeBit r) *ᵥ x)) = 0
    rw [← E.apply,← D.apply,← LinearMap.comp_apply,flow_chain,LinearMap.zero_apply]
  intro y hy
  have hz : flow p r (j+1) (V.column *ᵥ y) = 0 := by
    rw [E.apply,show E.one.map (includeBit r) *ᵥ y = 0 from hy,mulVec_zero]
  have h : V.column *ᵥ y ∈ LinearMap.range (flow p r j) :=
    (flow_exact p r j).symm ▸ LinearMap.mem_ker.mpr hz
  obtain ⟨v,hv⟩ := h
  obtain ⟨u,rfl⟩ := U.bijective.1.2 v
  exact ⟨u,V.bijective.1.1 ((D.apply u).symm.trans hv)⟩

theorem at_corner :
    E.one * D.one = 0 ∧ D.one.rank + E.one.rank = m ∧
    E.integral * D.integral = 0 ∧ E.zero * D.zero = 0 ∧
    homDim D.zero E.zero = m - D.zero.rank - E.zero.rank := by
  obtain ⟨z,t⟩ := binary_exact (D.exact_one E)
  obtain ⟨a,b⟩ := compositions D.graded E.graded z
  exact ⟨z,t,a,b,homDim_eq _ _ b⟩

theorem paired_corner :
    D.paired.rank + E.paired.rank = m ∧
    homDim D.zero E.zero = m - D.pairedZero.rank - E.pairedZero.rank := by
  rw [← D.ranks.1,← E.ranks.1,← D.ranks.2,← E.ranks.2]
  exact ⟨(D.at_corner E).2.1,(D.at_corner E).2.2.2.2⟩

end Arrow
end

end JFlat.Disk.Transfer
