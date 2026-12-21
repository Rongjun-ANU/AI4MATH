/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortClosed
import JFlat.RankTransport

/-! A saturated list may be redundant. Extract a principal Gram minor of
full rank, and count the arrows at one by shared exterior colorings. -/
namespace JFlat.Disk.Transfer

noncomputable section
open Matrix Module Polynomial
open scoped Classical

theorem principal {l n : ℕ} (G : Mat l l) (sym : Gᵀ = G) (full : G.rank = n) :
    ∃ s : Fin n → Fin l, (G.submatrix s s).rank = n := by
  obtain ⟨s,h,B,t⟩ := Samples.columns G n full
  have u : G.submatrix s id = G.submatrix s s * B := by
    apply Matrix.ext
    intro i j
    exact congrFun (congrFun t (s i)) j
  have a : (G.submatrix s id).rank = n := by
    rw [← rank_transpose,transpose_submatrix,sym,h]
  refine ⟨s,le_antisymm (rank_le_width _) ?_⟩
  rw [u] at a
  exact a.ge.trans (rank_mul_le_left ..)

variable {X K : Type} [Field K] [Fintype X] {p : X → Ports} {r : Roots K}
    {j : Fin 4} {A : Boundary} {n m : ℕ}

theorem ClosedFamily.select (C : ClosedFamily p r j A) (ys : Fin m → C.Label)
    (count : Fintype.card (Slot p j) = n) (full : ((C.table ys ys).map (eval 0)).rank = n) :
    ∃ S : Selection C n, ∃ s : Fin n → Fin m, S.pick = ys ∘ s := by
  have h : (C.unitTable ys ys)ᵀ = C.unitTable ys ys := by
    have e := congrArg Matrix.transpose (C.dot ys ys)
    rw [transpose_mul,transpose_transpose,C.dot,← Matrix.transpose_map] at e
    exact Matrix.ext fun i k => (includeBit r).injective (congrFun (congrFun e.symm i) k)
  have t : ((C.table ys ys).map (eval 0))ᵀ = (C.table ys ys).map (eval 0) := by
    rw [← C.read_zero ys ys (a:=C.degree ∘ ys) (s:=0) (by simp)]
    ext i k
    have v : C.unitTable ys ys k i = C.unitTable ys ys i k := congrFun (congrFun h i) k
    simp only [transpose_apply,specialize,Pi.neg_apply,Function.comp_apply,add_zero,v]
    split_ifs <;> first | rfl | omega
  obtain ⟨s,e⟩ := principal _ t full
  exact ⟨⟨ys ∘ s,count,e⟩,s,rfl⟩

abbrev Shared (p : X → Ports) (j : Fin 4) := {x // Active (p x) j}

def restrictRange (p : X → Ports) (r : Roots K) (j : Fin 4) :
    LinearMap.range (flow p r j) →ₗ[K] (Shared p j → K) where
  toFun y x := y.val ⟨x.val,((shared _ _).mpr x.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flow_rank (p : X → Ports) (r : Roots K) (j : Fin 4) :
    finrank K (LinearMap.range (flow p r j)) = Nat.card (Shared p j) := by
  have bij : Function.Bijective (restrictRange p r j) := by
    constructor
    · rintro ⟨_,u,rfl⟩ ⟨_,v,rfl⟩ h
      apply Subtype.ext
      funext y
      by_cases t : Fits (p y.val) j
      · exact congrFun h ⟨y.val,(shared _ _).mp ⟨t,y.property⟩⟩
      simp [flow,t]
    intro y
    let v := fun x : Slot p j => if t : Active (p x.val) j then
      (weight r (p x.val))⁻¹ * y ⟨x.val,t⟩ else 0
    refine ⟨⟨flow p r j v,v,rfl⟩,?_⟩
    funext x
    have a := ((shared _ _).mpr x.property).1
    change flow p r j v ⟨x.val,((shared _ _).mpr x.property).2⟩ = y x
    simp [flow,a,v,x.property,nonzero]
  rw [(LinearEquiv.ofBijective _ bij).finrank_eq,finrank_pi,Nat.card_eq_fintype_card]

theorem Arrow.count {U : BasisData p r j n} {V : BasisData p r (j+1) m} (D : Arrow U V) :
    D.one.rank = Nat.card (Shared p j) := by
  rw [← Samples.extend (includeBit r),← flow_rank p r j]
  have h := congrArg LinearMap.range D.coordinates
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr U.bijective.1.2),
    LinearMap.range_comp] at h
  rw [h]
  exact (Submodule.equivMapOfInjective _ V.bijective.1.1 _).finrank_eq

end

end JFlat.Disk.Transfer
