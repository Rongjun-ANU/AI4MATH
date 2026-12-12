import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

/-! Binary cellular chains for signed face walks, with each edge occurring
twice. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CellularBetti
open Matrix Module
open scoped BigOperators Matrix

abbrev K := ZMod 2

private def indicator [DecidableEq V] (a b : V) : K := if a = b then 1 else 0

/-- Rows give the two endpoints of an edge. Loops and repeated edges are
allowed, and a loop has a zero incidence row over the binary field. -/
def incidence [DecidableEq V] (l r : E → V) : Matrix E V K := fun e v =>
  indicator (l e) v + indicator (r e) v

private theorem twice (x : K) : x + x = 0 := by revert x; decide

private theorem incidence_apply [Fintype V] [DecidableEq V] (l r : E → V) (x : V → K) (e : E) :
    (incidence l r).mulVecLin x e = x (l e) + x (r e) := by
  change (∑ v, (indicator (l e) v + indicator (r e) v) * x v) = _
  simp [add_mul,Finset.sum_add_distrib,indicator,ite_mul]

/-- Connectivity expressed directly by equality along every edge. -/
def ConnectedEnds (l r : E → V) := ∀ u : V → K, (∀ e, u (l e) = u (r e)) → ∀ a b, u a = u b

theorem incidence_rank [Fintype V] [DecidableEq V] [Nonempty V] (l r : E → V)
    (connected : ConnectedEnds l r) : (incidence l r).rank + 1 = Fintype.card V := by
  classical
  let d := (incidence l r).mulVecLin
  let v := Classical.choice (inferInstance : Nonempty V)
  have equal (x : LinearMap.ker d) (a b : V) : x.val a = x.val b := by
    apply connected x.val _ a b
    intro e
    have eq := congrFun (show d x.val = 0 from x.property) e
    rw [show d x.val e = _ from incidence_apply l r x.val e] at eq
    exact (show ∀ p q : K, p+q=0 → p=q by decide) _ _ eq
  let ev : LinearMap.ker d ≃ₗ[K] K :=
    { toFun := fun x => x.val v
      invFun := fun k => ⟨fun _ => k,by ext e; exact (incidence_apply ..).trans (twice k)⟩
      left_inv := fun x => Subtype.ext (funext fun a => equal x v a)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have dim := LinearMap.finrank_range_add_finrank_ker d
  rw [ev.finrank_eq,finrank_self,finrank_pi] at dim
  exact dim

/-- The two appearances of an unoriented edge may traverse it in either
direction. Successive appearances have the same face and meet at a vertex. -/
structure Walks (V E F : Type*) where
  ends : E → Fin 2 → V
  face : E × Fin 2 → F
  start : E × Fin 2 → Fin 2
  next : Equiv.Perm (E × Fin 2)
  same : ∀ s, face (next s) = face s
  follows : ∀ s, ends (next s).1 (start (next s)) = ends s.1 (1 - start s)

namespace Walks
variable [Fintype E] [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
variable (W : Walks V E F)

noncomputable def d₁ := (incidence (fun e => W.ends e 0) (fun e => W.ends e 1))ᵀ.mulVecLin
noncomputable def d₂ := (incidence (fun e => W.face (e,0)) (fun e => W.face (e,1))).mulVecLin

omit [Fintype V] in
theorem boundary_boundary (x : F → K) : W.d₁ (W.d₂ x) = 0 := by
  ext v
  let atStart (s : E × Fin 2) := indicator (W.ends s.1 (W.start s)) v * x (W.face s)
  have edge (e : E) :
      (indicator (W.ends e 0) v + indicator (W.ends e 1) v) * W.d₂ x e =
        ∑ i : Fin 2, (atStart (e,i) + atStart (W.next (e,i))) := by
    rw [Fin.sum_univ_two,show W.d₂ x e = _ from incidence_apply _ _ x e]
    simp only [atStart,W.follows,W.same]
    have ends (i : Fin 2) : indicator (W.ends e i) v + indicator (W.ends e (1-i)) v =
        indicator (W.ends e 0) v + indicator (W.ends e 1) v := by
      fin_cases i <;> first | rfl | exact add_comm _ _
    rw [← add_mul,← add_mul,ends,ends,mul_add]
  change (∑ e, (indicator (W.ends e 0) v + indicator (W.ends e 1) v) * W.d₂ x e) = 0
  simp_rw [edge]
  rw [← Fintype.sum_prod_type (fun s : E × Fin 2 => atStart s + atStart (W.next s)),
    Finset.sum_add_distrib,Equiv.sum_comp W.next atStart]
  exact twice _

/-- The cellular first homology computed from the signed walks. -/
noncomputable def faceBoundary := (W.d₂).codRestrict (LinearMap.ker W.d₁) W.boundary_boundary
abbrev H₁ := (LinearMap.ker W.d₁) ⧸ LinearMap.range W.faceBoundary

/-- The Euler dimension count follows from the face walks themselves. It
requires neither orientability nor an input Euler-characteristic equality. -/
theorem betti_count [Nonempty V] [Nonempty F]
    (primal : ConnectedEnds (fun e => W.ends e 0) (fun e => W.ends e 1))
    (dual : ConnectedEnds (fun e => W.face (e,0)) (fun e => W.face (e,1))) :
    finrank K W.H₁ + Fintype.card V + Fintype.card F = Fintype.card E + 2 := by
  classical
  have primalRank : finrank K (LinearMap.range W.d₁) + 1 = Fintype.card V := by
    change (incidence _ _)ᵀ.rank + 1 = _
    rw [Matrix.rank_transpose]
    exact incidence_rank _ _ primal
  have dualRank := incidence_rank _ _ dual
  have rank₁ := LinearMap.finrank_range_add_finrank_ker W.d₁
  have rank₂ := LinearMap.finrank_range_add_finrank_ker W.faceBoundary
  have rank₂' := LinearMap.finrank_range_add_finrank_ker W.d₂
  rw [finrank_pi] at rank₁
  have sameKer : LinearMap.ker W.faceBoundary = LinearMap.ker W.d₂ := by
    ext y
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [sameKer] at rank₂
  change finrank K (LinearMap.range W.d₂) + 1 = Fintype.card F at dualRank
  have quotient := (LinearMap.range W.faceBoundary).finrank_quotient_add_finrank
  change finrank K W.H₁ + finrank K (LinearMap.range W.faceBoundary) = finrank K (LinearMap.ker W.d₁) at quotient
  omega

end Walks
end HomologicalSnark.CellularBetti
