import Toroidal.HexagonalFaces
import Mathlib.Algebra.Order.Floor.Ring

namespace Toroidal.RegionDevelopment

open Dir HoneycombEuler RegionEuler
variable {a b : ℤ}

/-- Displacement from the center to the right of a primal edge to the center to its left. -/
def delta : Dir → Cell
  | flat => (-1,-1)
  | left => (0,1)
  | up   => (1,0)

theorem project_delta (e : Edge a b) :
    project a b (delta e.2) = (mesh a b).left e - (mesh a b).right e := by
  obtain ⟨x,d⟩ := e
  have diag : project a b ((-1,-1) : Cell) = -(h a b + v a b) := by
    change project a b (-(((1,0) : Cell) + (0,1))) = _
    rw [map_neg,map_add]; rfl
  cases d <;> dsimp [mesh,delta]
  · change project a b (-1,-1) = _; rw [diag]; abel
  · change v a b = _; abel
  · change h a b = _; abel

variable [Fintype (X a b)] [DecidableEq (X a b)]

private theorem closed_weights (c : Labels a b) (w : Dir → ℤ)
    (balance : w flat + w left + w up = 0) :
    (fun e : Mesh.Omitted (keep c) => (w e.val.2 : ℚ)) ∈ ((mesh a b).incidence (keep c)).ker := by
  classical
  apply LinearMap.mem_ker.mpr
  funext i
  let M := mesh a b
  let term (e : Edge a b) : ℚ := w e.2 *
    ((if M.tail e = i.val then 1 else 0) - (if M.head e = i.val then 1 else 0))
  change ((M.incidence (keep c)) _ : M.EmptyVertex (keep c) → ℚ) i = 0
  simp only [Mesh.incidence, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  change (∑ e : Mesh.Omitted (keep c), term e.val) = 0
  calc
    _ = ∑ e : Edge a b, if keep c e = false then term e else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun e => by simp) term).symm
    _ = ∑ e : Edge a b, term e := by
      apply Finset.sum_congr rfl; intro e _
      split
      · rfl
      · rename_i used
        have ht : M.tail e ≠ i.val := fun h => used (i.property e (.inl h))
        have hh : M.head e ≠ i.val := fun h => used (i.property e (.inr h))
        simp [term,ht,hh]
    _ = 0 := by
      have sumw : (∑ d : Dir, (w d : ℚ)) = 0 := by
        change ∑ d ∈ ({flat,left,up} : Finset Dir), (w d : ℚ) = 0
        have hb : (w flat : ℚ) + w left + w up = 0 := by exact_mod_cast balance
        simpa [add_assoc] using hb
      obtain ⟨⟨s,x⟩,hi⟩ := i
      rw [Fintype.sum_prod_type_right]
      cases s
      · simpa [term,M,mesh,mul_ite] using sumw
      · simpa [term,M,mesh,mul_ite,← eq_sub_iff_add_eq] using congrArg Neg.neg sumw

/-- Integral dual increments on omitted edges have an integral primitive. -/
theorem integral_primitive (c : Labels a b) (hc : Proper c)
    (cop : IsCoprime a b) (pos : 0 < nBranch c) (w : Dir → ℤ)
    (balance : w flat + w left + w up = 0) :
    ∃ f : X a b → ℤ, ∀ e : Mesh.Omitted (keep c),
      f ((mesh a b).left e) - f ((mesh a b).right e) = w e.val.2 := by
  have mem := closed_weights c w balance
  rw [← HexagonalFaces.complement_exact c hc cop pos] at mem
  obtain ⟨p,hp⟩ := mem
  refine ⟨fun x => ⌊p x⌋, fun e => ?_⟩
  have step : p ((mesh a b).left e) - p ((mesh a b).right e) = (w e.val.2 : ℚ) := congrFun hp e
  dsimp only
  rw [sub_eq_iff_eq_add'.mp step, Int.floor_add_intCast]
  omega

/-- Face centers of each region develop in the original integer grid.
The section projects to the prescribed centers and respects every omitted edge simultaneously. -/
theorem develop (c : Labels a b) (hc : Proper c) (cop : IsCoprime a b) (pos : 0 < nBranch c) :
    ∃ lift : X a b → Cell, (∀ x, project a b (lift x) = x) ∧
      ∀ e : Mesh.Omitted (keep c), lift ((mesh a b).left e) - lift ((mesh a b).right e) = delta e.val.2 := by
  obtain ⟨f,hf⟩ := integral_primitive c hc cop pos (fun d => (delta d).1) (by decide)
  obtain ⟨g,hg⟩ := integral_primitive c hc cop pos (fun d => (delta d).2) (by decide)
  let P (x : X a b) : Cell := (f x,g x)
  have diff (e : Mesh.Omitted (keep c)) : P ((mesh a b).left e) - P ((mesh a b).right e) = delta e.val.2 :=
    Prod.ext (hf e) (hg e)
  let bias (x : X a b) := project a b (P x) - x
  have constant : ∀ x y, (mesh a b).Across (keep c) x y → bias x = bias y := by
    rintro _ _ ⟨e,rfl,rfl⟩
    have eq := congrArg (project a b) (diff e)
    rw [map_sub,project_delta e.val] at eq
    dsimp only [bias]; rw [sub_eq_iff_eq_add.mp eq]; abel
  let residual : Region c → X a b := Quot.lift bias constant
  let correction (r : Region c) := (QuotientAddGroup.mk'_surjective (lattice a b) (residual r)).choose
  have correction_spec r : project a b (correction r) = residual r :=
    (QuotientAddGroup.mk'_surjective (lattice a b) (residual r)).choose_spec
  refine ⟨fun x => P x - correction (region c x), fun x => ?_, fun e => ?_⟩
  · rw [map_sub,correction_spec]
    change project a b (P x) - (project a b (P x) - x) = x
    abel
  · have he : region c ((mesh a b).left e) = region c ((mesh a b).right e) :=
      Quot.sound (show (mesh a b).Across (keep c) _ _ from ⟨e,rfl,rfl⟩)
    dsimp only; rw [he, sub_sub_sub_cancel_right, diff]

end Toroidal.RegionDevelopment
