import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace Toroidal.RegionEuler
open Finset
open scoped BigOperators
noncomputable section
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]

/-- Primal and dual endpoints of each oriented edge of a cellular map. -/
structure Mesh (V E F : Type*) where
  tail : E → V
  head : E → V
  left : E → F
  right : E → F

namespace Mesh
variable (M : Mesh V E F) (keep : E → Bool)
abbrev Omitted := {e : E // keep e = false}
def Isolated (v : V) := ∀ e, M.tail e=v ∨ M.head e=v → keep e=false
abbrev EmptyVertex := {v : V // M.Isolated keep v}
def Across (x y : F) := ∃ e : Omitted keep, M.left e=x ∧ M.right e=y
abbrev Region := Quot (M.Across keep)

def grad : (F → ℚ) →ₗ[ℚ] (Omitted keep → ℚ) where
  toFun f e := f (M.left e)-f (M.right e)
  map_add' f g := by ext e; simp; ring
  map_smul' k f := by ext e; simp [mul_sub]

private def descend : (M.grad keep).ker →ₗ[ℚ] (M.Region keep → ℚ) where
  toFun f := Quot.lift f.val (by
    rintro _ _ ⟨e,rfl,rfl⟩
    exact sub_eq_zero.mp (congrFun f.property e))
  map_add' f g := by ext r; induction r using Quot.inductionOn with | _ x => rfl
  map_smul' k f := by ext r; induction r using Quot.inductionOn with | _ x => rfl

variable [DecidableEq V]

private def impulse (v : V) : M.EmptyVertex keep → ℚ :=
  fun i => if v=i.val then 1 else 0

def incidence : (Omitted keep → ℚ) →ₗ[ℚ] (M.EmptyVertex keep → ℚ) where
  toFun w := ∑ e, w e • (M.impulse keep (M.tail e)-M.impulse keep (M.head e))
  map_add' w z := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' k w := by simp [Finset.smul_sum,smul_smul]

/-- A primal edge gives the difference of its endpoint impulses. Kept edges
meet no isolated vertex and give the zero vector. -/
private theorem edge_in (e : E) :
    M.impulse keep (M.tail e)-M.impulse keep (M.head e) ∈ (M.incidence keep).range := by
  classical
  by_cases h : keep e=false
  · refine ⟨fun i => if i = ⟨e,h⟩ then 1 else 0, ?_⟩
    change (∑ i : Omitted keep, (if i=⟨e,h⟩ then (1:ℚ) else 0) • _) = _
    simp [ite_smul]
  · have t : M.impulse keep (M.tail e)=0 := by
      funext i; exact if_neg (fun eq => h (i.property e (Or.inl eq)))
    have s : M.impulse keep (M.head e)=0 := by
      funext i; exact if_neg (fun eq => h (i.property e (Or.inr eq)))
    rw [t,s,sub_self]; exact Submodule.zero_mem _

private theorem incidence_onto (connected : ∀ P : V → Prop,
    (∀ e, P (M.tail e) ↔ P (M.head e)) → ∀ x y, P x ↔ P y)
    (nonempty : ∃ e, keep e=true) : Function.Surjective (M.incidence keep) := by
  classical
  let W := (M.incidence keep).range
  let P := fun v => M.impulse keep v ∈ W
  have along (e : E) : P (M.tail e) ↔ P (M.head e) := by
    have d := M.edge_in keep e
    constructor
    · intro h
      change M.impulse keep (M.tail e) ∈ W at h
      change M.impulse keep (M.head e) ∈ W
      simpa using W.sub_mem h d
    · intro h
      change M.impulse keep (M.head e) ∈ W at h
      change M.impulse keep (M.tail e) ∈ W
      simpa using W.add_mem d h
  obtain ⟨e,he⟩ := nonempty
  have start : P (M.tail e) := by
    have eq : M.impulse keep (M.tail e)=0 := by
      funext i; exact if_neg (fun h => by simpa [he] using i.property e (Or.inl h))
    change M.impulse keep (M.tail e) ∈ W
    rw [eq]; exact W.zero_mem
  have all (v : V) := (connected P along (M.tail e) v).mp start
  intro w
  have eq : ∑ i : M.EmptyVertex keep, w i • M.impulse keep i.val = w := by
    ext j
    simp [Finset.sum_apply,Pi.smul_apply,impulse,← Subtype.ext_iff, mul_ite]
  exact eq ▸ W.sum_mem (fun i _ => W.smul_mem (w i) (all i.val))

/-- The Euler lower bound on the number of connected regions after deleting
edges, including the correction for vertices isolated by those deletions. -/
theorem region_calculation
    (connected : ∀ P : V → Prop, (∀ e, P (M.tail e) ↔ P (M.head e)) → ∀ x y, P x ↔ P y)
    (nonempty : ∃ e, keep e=true)
    (meshClosed : ∀ (f : F → ℚ) (v : V), ∑ e : E,
      (f (M.left e)-f (M.right e))*((if M.tail e=v then 1 else 0)-(if M.head e=v then 1 else 0))=0) :
    (Nat.card F + Nat.card (M.EmptyVertex keep) ≤ Nat.card (M.Region keep) + Nat.card (Omitted keep)) ∧
    (Nat.card F + Nat.card (M.EmptyVertex keep) = Nat.card (M.Region keep) + Nat.card (Omitted keep) →
      (M.grad keep).range=(M.incidence keep).ker) := by
  classical
  letI := Fintype.ofFinite (M.EmptyVertex keep)
  letI : Finite (M.Region keep) := Finite.of_surjective _ (Quot.mk_surjective (r := M.Across keep))
  letI := Fintype.ofFinite (M.Region keep)
  have comp : (M.grad keep).range ≤ (M.incidence keep).ker := by
    rintro _ ⟨f,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext i
    let summand (e : E) : ℚ := (f (M.left e)-f (M.right e))*
      ((if M.tail e=i.val then 1 else 0)-(if M.head e=i.val then 1 else 0))
    change (∑ e : Omitted keep, (M.grad keep f e) •
      (M.impulse keep (M.tail e)-M.impulse keep (M.head e))) i = 0
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    change (∑ e : Omitted keep, summand e.val)=0
    calc
      _ = ∑ e : E, if keep e=false then summand e else 0 := by
        rw [← Finset.sum_filter]
        exact (Finset.sum_subtype _ (fun e => by simp) summand).symm
      _ = ∑ e : E, summand e := by
        apply Finset.sum_congr rfl; intro e _
        split
        · rfl
        · rename_i used
          have t : M.tail e≠i.val := fun h => used (i.property e (.inl h))
          have s : M.head e≠i.val := fun h => used (i.property e (.inr h))
          simp [summand,t,s]
      _ = 0 := meshClosed f i.val
  have inj : Function.Injective (M.descend keep) := by
    intro f g h
    apply Subtype.ext; funext x
    exact congrFun h (Quot.mk _ x)
  have k := LinearMap.finrank_le_finrank_of_injective inj
  have r := Submodule.finrank_mono comp
  have g := (M.grad keep).finrank_range_add_finrank_ker
  have d := (M.incidence keep).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (M.incidence_onto keep connected nonempty),finrank_top] at d
  simp only [Module.finrank_pi, ← Nat.card_eq_fintype_card] at g d k
  refine ⟨by omega, fun eq => Submodule.eq_of_le_of_finrank_le comp ?_⟩
  omega

end Mesh
end
end Toroidal.RegionEuler
