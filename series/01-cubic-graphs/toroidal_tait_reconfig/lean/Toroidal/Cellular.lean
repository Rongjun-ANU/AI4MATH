import Toroidal.Ribbon
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Mod-two cellular intersection on an oriented cubic rotation system.
A face is an orbit of crossing an edge and taking the next slot.
Its indicator, or any sum of such indicators, is a face chain. -/
namespace Toroidal.Cellular
open Dir
abbrev F₂ := ZMod 2

def next : Dir → Dir | flat => left | left => up | up => flat

structure Rotation (V E : Type*) where
  incidence : V × Dir ≃ E × Bool

namespace Rotation
variable {V E : Type*} [Fintype V] [Fintype E] (M : Rotation V E)

def edge (h : V × Dir) : E := (M.incidence h).1

def reverse (h : V × Dir) : V × Dir :=
  M.incidence.symm (M.edge h, !(M.incidence h).2)

def slots (x : E → F₂) (v : V) (d : Dir) := x (M.edge (v,d))
def closed (f : Dir → F₂) : Prop := f flat + f left + f up = 0

instance (f : Dir → F₂) : Decidable (closed f) := by unfold closed; infer_instance

def cycles : AddSubgroup (E → F₂) where
  carrier := {x | ∀ v, closed (M.slots x v)}
  zero_mem' := by intro v; simp [closed, slots]
  add_mem' := by
    intro x y hx hy v
    change _ + _ + _ = 0
    have x0 := hx v; have y0 := hy v
    unfold closed slots at x0 y0
    simp only [slots, Pi.add_apply]; linear_combination x0+y0
  neg_mem' := by
    intro x hx v
    have h := hx v
    unfold closed slots at h ⊢
    simp only [Pi.neg_apply]; linear_combination -h

def faceChains : AddSubgroup (V × Dir → F₂) where
  carrier := {w | ∀ v d, w (M.reverse (v,d)) = w (v,next d)}
  zero_mem' := by intro v d; rfl
  add_mem' := by intro x y hx hy v d; exact congrArg₂ (·+·) (hx v d) (hy v d)
  neg_mem' := by intro x hx v d; exact congrArg Neg.neg (hx v d)

def boundaryAt (w : M.faceChains) (e : E) : F₂ :=
  w.1 (M.incidence.symm (e,false)) + w.1 (M.incidence.symm (e,true))

theorem boundary_slot (w : M.faceChains) (v : V) (d : Dir) :
    M.slots (M.boundaryAt w) v d = w.1 (v,d) + w.1 (v,next d) := by
  rw [← w.property v d]
  unfold slots
  generalize h : (v,d) = f
  change M.boundaryAt w (M.edge f) = w.1 f + w.1 (M.reverse f)
  obtain ⟨⟨e,s⟩,rfl⟩ := M.incidence.symm.surjective f
  cases s <;> simp [boundaryAt, edge, reverse, add_comm]

private theorem boundary_closed : ∀ f : Dir → F₂, closed (fun d => f d+f (next d)) := by decide

def boundary : M.faceChains →+ M.cycles where
  toFun w := ⟨M.boundaryAt w, by
    intro v
    have h : M.slots (M.boundaryAt w) v = fun d => w.1 (v,d)+w.1 (v,next d) :=
      funext (M.boundary_slot w v)
    rw [h]; exact boundary_closed _⟩
  map_zero' := by ext e; simp [boundaryAt]
  map_add' w z := by ext e; simp [boundaryAt]; abel

abbrev H₁ := M.cycles ⧸ M.boundary.range

def corner (f g : Dir → F₂) : F₂ :=
  f flat*g left + f flat*g up + f left*g up

def form (x y : M.cycles) : F₂ :=
  (∑ e, x.1 e * y.1 e) + ∑ v, corner (M.slots x v) (M.slots y v)

theorem add_left (x y z : M.cycles) : M.form (x+y) z = M.form x z + M.form y z := by
  have localAdd (v : V) : corner (M.slots (x+y : M.cycles) v) (M.slots z v) =
      corner (M.slots x v) (M.slots z v) + corner (M.slots y v) (M.slots z v) := by
    simp [corner,slots,add_mul]; abel
  unfold form; simp_rw [localAdd]
  simp only [AddSubgroup.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

theorem add_right (x y z : M.cycles) : M.form x (y+z) = M.form x y + M.form x z := by
  have localAdd (v : V) : corner (M.slots x v) (M.slots (y+z : M.cycles) v) =
      corner (M.slots x v) (M.slots y v) + corner (M.slots x v) (M.slots z v) := by
    simp [corner,slots,mul_add]; abel
  unfold form; simp_rw [localAdd]
  simp only [AddSubgroup.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  abel

private theorem sum_slots {T : Type*} [AddCommMonoid T] (f : V × Dir → T) :
    (∑ v, (f (v,flat)+f (v,left)+f (v,up))) =
      ∑ e : E, (f (M.incidence.symm (e,false))+f (M.incidence.symm (e,true))) := by
  have expand (g : Dir → T) : (∑ d, g d) = g flat+g left+g up := by
    change ∑ d ∈ ({flat,left,up} : Finset Dir), g d = _
    simp [add_assoc]
  calc
    _ = ∑ i : V × Dir, f i := by rw [Fintype.sum_prod_type]; simp_rw [expand]
    _ = ∑ i : E × Bool, f (M.incidence.symm i) := (Equiv.sum_comp M.incidence.symm f).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]; simp [add_comm]

private def weight (x : F₂) : ℕ := if x = 0 then 0 else 1
private def visited (f : Dir → F₂) : ℕ := if f flat=0 ∧ f left=0 ∧ f up=0 then 0 else 1

private theorem degree_two : ∀ f : Dir → F₂, closed f →
    weight (f flat) + weight (f left) + weight (f up) = 2*visited f := by decide
private theorem diagonal_corner : ∀ f : Dir → F₂, closed f →
    corner f f = (visited f : F₂) := by decide

theorem alternating (x : M.cycles) : M.form x x = 0 := by
  have val (z : F₂) : z*z=(weight z : F₂) := by revert z; decide
  have deg (v : V) := degree_two _ (x.property v)
  have hand := M.sum_slots (fun i => weight (x.1 (M.edge i)))
  change (∑ v, (weight (M.slots x v flat)+weight (M.slots x v left)+weight (M.slots x v up)))=_ at hand
  simp_rw [deg] at hand
  simp only [edge, Equiv.apply_symm_apply] at hand
  simp_rw [← two_mul] at hand
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hand
  have counts : (∑ v, visited (M.slots x v)) = ∑ e, weight (x.1 e) := by omega
  have eq : (∑ v, (visited (M.slots x v) : F₂))=∑ e, (weight (x.1 e) : F₂) := by
    simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : F₂)) counts
  have twice : ∀ t : F₂, t+t=0 := by decide
  unfold form; simp_rw [val, fun v => diagonal_corner _ (x.property v)]
  rw [eq]; apply twice

def cyclePairing : Surface.Pairing M.cycles :=
  ⟨M.form, M.add_left, M.add_right, M.alternating⟩

private theorem boundary_corner : ∀ f g : Dir → F₂, closed g →
    corner (fun d => f d+f (next d)) g = f flat*g flat+f left*g left+f up*g up := by decide

theorem boundary_zero (w : M.faceChains) (x : M.cycles) : M.form (M.boundary w) x=0 := by
  have cornerAt (v : V) : corner (M.slots (M.boundary w) v) (M.slots x v) =
      w.1 (v,flat)*M.slots x v flat+w.1 (v,left)*M.slots x v left+w.1 (v,up)*M.slots x v up := by
    change corner (M.slots (M.boundaryAt w) v) _ = _
    rw [funext (M.boundary_slot w v)]
    exact boundary_corner _ _ (x.property v)
  have hand := M.sum_slots (fun i => w.1 i * x.1 (M.edge i))
  simp only [edge, Equiv.apply_symm_apply, ← add_mul] at hand
  unfold form; simp_rw [cornerAt]
  change (∑ e, M.boundaryAt w e * x.1 e) + _ = 0
  unfold slots edge; rw [hand]
  exact (by decide : ∀ t : F₂, t+t=0) _

private def rightHom (x : M.cycles) : M.cycles →+ F₂ where
  toFun y := M.form x y
  map_zero' := by simpa using (M.add_right x 0 0).symm
  map_add' := M.add_right x

private def onQuotient (x : M.cycles) : M.H₁ →+ F₂ :=
  QuotientAddGroup.lift _ (M.rightHom x) (by
    rintro _ ⟨w,rfl⟩
    change M.form x (M.boundary w)=0
    exact (M.cyclePairing.symmetric x (M.boundary w)).trans (M.boundary_zero w x))

private def leftHom : M.cycles →+ (M.H₁ →+ F₂) where
  toFun := M.onQuotient
  map_zero' := by
    apply AddMonoidHom.ext; intro y; induction y using QuotientAddGroup.induction_on with
    | _ z => change M.form 0 z=0; simpa using (M.add_left 0 0 z).symm
  map_add' x y := by
    apply AddMonoidHom.ext; intro z; induction z using QuotientAddGroup.induction_on with
    | _ v => exact M.add_left x y v

def intersection : M.H₁ →+ (M.H₁ →+ F₂) :=
  QuotientAddGroup.lift _ M.leftHom (by
    rintro _ ⟨w,rfl⟩
    apply AddMonoidHom.ext; intro z; induction z using QuotientAddGroup.induction_on with
    | _ v => exact M.boundary_zero w v)

def classOf : M.cycles →+ M.H₁ := QuotientAddGroup.mk' _

theorem intersection_class (x y : M.cycles) :
    M.intersection (M.classOf x) (M.classOf y) = M.form x y := rfl

def homologyPairing : Surface.Pairing M.H₁ where
  form x y := M.intersection x y
  addL x y z := by rw [map_add]; rfl
  addR x y z := map_add _ y z
  alt x := by
    induction x using QuotientAddGroup.induction_on with
    | _ z => exact M.alternating z

end Rotation
end Toroidal.Cellular
