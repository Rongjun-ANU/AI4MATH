import Toroidal.PhysicalPeriodCover
import Toroidal.CellularTait

/-! The determinant of the two signed bicolored flows in the physical period
basis, for every proper coloring of a honeycomb torus. -/
namespace Toroidal.HoneycombParity
open Dir Chains PhysicalPeriodCover Cellular Cellular.Rotation
noncomputable section

def flow (positive : Dir) (_slot color : Dir) : ℤ :=
  if color=up then -1 else if color=positive then 1 else 0

theorem closed_flat : LocalCycle (flow flat) := by unfold LocalCycle; decide
theorem closed_left : LocalCycle (flow left) := by unfold LocalCycle; decide

def area (j k : Dir → Dir → ℤ) (f : Dir → Dir) : ℤ :=
  j up (f up)*k left (f left)-j left (f left)*k up (f up)

def det (u v : Cell) : ℤ := u.1*v.2-u.2*v.1
def reversal (p : Equiv.Perm Dir) : ℤ := if Ribbon.reverseBit p then 1 else 0

private theorem six_orders : ∀ p : Equiv.Perm Dir,
    area (flow flat) (flow left) p=2*reversal p-1 := by decide

variable {a b : ℤ} [Fintype (TorusCell a b)] (c : Labels a b) (hc : Proper c)

include hc in
/-- The cup-product identity for any two conserved integer edge weights. -/
theorem mixed_area (j k : Dir → Dir → ℤ) (hj : LocalCycle j) (hk : LocalCycle k) :
    (Fintype.card (TorusCell a b):ℤ)*((∑ x, area j k (c x))+∑ x, area j k (atB c x))=
      2*det (total c j) (total c k) := by
  let f := dual c hc j hj
  let g := dual c hc k hk
  have left_proj : project a b (offset left) = -Hstep a b := by rw [←map_neg]; rfl
  have localSum : Flux.cup f g-Flux.cup g f=(∑ x, area j k (c x))+∑ x,area j k (atB c x) := by
    unfold Flux.cup
    rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [f,g,dual,area,atB,left_proj,sub_neg_eq_add,add_sub_cancel_right]
    change _ = _ + (j up (c (x-Vstep a b) up)*k left (c (x+Hstep a b) left) -
      j left (c (x+Hstep a b) left)*k up (c (x-Vstep a b) up))
    ring
  have fg := Flux.cup_average generators f g
  have gf := Flux.cup_average generators g f
  change _ = (∑ x,(dual c hc j hj).P x)*_ - _*(∑ x,(dual c hc k hk).P x) at fg
  change _ = (∑ x,(dual c hc k hk).P x)*_ - _*(∑ x,(dual c hc j hj).P x) at gf
  rw [totals,totals] at fg gf
  change _ = (∑ x,j up (c x up))*(∑ x,k left (c x left)) -
    (∑ x,j left (c x left))*(∑ x,k up (c x up)) at fg
  change _ = (∑ x,k up (c x up))*(∑ x,j left (c x left)) -
    (∑ x,k left (c x left))*(∑ x,j up (c x up)) at gf
  unfold det total
  linear_combination fg-gf-(Fintype.card (TorusCell a b):ℤ)*localSum

def rotation (a b : ℤ) : Rotation (Bool × TorusCell a b) (TorusCell a b × Dir) where
  incidence :=
    { toFun := fun ⟨⟨s,x⟩,d⟩ => ((if s then x-project a b (offset d) else x,d),s)
      invFun := fun ⟨⟨x,d⟩,s⟩ => ((s,if s then x+project a b (offset d) else x),d)
      left_inv := by rintro ⟨⟨s,x⟩,d⟩; cases s <;> simp
      right_inv := by rintro ⟨⟨x,d⟩,s⟩; cases s <;> simp }

def paint : Tait (rotation a b) where
  color e := c e.1 e.2
  frame v := if v.1 then Equiv.ofBijective _ (hc.B v.2) else Equiv.ofBijective _ (hc.A v.2)
  agrees := by rintro ⟨s,x⟩ d; cases s <;> rfl

/-- The signed equality before reducing modulo two, in the paper's ordered
period basis. The two column hypotheses identify the input lattice vectors. -/
theorem signed_signature (ha : b<a) (hb : 0<b) (cop : IsCoprime a b) (u v : Cell)
    (hu : periodMap a b u=total c (flow flat)) (hv : periodMap a b v=total c (flow left)) :
    det u v=(∑ t, reversal ((paint c hc).frame t))-Fintype.card (TorusCell a b) := by
  let n : ℤ := Fintype.card (TorusCell a b)
  have index_eq : n=normSq a b := by rw [←cell_order ha hb cop,Nat.card_eq_fintype_card]
  have hn : n≠0 := by have := hb.trans ha; rw [index_eq]; unfold normSq; positivity
  have period_det : det (periodMap a b u) (periodMap a b v)=n*det u v := by
    rw [index_eq]; simp [det,periodMap,normSq]; ring
  have A (x) := six_orders (Equiv.ofBijective _ (hc.A x))
  have B (x) := six_orders (Equiv.ofBijective _ (hc.B x))
  change ∀ x,area _ _ (c x)=2*reversal ((paint c hc).frame (false,x))-1 at A
  change ∀ x,area _ _ (atB c x)=2*reversal ((paint c hc).frame (true,x))-1 at B
  have m := mixed_area c hc _ _ closed_flat closed_left
  simp_rw [A,B] at m
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,←hu,←hv,period_det] at m
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change n*(_+_)=2*(n*det u v) at m
  apply mul_left_cancel₀ hn
  apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
  dsimp only [n] at m ⊢
  linear_combination -m

end
end Toroidal.HoneycombParity
