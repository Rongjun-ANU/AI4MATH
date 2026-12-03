import Toroidal.Lattice
import Mathlib.Tactic

namespace Toroidal
namespace Disk

/-- A short difference in the ideal lattice has one of the seven possible
coefficient pairs (including zero). This proof uses the adjugate of W. -/
theorem short_period {a b p q : ℤ} (ab : b < a) (b0 : 0 < b)
    (x y : ℤ) (hx : x = p*a+q*b) (hy : y = -p*b+q*(a+b))
    (bx : |x| < 2*a) (by_ : |y| < 2*a) (bd : |x-y| < 2*a) :
    -1 ≤ p ∧ p ≤ 1 ∧ -1 ≤ q ∧ q ≤ 1 ∧ -1 ≤ p-q ∧ p-q ≤ 1 := by
  let k := a*a+a*b+b*b
  have a0 := b0.trans ab
  have k0 : 0 < k := by dsimp [k]; positivity
  have bound (c u v : ℤ) (id : k*c = a*u+b*v) (hu : |u| < 2*a) (hv : |v| < 2*a) :
      -1 ≤ c ∧ c ≤ 1 := by
    have U := abs_lt.mp hu; have V := abs_lt.mp hv
    have lo := add_lt_add (mul_lt_mul_of_pos_left U.1 a0) (mul_lt_mul_of_pos_left V.1 b0)
    have hi := add_lt_add (mul_lt_mul_of_pos_left U.2 a0) (mul_lt_mul_of_pos_left V.2 b0)
    have b2 := mul_pos b0 b0
    have l : k*(-2) < k*c := by rw [id]; dsimp [k]; linarith
    have r : k*c < k*2 := by rw [id]; dsimp [k]; linarith
    have := lt_of_mul_lt_mul_left l k0.le
    have := lt_of_mul_lt_mul_left r k0.le
    omega
  have P := bound p x (x-y) (by dsimp [k]; rw [hx,hy]; ring) bx bd
  have Q := bound q y x (by dsimp [k]; rw [hx,hy]; ring) by_ bx
  have J := bound (p-q) (x-y) (-y) (by dsimp [k]; rw [hx,hy]; ring) bd (by simpa using by_)
  exact ⟨P.1,P.2,Q.1,Q.2,J⟩

/-- A sector is the unrotated rectangle or one of its two rotations.
Each rectangle has b columns and a rows. Its first b rows belong to the disk. -/
inductive Sector | base | rot | rot2 deriving DecidableEq, Repr
instance : Fintype Sector := ⟨{.base,.rot,.rot2},fun s => by cases s <;> decide⟩

def chart (side : Bool) : Sector → Cell → Cell
  | .base, z => z
  | .rot, z => (-z.2-1,z.1-z.2-(if side then 0 else 1))
  | .rot2, z => (z.2-z.1-(if side then 1 else 0),-z.1-1)

def unchart (side : Bool) (s : Sector) : Cell → Cell :=
  chart side (match s with | .base => .base | .rot => .rot2 | .rot2 => .rot)

theorem chart_unchart (side : Bool) (s : Sector) (z : Cell) :
    chart side s (unchart side s z) = z := by
  cases side <;> cases s <;> ext <;> simp [chart,unchart] <;> omega

def Valid (a b : ℤ) (z : Cell) : Prop := 0 ≤ z.1 ∧ z.1 < b ∧ 0 ≤ z.2 ∧ z.2 < a

theorem extent {a b : ℤ} (ab : b < a) (side : Bool) (s : Sector) (u : Cell) (hu : Valid a b u) :
    let z := chart side s u;
    -a ≤ z.1 ∧ z.1 < a ∧ -a ≤ z.2 ∧ z.2 < a ∧ 1-a ≤ z.1-z.2 ∧ z.1-z.2 ≤ a := by
  cases side <;> cases s <;> simp [chart,Valid] at * <;> omega

theorem chart_injective {a b : ℤ} (ab : b < a) (b0 : 0 < b)
    (side : Bool) (s t : Sector) (u v : Cell) (hu : Valid a b u) (hv : Valid a b v)
    (eq : project a b (chart side s u) = project a b (chart side t v)) : s=t ∧ u=v := by
  obtain ⟨⟨p,q⟩,h⟩ := QuotientAddGroup.eq_iff_sub_mem.mp eq
  let x := (chart side s u).1-(chart side t v).1
  let y := (chart side s u).2-(chart side t v).2
  have hx : x = p*a+q*b := (congrArg Prod.fst h).symm
  have hy : y = -p*b+q*(a+b) := (congrArg Prod.snd h).symm
  have es := extent ab side s u hu
  have et := extent ab side t v hv
  have bounds := short_period ab b0 x y hx hy (by dsimp [x]; rw [abs_lt]; omega)
    (by dsimp [y]; rw [abs_lt]; omega) (by dsimp [x,y]; rw [abs_lt]; omega)
  obtain ⟨_,_,_,_,_,_⟩ := bounds
  clear es et h eq
  have hp : p = -1 ∨ p = 0 ∨ p = 1 := by omega
  have hq : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
    cases side <;> cases s <;> cases t <;>
    simp_all [x,y,chart,Valid,Prod.ext_iff] <;> omega

abbrev Slot (a b : ℕ) := Sector × Fin b × Fin a

def atCell (a b : ℕ) (side : Bool) (u : Slot a b) : TorusCell a b :=
  project a b (chart side u.1 ((u.2.1.val : ℤ),(u.2.2.val : ℤ)))

theorem slot_injective {a b : ℕ} (ab : b < a) (b0 : 0 < b) (side : Bool) :
    Function.Injective (atCell a b side) := by
  rintro ⟨s,i,j⟩ ⟨t,h,k⟩ eq
  obtain ⟨st,ij⟩ := chart_injective (by exact_mod_cast ab) (by exact_mod_cast b0)
    side s t ((i.val:ℤ),(j.val:ℤ)) ((h.val:ℤ),(k.val:ℤ))
    (by simp [Valid]) (by simp [Valid]) eq
  subst t
  have I := congrArg Prod.fst ij
  have J := congrArg Prod.snd ij
  change (i.val : ℤ) = h.val at I
  change (j.val : ℤ) = k.val at J
  congr 2 <;> apply Fin.ext
  · exact_mod_cast I
  · exact_mod_cast J

end Disk
end Toroidal
