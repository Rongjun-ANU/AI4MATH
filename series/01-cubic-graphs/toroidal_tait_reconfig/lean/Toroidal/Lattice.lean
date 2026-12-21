import Toroidal.Freezing
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace Toroidal

def w₁ (a b : ℤ) : Cell := (a, -b)
def w₂ (a b : ℤ) : Cell := (b, a+b)

def periodMap (a b : ℤ) : Cell →+ Cell where
  toFun u := (u.1*a+u.2*b, -u.1*b+u.2*(a+b))
  map_zero' := by simp
  map_add' u v := by ext <;> simp <;> ring

def lattice (a b : ℤ) : AddSubgroup Cell := (periodMap a b).range
abbrev TorusCell (a b : ℤ) := Cell ⧸ lattice a b
abbrev project (a b : ℤ) := QuotientAddGroup.mk' (lattice a b)

theorem period₁ (a b : ℤ) : project a b (w₁ a b) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨(1,0),by simp [w₁,periodMap]⟩

theorem period₂ (a b : ℤ) : project a b (w₂ a b) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨(0,1),by simp [w₂,periodMap]⟩

end Toroidal
