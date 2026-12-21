/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PortCases
import JFlat.MiddleLaw

/-! Read the exact field multiplier from the middle tile code. A shared
exterior always passes the parity and degree guards. -/
namespace JFlat.Disk.Transfer

open Middle
variable {p : Ports} {j : Fin 4}
def stepDegree (j : Fin 4) : ℤ := shift[j.val]!

def index (p : Ports) : Nat :=
  root (middleEuler p.colors 1 + 2 * middleEuler p.colors 2)

theorem layout_of (u : Active p j) :
    ∃ i k : Fin 3, p.colors = layout j.val i.val k.val ∧ (i = k ↔ j = 2) := by
  rcases four j with rfl|rfl|rfl|rfl
  · obtain ⟨h,t,m⟩ := u
    exact ⟨p.a,p.b,by simp [Ports.colors,layout,h,t],by simp [m]⟩
  · obtain ⟨h,t,m⟩ := u
    exact ⟨p.a,p.c,by simp [Ports.colors,layout,h,t],by simp [m]⟩
  · obtain ⟨h,t,m⟩ := u
    exact ⟨p.a,p.a,by simp [Ports.colors,layout,h,t,m],by simp⟩
  · obtain ⟨h,t,m⟩ := u
    exact ⟨p.a,p.b,by simp [Ports.colors,layout,h,t],by simp [m]⟩

set_option maxRecDepth 4000 in
theorem code_layout (j : Fin 4) (i k : Fin 3) (a : i = k ↔ j = 2) :
    let L := layout j.val i.val k.val
    middle j.val L = some (root (middleEuler L 1 + 2 * middleEuler L 2)) := by
  revert j i k
  decide

theorem code_iff (p : Ports) (j : Fin 4) :
    middle j.val p.colors = some (index p) ↔ Fits p j ∧ Fits p (j+1) := by
  rw [shared]
  constructor
  · intro h
    have t := (from_code h).1
    rcases four j with rfl|rfl|rfl|rfl <;>
      simp [Active,shape,Fin.val_inj] at * <;> grind
  intro v
  obtain ⟨i,k,t,h⟩ := layout_of v
  rw [index,t]
  exact code_layout j i k h

theorem tile (a : Active p j) :
    (∃! q, valid j.val q = true ∧ trace j.val q = p.colors) ∧
    middleEuler p.colors 0 + middleEuler p.colors 1 + middleEuler p.colors 2 = -stepDegree j := by
  have h := (code_iff p j).mpr ((shared p j).mpr a)
  exact ⟨extension j.isLt rfl h,(from_code h).2⟩

variable {K : Type} [Field K] (r : Roots K)

def weight (p : Ports) := r.val (index p)

theorem nonzero (p : Ports) : weight r p ≠ 0 := by
  rw [weight,index,r.power]
  exact zpow_ne_zero _ r.nonzero

def colorRoot (i : Fin 3) := r.w ^ i.val

theorem local_weight (i k : Fin 3)
    (l : p.colors = layout j.val i.val k.val) :
    (i = k → weight r p = colorRoot r i) ∧
    (i ≠ k → weight r p ^ 2 = colorRoot r i + colorRoot r k) := by
  rw [weight,index,l,omission,omission]
  have cases3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
  have b : (r.w+1)*(r.w+1) = r.w := by
    exact (r.mul (x:=3) (y:=3) (by decide) (by decide)).2.symm
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 k with rfl|rfl|rfl <;>
    norm_num [colorRoot,cost,root,Roots.val,pow_two,r.square,b,r.twice,r.two] <;>
    grind [r.twice,r.two,r.square]

end JFlat.Disk.Transfer
