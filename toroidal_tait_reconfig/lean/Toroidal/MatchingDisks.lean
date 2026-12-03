import Toroidal.AmbientParity
import Toroidal.SwitchCurves

namespace Toroidal.MatchingDisks
open Ribbon

/-- The disk chart is a rectangle. Its right edge is traversed in the opposite
vertical sense to its left edge when following the oriented boundary. -/
def height (bit : Bool) : ℝ := if bit then 1 else -1

def strand (u v : Bool) (t : ℝ) : ℝ × ℝ :=
  (t,(1-t)*height u-t*height v)

def otherStrand (u v : Bool) (t : ℝ) : ℝ × ℝ :=
  (t,-((1-t)*height u-t*height v))

theorem meeting (u v : Bool) (s t : ℝ) :
    strand u v s=otherStrand u v t ↔ u=v ∧ s=1/2 ∧ t=1/2 := by
  simp only [strand,otherStrand,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,e⟩
    cases u <;> cases v <;> norm_num [height] at e <;> norm_num <;> linarith
  · rintro ⟨rfl,rfl,rfl⟩; cases u <;> norm_num [height]

/-- The two affine tangent vectors have nonzero determinant at a crossing. -/
theorem transverse (u v : Bool) (meet : ∃ s t, strand u v s=otherStrand u v t) :
    (1:ℝ)*(height u+height v)-(-(height u+height v))*1≠0 := by
  obtain ⟨s,t,h⟩ := meet
  obtain ⟨rfl,_,_⟩ := (meeting _ _ _ _).1 h
  cases u <;> norm_num [height]

theorem chart_parity (u v : Bool) :
    (∃ s t, 0<s ∧ s<1 ∧ 0<t ∧ t<1 ∧ strand u v s=otherStrand u v t) ↔
    alternating (exits u v)=true := by
  have alt : ∀ i j, alternating (exits i j)=true ↔ i=j := by decide
  rw [alt]
  constructor
  · rintro ⟨s,t,_,_,_,_,h⟩; exact ((meeting _ _ _ _).1 h).1
  · rintro rfl; exact ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by norm_num,(meeting _ _ _ _).2 ⟨rfl,rfl,rfl⟩⟩

end Toroidal.MatchingDisks

namespace Toroidal.Cellular.Carrier
open Dir Rotation
variable {V E I D : Type*} [Fintype V] [Fintype E] [Fintype I] [Fintype D]
  {M : Rotation V E} {A : Rotation (V ⊕ I) D} (J : Carrier M A)

def parity (c : Tait M) :=
  A.intersection (A.classOf (J.extend (c.bicolored left))) (A.classOf (J.extend (c.bicolored flat)))

theorem ambient_kempe (c g : Tait M) (r s : Dir) (inside : V → Bool)
    (sw : c.switchOn g r s inside) : J.parity c=J.parity g :=
  (J.intersection_restrict _ _).trans ((c.kempe_invariant g r s inside sw).trans
    (J.intersection_restrict _ _).symm)

theorem ambient_signature (c g : Tait M) :
    (if J.parity c+J.parity g=0 then (1:ℤ) else -1) =
      ∏ v, ((Equiv.Perm.sign (g.frame v*(c.frame v)⁻¹) : ℤˣ) : ℤ) := by
  unfold parity
  rw [J.intersection_restrict,J.intersection_restrict]
  exact c.relative_signature g

end Toroidal.Cellular.Carrier
