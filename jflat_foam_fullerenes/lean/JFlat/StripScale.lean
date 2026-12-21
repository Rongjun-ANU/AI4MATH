/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.StripCollars

/-! The two successive stacks have lengths one quarter, one quarter and
one half. Restore the lengths one, one and three used for sewing. -/
namespace JFlat.Disk.MarkedInput.CutTests
noncomputable section
open Set Topology
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open Unbounded Unbounded.Shell Unbounded.Shell.Joint
open Standard Standard.Slab Standard.Slab.WebObject
open Cellular Cellular.Intrinsic Film.Boundary
open PL (Space Plane atLevel xy)
open scoped Classical

namespace Stage

open Cellular.Extension

def spread : Space ≃ₜ Space where
  toFun x := atLevel (xy x) (max (4 * PL.up x) (6 * PL.up x - 1))
  invFun x := atLevel (xy x) (min (PL.up x/4) ((PL.up x+1)/6))
  left_inv x := by
    ext <;> simp [atLevel,xy,PL.up,min_def,max_def]; split_ifs <;> linarith
  right_inv x := by
    ext <;> simp [atLevel,xy,PL.up,min_def,max_def]; split_ifs <;> linarith
  continuous_toFun := by unfold atLevel xy PL.up; fun_prop
  continuous_invFun := by unfold atLevel xy PL.up; fun_prop

theorem first {x : Space} (s : x ∈ Standard.slab) :
    spread (half 0 (half 0 x)) = x := by
  have h : PL.up x ≤ 1 := s.2
  change atLevel (xy x) (max (4*((0+(0+PL.up x)/2)/2)) (6*((0+(0+PL.up x)/2)/2)-1)) = x
  rw [max_eq_left (by linarith),show 4*((0+(0+PL.up x)/2)/2) = PL.up x by ring]
  rfl

theorem second {x : Space} (s : x ∈ Standard.slab) :
    spread (half 0 (half 1 x)) = atLevel (xy x) (1 + PL.up x) := by
  have h : PL.up x ≤ 1 := s.2
  change atLevel (xy x) (max (4*((0+(1+PL.up x)/2)/2)) (6*((0+(1+PL.up x)/2)/2)-1)) = _
  rw [max_eq_left (by linarith),show 4*((0+(1+PL.up x)/2)/2) = 1 + PL.up x by ring]

theorem sections {w : Web} {V : View w} (D : Body V) (d : D.height = 1)
    {S U : Set Space} {L : Set PL.Plane} (s : S ⊆ Standard.slab)
    (l : ∀ u, atLevel u 1 ∈ S ↔ u ∈ L) (t : ∀ x ∈ U, 0 ≤ PL.up x) :
    spread '' paste (paste S (Scene.bandAt L)) (third '' U) =
      pad 1 S ∪ dock D false '' U := by
  rw [Extension.split (show Below 1 S from fun _ e => (s e).2),paste,paste,
    image_union,image_union,image_union,image_image,image_image,image_image,
    image_image,image_image,image_image]
  congr 1
  · congr 1
    · exact (show EqOn (fun x => spread (half 0 (half 0 x))) id S from
        fun _ e => first (s e)).image_eq.trans (image_id _)
    ext y
    constructor
    · rintro ⟨x,⟨h,k⟩,rfl⟩
      dsimp only
      rw [second h]
      exact ⟨le_add_of_nonneg_right h.1,add_le_add_right h.2 _,(l _).mpr k⟩
    rintro ⟨a,b,c⟩
    refine ⟨atLevel (xy y) (PL.up y-1),⟨?_,(l _).mp c⟩,?_⟩
    · change PL.up y-1 ∈ Icc (0:ℝ) 1
      constructor <;> linarith
    dsimp only
    rw [second (x:=atLevel (xy y) (PL.up y-1)) (by change PL.up y-1 ∈ Icc (0:ℝ) 1; constructor <;> linarith)]
    change atLevel (xy y) (1+(PL.up y-1)) = y
    rw [show 1+(PL.up y-1) = PL.up y by ring]
    rfl
  apply EqOn.image_eq
  intro x hx
  change atLevel (xy x) (max (4*((1+PL.up x/3)/2)) (6*((1+PL.up x/3)/2)-1)) =
    atLevel (xy x) (D.height + 1 + PL.up x)
  rw [max_eq_right (by linarith [t x hx]),d]
  congr 1
  ring

end Stage

end
end JFlat.Disk.MarkedInput.CutTests
