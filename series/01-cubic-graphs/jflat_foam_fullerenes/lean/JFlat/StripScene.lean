/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutSamples
import JFlat.SewnRealization

/-! The height-three film as a marked slab scene. Its singular set
consists of the segments incident with three triangles. -/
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
open Sweep
variable {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
  {b c : Bool} {m : (a.web[j]!,b) ∈ Disk.marked} {n : (a.web[(j+1)%4]!,c) ∈ Disk.marked}

variable (P : Strip a j V W)

theorem axes (B : Film.Triangulated P) : Wires (P.support \ P.regular) := by
  have sub : Film.singular (Film.scene a j) ⊆ P.support := by
    rw [B.carrier]
    rintro _ ⟨e,h,t,⟨l,r⟩,rfl⟩
    obtain ⟨A,k,q,u⟩ := Film.bar_endpoints (List.mem_filter.mp h).1
    exact ⟨_,k,Film.closed_mix _ _ _ (Film.atNode q) (Film.atNode u) l r⟩
  rw [B.regular_locus,sdiff_sdiff_cancel_left sub,Film.singular]
  generalize Film.tripleLines (Film.scene a j) = L
  induction L with
  | nil =>
    simp only [List.not_mem_nil,false_and,exists_false,ofPred_false]
    exact .nil
  | cons e l ih =>
    have eq : {x | ∃ f ∈ e::l, ∃ t ∈ Icc (0:ℝ) 1, mix f.1.point f.2.point t = x} =
      Between e.1.point e.2.point ∪
      {x | ∃ f ∈ l, ∃ t ∈ Icc (0:ℝ) 1, mix f.1.point f.2.point t = x} := by
        ext
        simp [Between,PL.Cone.ray,mix,or_and_right,exists_or]
    rw [eq]
    exact .cons ⟨_,_,rfl⟩ ih

def third : Space ≃ₜ Space where
  toFun x := atLevel (xy x) (PL.up x/3)
  invFun x := atLevel (xy x) (3*PL.up x)
  left_inv x := by ext <;> simp [atLevel,xy,PL.up]; ring
  right_inv x := by ext <;> simp [atLevel,xy,PL.up]
  continuous_toFun := by unfold atLevel xy PL.up; fun_prop
  continuous_invFun := by unfold atLevel xy PL.up; fun_prop

theorem wires {U : Set Space} (m : Wires U) : Wires (third '' U) := by
  induction m with
  | nil => rw [image_empty]; exact .nil
  | cons q _ ih =>
    obtain ⟨x,y,rfl⟩ := q
    have e : third '' Between x y = Between (third x) (third y) := by
      rw [Between,Between,image_image]
      apply EqOn.image_eq
      intro t _
      ext <;> simp [third,PL.Cone.ray,atLevel,xy,PL.up]; ring
    rw [image_union,e]
    exact .cons ⟨_,_,rfl⟩ ih

theorem bounds {x : Space} (m : x ∈ P.support) : third x ∈ Standard.slab := by
  obtain ⟨l,r⟩ := P.bounds x m
  change PL.up x/3 ∈ Icc (0:ℝ) 1
  exact ⟨by linarith,by linarith⟩

def slabFilm : Scene where
  body := third '' P.support
  seam := third '' (P.support \ P.regular)
  dots := []
  inside := by rintro _ ⟨x,m,rfl⟩; exact bounds P m
  graph := by rintro _ ⟨x,m,rfl⟩; exact bounds P m.1
  valid := by simp

def Models := ∀ x ∈ P.support, PL.up x ∈ Ioo (0:ℝ) 3 →
  Local.Ordinary P.support (P.support \ P.regular) x

theorem foam (B : Film.Triangulated P) (k : Models P) : Scene.Foam (slabFilm P) := by
  refine ⟨?_,wires (axes P B),image_mono sdiff_subset,?_,by simp [slabFilm]⟩
  · change PL.Polyhedral (third '' P.support)
    have e : (third : Space → Space) = PL.axis 0 (1/3) := by
      funext x
      ext <;> simp [third,PL.axis,atLevel,PL.up,xy]; ring
    rw [e]
    exact P.polyhedral.axis_image _ _
  · rintro _ ⟨x,h,rfl⟩ t
    change PL.up x/3 ∈ Ioo (0:ℝ) 1 at t
    exact Scene.carry (k x h ⟨by linarith [t.1],by linarith [t.2]⟩) third
      (Filter.Eventually.of_forall fun _ => third.injective.mem_set_image.symm)
      third.injective.mem_set_image.symm

end Stage

end
end JFlat.Disk.MarkedInput.CutTests
