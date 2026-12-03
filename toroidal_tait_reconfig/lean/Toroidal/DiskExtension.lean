import Toroidal.MarkedGluing
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

namespace Toroidal.DiskExtension
open FlatHexagons Metric Topology Set Filter
noncomputable section
abbrev Ball := closedBall (0:Plane) 1
abbrev Circle := sphere (0:Plane) 1
private abbrev Punctured := ({0}ᶜ : Set Plane)
private abbrev polar := homeomorphSphereProd Plane 1 one_pos

private def away (e : Circle ≃ₜ Circle) : Punctured ≃ₜ Punctured :=
  polar.trans ((e.prodCongr (Homeomorph.refl _)).trans polar.symm)

private theorem away_norm (e : Circle ≃ₜ Circle) (x : Punctured) : ‖((away e x).val)‖=‖x.val‖ := by
  change ‖(polar x).2.val • (e (polar x).1).val‖=‖x.val‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (polar x).2.property,(mem_sphere_zero_iff_norm.mp (e _).property)]
  simp [polar]

private def cone (e : Circle ≃ₜ Circle) (x : Plane) : Plane :=
  if h : x∈Punctured then (away e ⟨x,h⟩).val else 0

private theorem cone_norm (e : Circle ≃ₜ Circle) (x : Plane) : ‖cone e x‖=‖x‖ := by
  by_cases h : x∈Punctured
  · simpa only [cone,dite_eq_left h] using away_norm e ⟨x,h⟩
  · have z : x=0 := by simpa using h
    simp [cone,z]

private theorem inverse (e : Circle ≃ₜ Circle) (x : Plane) : cone e.symm (cone e x)=x := by
  by_cases hx : x∈Punctured
  · have h₁ : cone e x=(away e ⟨x,hx⟩).val := dite_eq_left hx
    rw [h₁,cone,dite_eq_left (away e ⟨x,hx⟩).property]
    exact congrArg Subtype.val ((away e).symm_apply_apply ⟨x,hx⟩)
  · have z : x=0 := by simpa using hx
    simp [z,cone]

private theorem cont (e : Circle ≃ₜ Circle) : Continuous (cone e) := by
  apply continuous_iff_continuousAt.mpr; intro x
  by_cases hx : x∈Punctured
  · have c : ContinuousOn (cone e) Punctured := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun (p : Punctured) => cone e p.val)
      have eq : (fun (p : Punctured) => cone e p.val) = Subtype.val ∘ away e := funext (fun p => dite_eq_left p.property)
      rw [eq]; exact continuous_subtype_val.comp (away e).continuous
    exact c.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  · have z : x=0 := by simpa using hx
    subst x
    rw [Metric.continuousAt_iff]
    intro ε he
    exact ⟨ε,he,fun y hy => by simpa [cone_norm,show cone e 0=0 by simp [cone]] using hy⟩

/-- Radial extension of any prescribed boundary homeomorphism. -/
def extend (e : Circle ≃ₜ Circle) : Ball ≃ₜ Ball where
  toFun p := ⟨cone e p.val,by simpa only [mem_closedBall,dist_zero_right,cone_norm] using p.property⟩
  invFun p := ⟨cone e.symm p.val,by simpa only [mem_closedBall,dist_zero_right,cone_norm] using p.property⟩
  left_inv p := Subtype.ext (inverse e p.val)
  right_inv p := Subtype.ext (inverse e.symm p.val)
  continuous_toFun := Continuous.subtype_mk ((cont e).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk ((cont e.symm).comp continuous_subtype_val) _

theorem extends_boundary (e : Circle ≃ₜ Circle) (p : Circle) :
    (extend e ⟨p.val,sphere_subset_closedBall p.property⟩).val=(e p).val := by
  have hp := mem_sphere_zero_iff_norm.mp p.property
  have hn : p.val∈Punctured := by
    change p.val≠0; intro eq; simp [eq] at hp
  change cone e p.val=(e p).val
  rw [cone,dite_eq_left hn]
  have dir : (polar ⟨p.val,hn⟩).1=p := by apply Subtype.ext; simp [polar,hp]
  change (polar ⟨p.val,hn⟩).2.val • (e (polar ⟨p.val,hn⟩).1).val=(e p).val
  rw [dir]; simp [polar,hp]

end
end Toroidal.DiskExtension
