import Toroidal.ModelFace
import Toroidal.SquareBoundary
import Toroidal.DiskExtension

/-! Extend the prescribed side parameters of a closed standard hexagon
to a homeomorphism onto the parameter square of a physical face. -/
namespace Toroidal.HexCap
open PortalSquare FlatHexagons Set Topology Filter Metric
noncomputable section
private theorem box (p : Square) : ‖SquareBoundary.center p‖≤1 := by
  change max |2*p.1.val-1| |2*p.2.val-1|≤1
  rw [max_le_iff,abs_le,abs_le]
  constructor <;> constructor <;> linarith [p.1.property.1,p.1.property.2,p.2.property.1,p.2.property.2]

private def uncenter (x : DiskExtension.Ball) : Square :=
  let limits : max |x.val.1| |x.val.2|≤1 := mem_closedBall_zero_iff.mp x.property
  (⟨(x.val.1+1)/2,by obtain ⟨l,h⟩ := abs_le.mp (le_max_left _ _ |>.trans limits); constructor <;> linarith⟩,
   ⟨(x.val.2+1)/2,by obtain ⟨l,h⟩ := abs_le.mp (le_max_right _ _ |>.trans limits); constructor <;> linarith⟩)

private def square : Square ≃ₜ DiskExtension.Ball where
  toFun p := ⟨SquareBoundary.center p,mem_closedBall_zero_iff.mpr (box p)⟩
  invFun := uncenter
  left_inv p := by apply Prod.ext <;> apply Subtype.ext <;> dsimp [uncenter,SquareBoundary.center] <;> ring
  right_inv p := by apply Subtype.ext; apply Prod.ext <;> dsimp [uncenter,SquareBoundary.center] <;> ring
  continuous_toFun := by unfold SquareBoundary.center; fun_prop
  continuous_invFun := by unfold uncenter; fun_prop

private theorem rim (x : DiskExtension.Circle) : ¬Inside (square.symm ⟨x.val,sphere_subset_closedBall x.property⟩) := by
  intro h
  have eq : max |x.val.1| |x.val.2|=1 := mem_sphere_zero_iff_norm.mp x.property
  change (0<(x.val.1+1)/2 ∧ (x.val.1+1)/2<1 ∧ 0<(x.val.2+1)/2 ∧ (x.val.2+1)/2<1) at h
  have small : max |x.val.1| |x.val.2|<1 := by rw [max_lt_iff,abs_lt,abs_lt]; grind
  linarith

private def boundary : SquareBoundary.Wall ≃ₜ DiskExtension.Circle where
  toFun p := ⟨SquareBoundary.center p.val,mem_sphere_zero_iff_norm.mpr (SquareBoundary.unit p)⟩
  invFun p := ⟨square.symm ⟨p.val,sphere_subset_closedBall p.property⟩,rim p⟩
  left_inv p := Subtype.ext (square.symm_apply_apply p.val)
  right_inv p := Subtype.ext (congrArg (fun x : DiskExtension.Ball => x.val) (square.apply_symm_apply ⟨p.val,sphere_subset_closedBall p.property⟩))
  continuous_toFun := by unfold SquareBoundary.center; fun_prop
  continuous_invFun := (square.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

private theorem nonnegative (p : Plane) : 0≤FlatHexagons.gauge p := (abs_nonneg _).trans (le_max_left _ _)
private theorem gauge_pos {p : Plane} (ne : p≠0) : 0<FlatHexagons.gauge p := by
  by_contra! h
  simp [FlatHexagons.gauge,max_le_iff,abs_le] at h
  apply ne; apply Prod.ext <;> dsimp <;> linarith
private theorem rescale (a : ℝ) (ha : 0≤a) (x : Plane) : FlatHexagons.gauge (a • x)=a*FlatHexagons.gauge x := by
  change max |2*(a*x.1)+a*x.2| (max |a*x.1+2*(a*x.2)| |a*x.1-a*x.2|)=_
  rw [show 2*(a*x.1)+a*x.2=a*(2*x.1+x.2) by ring,show a*x.1+2*(a*x.2)=a*(x.1+2*x.2) by ring,←mul_sub]
  simp [FlatHexagons.gauge,abs_mul,abs_of_nonneg ha,mul_max_of_nonneg _ _ ha]
private theorem gauge_zero : FlatHexagons.gauge 0=0 := by norm_num [FlatHexagons.gauge]
private theorem continuous_gauge : Continuous FlatHexagons.gauge := by unfold FlatHexagons.gauge; fun_prop

private def direction (x : ({0}ᶜ : Set Plane)) : ModelFace.Wall :=
  ⟨(FlatHexagons.gauge x.val)⁻¹ • x.val,by rw [rescale _ (inv_nonneg.mpr (nonnegative _)),inv_mul_cancel₀ (gauge_pos x.property).ne']⟩
private theorem continuous_dir : Continuous direction :=
  (((continuous_gauge.comp continuous_subtype_val).inv₀ (fun x => (gauge_pos x.property).ne')).smul continuous_subtype_val).subtype_mk _

variable (e : ModelFace.Wall ≃ₜ SquareBoundary.Wall)
private def cone (x : Plane) : Plane :=
  if h : x∈({0}ᶜ : Set Plane) then FlatHexagons.gauge x • (boundary (e (direction ⟨x,h⟩))).val else 0
private theorem cone_norm (x : Plane) : ‖cone e x‖=FlatHexagons.gauge x := by
  by_cases h : x∈({0}ᶜ : Set Plane)
  · rw [cone,dite_eq_left h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (nonnegative _),mem_sphere_zero_iff_norm.mp (boundary _).property,mul_one]
  · have z : x=0 := by simpa using h
    rw [cone,dite_eq_right h,z,norm_zero,gauge_zero]
private theorem continuous_cone : Continuous (cone e) := by
  apply continuous_iff_continuousAt.mpr; intro x
  by_cases h : x∈({0}ᶜ : Set Plane)
  · have co : ContinuousOn (cone e) ({0}ᶜ : Set Plane) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun p : ({0}ᶜ : Set Plane) => cone e p.val)
      have eq : (fun p : ({0}ᶜ : Set Plane) => cone e p.val)=
        (fun p => FlatHexagons.gauge p.val • (boundary (e (direction p))).val) := funext fun p => dite_eq_left p.property
      rw [eq]
      exact (continuous_gauge.comp continuous_subtype_val).smul
        (continuous_subtype_val.comp (boundary.continuous.comp (e.continuous.comp continuous_dir)))
    exact co.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds h)
  · have z : x=0 := by simpa using h
    subst x
    have zero : cone e 0=0 := by simp [cone]
    rw [ContinuousAt,zero,tendsto_zero_iff_norm_tendsto_zero]
    simpa only [cone_norm,gauge_zero] using (continuous_gauge.tendsto (0:Plane))

private theorem compact_region : IsCompact {p : Plane | FlatHexagons.gauge p≤1} := by
  apply (isCompact_Icc (a:=((-1,-1):Plane)) (b:=(1,1))).of_isClosed_subset (isClosed_le continuous_gauge continuous_const)
  intro p h; simp [FlatHexagons.gauge,max_le_iff,abs_le] at h
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

/-- Radial extension of arbitrary boundary data between the model hexagon
and the closed parameter square. -/
theorem extend : ∃ h : ModelFace.Hex ≃ₜ Square, ∀ z : ModelFace.Wall, h ⟨z.val,z.property.le⟩=(e z).val := by
  let f : C(ModelFace.Hex,DiskExtension.Ball) :=
    ⟨fun p => ⟨cone e p.val,mem_closedBall_zero_iff.mpr ((cone_norm e _).trans_le p.property)⟩,
      ((continuous_cone e).comp continuous_subtype_val).subtype_mk _⟩
  have injective : Function.Injective f := by
    intro p q eq
    have same : cone e p.val=cone e q.val := congrArg Subtype.val eq
    have rad : FlatHexagons.gauge p.val=FlatHexagons.gauge q.val := (cone_norm e _).symm.trans ((congrArg norm same).trans (cone_norm e _))
    by_cases pz : p.val=0
    · have qz : q.val=0 := by by_contra ne; have := gauge_pos ne; rw [←rad,pz,gauge_zero] at this; exact lt_irrefl _ this
      exact Subtype.ext (pz.trans qz.symm)
    have qz : q.val≠0 := by intro z; have := gauge_pos pz; rw [rad,z,gauge_zero] at this; exact lt_irrefl _ this
    rw [cone,dite_eq_left (show p.val∈({0}ᶜ : Set Plane) from pz),cone,dite_eq_left (show q.val∈({0}ᶜ : Set Plane) from qz),rad] at same
    have dirs := (e.injective (boundary.injective (Subtype.ext (smul_right_injective _ (gauge_pos qz).ne' same))))
    have scaled := congrArg Subtype.val dirs
    change (FlatHexagons.gauge p.val)⁻¹ • p.val=(FlatHexagons.gauge q.val)⁻¹ • q.val at scaled
    rw [rad] at scaled
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero (gauge_pos qz).ne') scaled)
  have sur : Function.Surjective f := by
    intro q
    by_cases z : q.val=0
    · exact ⟨⟨0,gauge_zero.le.trans zero_le_one⟩,Subtype.ext (by simp [f,cone,z])⟩
    have r := norm_pos_iff.mpr z
    let y : DiskExtension.Circle := ⟨‖q.val‖⁻¹ • q.val,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r),inv_mul_cancel₀ r.ne'])⟩
    let x := e.symm (boundary.symm y)
    let p := ‖q.val‖ • x.val
    have gp : FlatHexagons.gauge p=‖q.val‖ := by dsimp only [p]; rw [rescale _ r.le,x.property,mul_one]
    have nz : p≠0 := by intro zero; rw [zero,gauge_zero] at gp; exact r.ne gp
    have dir : direction ⟨p,nz⟩=x := by
      apply Subtype.ext; change (FlatHexagons.gauge p)⁻¹ • (‖q.val‖ • x.val)=x.val; rw [gp,smul_smul,inv_mul_cancel₀ r.ne',one_smul]
    refine ⟨⟨p,gp.trans_le (mem_closedBall_zero_iff.mp q.property)⟩,Subtype.ext ?_⟩
    change cone e p=q.val
    rw [cone,dite_eq_left (show p∈({0}ᶜ : Set Plane) from nz),gp,dir]
    change ‖q.val‖ • (boundary (e (e.symm (boundary.symm y)))).val=q.val
    rw [e.apply_symm_apply,boundary.apply_symm_apply]; change ‖q.val‖ • (‖q.val‖⁻¹ • q.val)=_
    rw [smul_smul,mul_inv_cancel₀ r.ne',one_smul]
  let : CompactSpace ModelFace.Hex := isCompact_iff_compactSpace.mp compact_region
  let h := (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨f.continuous,f.continuous.isClosedMap,injective,sur⟩).homeomorph
  refine ⟨h.trans square.symm,fun z => ?_⟩
  apply square.injective
  change square (square.symm (f _))=square (e z).val
  rw [square.apply_symm_apply]; apply Subtype.ext
  have nz : z.val≠0 := by intro t; have eq := z.property; rw [t,gauge_zero] at eq; norm_num at eq
  have dir : direction ⟨z.val,nz⟩=z := Subtype.ext (by change (FlatHexagons.gauge z.val)⁻¹ • z.val=z.val; rw [z.property,inv_one,one_smul])
  change cone e z.val=SquareBoundary.center (e z).val
  rw [cone,dite_eq_left (show z.val∈({0}ᶜ : Set Plane) from nz),dir,z.property,one_smul]; rfl

end
end Toroidal.HexCap
