import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.LocalAtTarget
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

/-! A disk chart for bounded open planar regions with interval horizontal sections. -/
namespace Toroidal.StripDisk
open Set MeasureTheory Metric Topology
noncomputable section
abbrev Plane := ℝ × ℝ

private theorem interval {s : Set ℝ} {A B : ℝ} (op : IsOpen s) (ne : s.Nonempty)
    (bound : s ⊆ Icc A B) (between : ∀ x∈s, ∀ y∈s, Icc x y ⊆ s) :
    ∃ l r : ℝ, A≤l ∧ l<r ∧ r≤B ∧ s=Ioo l r := by
  have lo : BddBelow s := ⟨A,fun _ h => (bound h).1⟩
  have hi : BddAbove s := ⟨B,fun _ h => (bound h).2⟩
  have eq : s=Ioo (sInf s) (sSup s) := by
    ext x; constructor
    · intro hx
      obtain ⟨a,b,⟨ax,xb⟩,incl⟩ := mem_nhds_iff_exists_Ioo_subset.mp (op.mem_nhds hx)
      obtain ⟨u,au,ux⟩ := exists_between ax
      obtain ⟨v,xv,vb⟩ := exists_between xb
      exact ⟨(csInf_le lo (incl ⟨au,ux.trans xb⟩)).trans_lt ux,
        xv.trans_le (le_csSup hi (incl ⟨ax.trans xv,vb⟩))⟩
    · intro hx
      obtain ⟨u,hu,ux⟩ := exists_lt_of_csInf_lt ne hx.1
      obtain ⟨v,hv,xv⟩ := exists_lt_of_lt_csSup ne hx.2
      exact between u hu v hv ⟨ux.le,xv.le⟩
  refine ⟨_,_,le_csInf ne (fun _ h => (bound h).1),?_,csSup_le ne (fun _ h => (bound h).2),eq⟩
  exact nonempty_Ioo.mp (eq ▸ ne)

private def stretch (a b : ℝ) (h : a<b) : Ioo a b ≃ₜ ℝ := by
  let e : Ioo a b ≃ₜ Ioo (-1:ℝ) 1 :=
    { toFun := fun x => ⟨(2*x.val-a-b)/(b-a), by
        constructor
        · apply (lt_div_iff₀ (sub_pos.mpr h)).2; linarith [x.property.1]
        · apply (div_lt_iff₀ (sub_pos.mpr h)).2; linarith [x.property.2]⟩
      invFun := fun y => ⟨(a+b+(b-a)*y.val)/2, by
        have lo := mul_lt_mul_of_pos_left y.property.1 (sub_pos.mpr h)
        have hi := mul_lt_mul_of_pos_left y.property.2 (sub_pos.mpr h)
        constructor <;> linarith⟩
      left_inv := fun x => by apply Subtype.ext; dsimp; field_simp; ring
      right_inv := fun y => by apply Subtype.ext; dsimp; field_simp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.trans (orderIsoIooNegOneOne ℝ).toHomeomorph.symm

private theorem primitive_shape (w : ℝ → ℝ) (hc : Continuous w) (hn : ∀ t, 0≤w t)
    {A B l r : ℝ} (hl : A≤l) (hr : r≤B) (lr : l<r) (pos : ∀ t, 0<w t ↔ t∈Ioo l r) :
    let f (x : ℝ) := ∫ t in A..x, w t
    f l=0 ∧ f r=f B ∧ StrictMonoOn f (Icc l r) ∧
    ∀ x∈Icc A B, (0<f x ∧ f x<f B) ↔ x∈Ioo l r := by
  let f (x : ℝ) := ∫ t in A..x, w t
  have add (u v : ℝ) : f u + (∫ t in u..v, w t)=f v :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)
  have mono : Monotone f := by
    intro u v h; linarith [add u v,intervalIntegral.integral_nonneg (μ := volume) h (fun t _ => hn t)]
  have vanish (u v : ℝ) (le : u≤v) (outside : ∀ t∈Ioo u v, t∉Ioo l r) : (∫ t in u..v, w t)=0 := by
    have zz : EqOn w 0 (Ioo u v) := fun t ht => le_antisymm (not_lt.mp ((pos t).not.mpr (outside t ht))) (hn t)
    rw [intervalIntegral.integral_congr_Ioo_of_le le zz]
    simp
  have fl : f l=0 := vanish _ _ hl (fun _ h k => (h.2.trans k.1).false)
  have fr : f r=f B := by
    have z := vanish r B hr (fun _ h k => (h.1.trans k.2).false)
    linarith [add r B]
  have inc : StrictMonoOn f (Icc l r) := by
    intro u hu v hv uv
    have positive := intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable u v)
      (fun t ht => (pos t).2 ⟨hu.1.trans_lt ht.1,ht.2.trans_le hv.2⟩) uv
    linarith [add u v]
  refine ⟨fl,fr,inc,fun x _ => ?_⟩
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨lt_of_not_ge (fun xle => by linarith [mono xle]),
      lt_of_not_ge (fun lex => by linarith [mono lex])⟩
  · intro hx
    have hx' : x∈Icc l r := ⟨hx.1.le,hx.2.le⟩
    constructor
    · simpa only [fl] using inc (left_mem_Icc.mpr lr.le) hx' hx.1
    · exact (inc hx' (right_mem_Icc.mpr lr.le) hx.2).trans_eq fr

/-- Horizontal mass coordinates straighten each nonempty open interval section.
They are continuous even when the ends of the sections jump at polygonal corners. -/
theorem disk (U : Set Plane) (op : IsOpen U) (ne : U.Nonempty) (pc : IsPreconnected U)
    (bounded : Bornology.IsBounded U)
    (rows : ∀ y u v, (u,y)∈U → (v,y)∈U → ∀ x∈Icc u v, (x,y)∈U) : Nonempty (U ≃ₜ Plane) := by
  obtain ⟨M,posM,normM⟩ := bounded.exists_pos_norm_le
  let box := Icc (-M,-M) (M,M)
  have inBox {p} (hp : p∈U) : p∈box := by
    have h := normM p hp
    change max |p.1| |p.2| ≤ M at h
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    exact ⟨⟨(abs_le.mp h₁).1,(abs_le.mp h₂).1⟩,⟨(abs_le.mp h₁).2,(abs_le.mp h₂).2⟩⟩
  have outside : Uᶜ.Nonempty := ⟨(M+1,0),fun h => by have b := (inBox h).2.1; dsimp at b; linarith⟩
  let Y := Prod.snd '' U
  have projI := interval (isOpenMap_snd _ op) (ne.image Prod.snd)
    (A := -M) (B := M) (fun y ⟨p,h,eq⟩ => eq ▸ ⟨(inBox h).1.2,(inBox h).2.2⟩)
    (fun _ h _ k => (pc.image _ continuous_snd.continuousOn).Icc_subset h k)
  obtain ⟨bottom,top,_,bt,_,extent⟩ := projI
  let w (y t : ℝ) := infDist (t,y) Uᶜ
  have cw (y : ℝ) : Continuous (w y) := (continuous_infDist_pt _).comp (continuous_id.prodMk continuous_const)
  have positive (y t : ℝ) : 0<w y t ↔ (t,y)∈U := by
    simpa only [Set.notMem_compl_iff] using ((op.isClosed_compl).notMem_iff_infDist_pos outside (x := (t,y))).symm
  let F (p : Plane) := ∫ t in (-M)..p.1, w p.2 t
  have cF : Continuous F := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : Plane => w p.2) ((continuous_infDist_pt _).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) continuous_fst
  let total (y : ℝ) := F (M,y)
  have cT : Continuous total := cF.comp (continuous_const.prodMk continuous_id)
  have shape (y : ℝ) (hy : y∈Y) :
      ∃ l r : ℝ, -M≤l ∧ l<r ∧ r≤M ∧
        F (l,y)=0 ∧ F (r,y)=total y ∧ StrictMonoOn (fun t => F (t,y)) (Icc l r) ∧
        (∀ t∈Icc (-M) M, (0<F (t,y) ∧ F (t,y)<total y) ↔ (t,y)∈U) ∧
        (∀ t, (t,y)∈U ↔ t∈Ioo l r) := by
    obtain ⟨⟨i,j⟩,h,rfl⟩ := hy
    let s : Set ℝ := {t | (t,j)∈U}
    obtain ⟨l,r,hl,lr,hr,hs⟩ := interval (s:=s) (op.preimage (continuous_id.prodMk continuous_const)) ⟨i,h⟩
      (fun t ht => ⟨(inBox ht).1.1,(inBox ht).2.1⟩) (fun u hu v hv => rows j u v hu hv)
    have atRow (t : ℝ) : (t,j)∈U ↔ t∈Ioo l r := Set.ext_iff.mp hs t
    obtain ⟨fl,fr,inc,inside⟩ := primitive_shape (w j) (cw j) (fun _ => infDist_nonneg) hl hr lr
      (fun t => (positive j t).trans (atRow t))
    exact ⟨l,r,hl,lr,hr,fl,fr,inc,fun t ht => (inside t ht).trans (atRow t).symm,atRow⟩
  have tpos (y : ℝ) (hy : y∈Y) : 0<total y := by
    obtain ⟨l,r,_,lr,_,fl,fr,inc,_⟩ := shape y hy
    simpa only [← fr,← fl] using inc (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
  let W : Set Plane := {p | p.2∈Y ∧ 0<p.1 ∧ p.1<total p.2}
  let f (p : box) : Plane := (F p.val,p.val.2)
  have cont : Continuous f := (cF.prodMk continuous_snd).comp continuous_subtype_val
  let : CompactSpace box := isCompact_iff_compactSpace.mp isCompact_Icc
  have inside (p : box) : f p∈W ↔ p.val∈U := by
    constructor
    · rintro ⟨hy,h₁,h₂⟩
      obtain ⟨_,_,_,_,_,_,_,_,hit,_⟩ := shape _ hy
      exact (hit p.val.1 ⟨p.property.1.1,p.property.2.1⟩).mp ⟨h₁,h₂⟩
    · intro hp
      have hy : p.val.2∈Y := ⟨p.val,hp,rfl⟩
      obtain ⟨_,_,_,_,_,_,_,_,hit,_⟩ := shape _ hy
      exact ⟨hy,(hit p.val.1 ⟨p.property.1.1,p.property.2.1⟩).mpr hp⟩
  let g := W.restrictPreimage f
  have bij : Function.Bijective g := by
    constructor
    · intro p q eq
      have ex := congrArg (fun x : W => x.val.1) eq
      have ey := congrArg (fun x : W => x.val.2) eq
      change p.val.val.2=q.val.val.2 at ey
      obtain ⟨l,r,_,_,_,_,_,inc,_,members⟩ := shape _ q.property.1
      have hp := (inside p.val).1 p.property
      have hq := (inside q.val).1 q.property
      change (p.val.val.1,p.val.val.2)∈U at hp
      rw [ey] at hp
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext _ ey
      apply inc.injOn (Ioo_subset_Icc_self ((members _).1 hp)) (Ioo_subset_Icc_self ((members _).1 hq))
      change F (p.val.val.1,p.val.val.2)=F (q.val.val.1,q.val.val.2) at ex
      rwa [ey] at ex
    · rintro ⟨⟨u,y⟩,hy,hu,ht⟩
      obtain ⟨l,r,hl,lr,hr,fl,fr,_,_,_⟩ := shape y hy
      obtain ⟨x,hx,eq⟩ := intermediate_value_Icc lr.le
        ((cF.comp (show Continuous (fun t : ℝ => (t,y)) from continuous_id.prodMk continuous_const)).continuousOn)
        (show u∈Icc (F (l,y)) (F (r,y)) by rw [fl,fr]; exact ⟨hu.le,ht.le⟩)
      obtain ⟨p,hp,ey⟩ := hy
      change p.2=y at ey
      have iy : -M≤y ∧ y≤M := by rw [← ey]; exact ⟨(inBox hp).1.2,(inBox hp).2.2⟩
      let b : box := ⟨(x,y),⟨⟨hl.trans hx.1,iy.1⟩,⟨hx.2.trans hr,iy.2⟩⟩⟩
      have fb : f b = (u,y) := Prod.ext eq rfl
      exact ⟨⟨b,show f b∈W by rw [fb]; exact ⟨⟨p,hp,ey⟩,hu,ht⟩⟩,Subtype.ext fb⟩
  let h := (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨cont.restrictPreimage,cont.isClosedMap.restrictPreimage _,bij⟩).homeomorph g
  let orig : U ≃ₜ ↥(f ⁻¹' W) :=
    { toFun := fun p => ⟨⟨p.val,inBox p.property⟩,(inside _).2 p.property⟩
      invFun := fun p => ⟨p.val.val,(inside _).1 p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let normalize : W ≃ₜ Ioo (0:ℝ) 1 × ↥Y :=
    { toFun := fun p => (⟨p.val.1/total p.val.2,div_pos p.property.2.1 (tpos _ p.property.1),
        (div_lt_one (tpos _ p.property.1)).2 p.property.2.2⟩,⟨p.val.2,p.property.1⟩)
      invFun := fun ⟨u,y⟩ => ⟨(u.val*total y.val,y.val),y.property,mul_pos u.property.1 (tpos _ y.property),
        by simpa using mul_lt_mul_of_pos_right u.property.2 (tpos _ y.property)⟩
      left_inv := fun p => by ext <;> dsimp <;> field_simp [(tpos _ p.property.1).ne']
      right_inv := fun ⟨u,y⟩ => by ext <;> dsimp <;> field_simp [(tpos _ y.property).ne']
      continuous_toFun := by
        apply Continuous.prodMk
        · exact Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).div
            (cT.comp (continuous_snd.comp continuous_subtype_val)) (fun p => (tpos _ p.property.1).ne')) _
        · fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨orig.trans (h.trans (normalize.trans ((stretch 0 1 (by norm_num)).prodCongr
    ((Homeomorph.setCongr extent).trans (stretch bottom top bt)))))⟩

end
end Toroidal.StripDisk
