import Toroidal.DevelopedBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! An embedded polygonal circle in the boundary of a closed square covers
its entire boundary. This proof uses the intermediate value theorem. -/
namespace Toroidal.SquareBoundary
open PortalSquare DevelopedBoundary FlatHexagons TopologicalGraph Set Topology
noncomputable section
abbrev Wall := {p : Square // ¬Inside p}
def center (p : Square) : Plane := (2*p.1.val-1,2*p.2.val-1)

theorem unit (p : Wall) : ‖center p.val‖=1 := by
  obtain ⟨⟨x,y⟩,wall⟩ := p
  change max |2*x.val-1| |2*y.val-1|=1
  have bound (z : I) : |2*z.val-1|≤1 := abs_le.mpr ⟨by linarith [z.property.1],by linarith [z.property.2]⟩
  refine le_antisymm (max_le (bound _) (bound _)) ?_
  by_contra! low
  obtain ⟨l,r⟩ := max_lt_iff.mp low
  obtain ⟨xl,xr⟩ := abs_lt.mp l; obtain ⟨yl,yr⟩ := abs_lt.mp r
  exact wall ⟨by linarith,by linarith,by linarith,by linarith⟩

private def z (p : Wall) := Complex.equivRealProdCLM.symm (center p.val)
private theorem nonzero (p : Wall) : z p≠0 := by
  intro zero
  have eq : center p.val=0 := Complex.equivRealProdCLM.symm.injective (zero.trans (map_zero _).symm)
  simpa [eq] using unit p
private def phase (p : Wall) : Circle :=
  ⟨‖z p‖⁻¹ • z p,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nonzero p))])⟩
private theorem continuous_phase : Continuous phase := by
  have cz : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp (by unfold center; fun_prop)
  exact Continuous.subtype_mk ((cz.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (nonzero p))).smul cz) _
private theorem phase_injective : Function.Injective phase := by
  intro p q eq
  have times := congrArg (fun x : Circle => Complex.equivRealProdCLM x.val) eq
  change Complex.equivRealProdCLM (‖z p‖⁻¹ • z p)=Complex.equivRealProdCLM (‖z q‖⁻¹ • z q) at times
  simp only [map_smul,z,ContinuousLinearEquiv.apply_symm_apply] at times
  have scalar := congrArg norm times
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),unit,mul_one] at scalar
  rw [scalar] at times
  have coords := (smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.mpr (nonzero q)))) times
  apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
  · have a := congrArg Prod.fst coords; change 2*p.val.1.val-1=2*q.val.1.val-1 at a; linarith
  · have b := congrArg Prod.snd coords; change 2*p.val.2.val-1=2*q.val.2.val-1 at b; linarith

private theorem puncture (q : Wall) :
    ∃ f : C(({q}ᶜ : Set Wall),ℝ), Function.Injective f := by
  let H : Circle ≃ₜ AddCircle (1:ℝ) := (AddCircle.homeomorphCircle (by norm_num : (1:ℝ)≠0)).symm
  let angle (p : ({q}ᶜ : Set Wall)) := H (phase p.val)-H (phase q)
  have cont : Continuous angle := (H.continuous.comp (continuous_phase.comp continuous_subtype_val)).sub continuous_const
  have ne (p : ({q}ᶜ : Set Wall)) : angle p≠(0:ℝ) := by
    change H (phase p.val)-H (phase q)≠(↑(0:ℝ) : AddCircle (1:ℝ))
    rw [AddCircle.coe_zero,sub_ne_zero]; exact fun eq => p.property (phase_injective (H.injective eq))
  let param := AddCircle.equivIco (1:ℝ) (0:ℝ)
  have coord : Continuous (param ∘ angle) := continuous_iff_continuousAt.mpr
    (fun p => (AddCircle.continuousAt_equivIco 1 0 (ne p)).comp cont.continuousAt)
  refine ⟨⟨fun p => (param (angle p)).val,continuous_subtype_val.comp coord⟩,?_⟩
  intro p w eq
  have s : angle p=angle w := param.injective (Subtype.ext eq)
  exact Subtype.ext (phase_injective (H.injective (sub_left_inj.mp s)))

private theorem cannot_order (g : C(Space cycleEnds,ℝ)) (inj : Function.Injective g) : False := by
  let v (i : Fin 6) := g (vertex cycleEnds i)
  have vi : Function.Injective v := inj.comp (vertex_injective cycleEnds)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  let j := i-1
  let k := i+1
  have different : ∀ a : Fin 6, a-1≠a ∧ a+1≠a := by decide
  have ji : j≠i := (different i).1
  have ki : k≠i := (different i).2
  have js : j+1=i := sub_add_cancel i 1
  have l := lt_of_le_of_ne (hi j (Finset.mem_univ _)) (fun eq => ji (vi eq))
  have r := lt_of_le_of_ne (hi k (Finset.mem_univ _)) (fun eq => ki (vi eq))
  obtain ⟨m,bottom,top⟩ := exists_between (max_lt l r)
  have lj := (le_max_left _ _).trans_lt bottom
  have rk := (le_max_right _ _).trans_lt bottom
  let side (a : Fin 6) := g.comp (arc cycleEnds a).toContinuousMap
  have begin_ (a) : side a 0=v a := congrArg g (start cycleEnds a)
  have end_ (a) : side a 1=v (a+1) := congrArg g (finish cycleEnds a)
  obtain ⟨x,hx⟩ := intermediate_value_univ 0 1 (side j).continuous
    (show m∈Icc (side j 0) (side j 1) by rw [begin_,end_,js]; exact ⟨lj.le,top.le⟩)
  obtain ⟨y,hy⟩ := intermediate_value_univ 1 0 (side i).continuous
    (show m∈Icc (side i 1) (side i 0) by rw [begin_,end_]; exact ⟨rk.le,top.le⟩)
  have xz : x≠0 := by rintro rfl; rw [begin_] at hx; exact lj.ne hx
  have xo : x≠1 := by rintro rfl; rw [end_,js] at hx; exact top.ne' hx
  have yz : y≠0 := by rintro rfl; rw [begin_] at hy; exact top.ne' hy
  have yo : y≠1 := by rintro rfl; rw [end_] at hy; exact rk.ne hy
  exact ji (interior_edge_eq cycleEnds xz xo yz yo (inj (hx.trans hy.symm))).1

/-- A simple six-cycle on the square wall parametrizes the whole wall. -/
theorem onto (f : C(Space cycleEnds,Wall)) (inj : Function.Injective f) : Function.Surjective f := by
  intro q
  by_contra missing
  let g : C(Space cycleEnds,({q}ᶜ : Set Wall)) :=
    ⟨fun x => ⟨f x,fun eq => missing ⟨x,eq⟩⟩,f.continuous.subtype_mk _⟩
  obtain ⟨t,it⟩ := puncture q
  exact cannot_order (t.comp g) (it.comp (fun _ _ eq => inj (congrArg Subtype.val eq)))

/-- A developed square whose interior maps into the interior of its image
has the prescribed embedded circuit as its entire boundary. -/
theorem parameterize (F : C(Square,Plane)) (emb : IsEmbedding F)
    (inside : ∀ p, Inside p → F p∈interior (range F))
    (d : C(Space cycleEnds,Plane)) (simple : IsEmbedding d) (onWall : ∀ x, d x∈frontier (range F)) :
    ∃ h : Space cycleEnds ≃ₜ Wall, (∀ x, F (h x).val=d x) ∧ range d=frontier (range F) := by
  let H := emb.toHomeomorph
  have closed := (isCompact_range F.continuous).isClosed
  have contained (x) : d x∈range F := closed.closure_eq ▸ frontier_subset_closure (onWall x)
  let p (x) := H.symm ⟨d x,contained x⟩
  have val (x) : F (p x)=d x := congrArg Subtype.val (H.apply_symm_apply ⟨d x,contained x⟩)
  have side (x) : ¬ Inside (p x) := fun hp => (onWall x).2 (val x ▸ inside _ hp)
  let g : C(Space cycleEnds,Wall) := ⟨fun x => ⟨p x,side x⟩,
    (H.symm.continuous.comp (d.continuous.subtype_mk _)).subtype_mk _⟩
  have one : Function.Injective g := fun x y eq =>
    simple.injective ((val x).symm.trans ((congrArg (fun z : Wall => F z.val) eq).trans (val y)))
  let := compact_space cycleEnds
  let h := (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨g.continuous,g.continuous.isClosedMap,one,onto g one⟩).homeomorph
  refine ⟨h,val,Subset.antisymm (range_subset_iff.mpr onWall) ?_⟩
  intro y hy
  obtain ⟨t,ht⟩ := (show y∈range F from closed.closure_eq ▸ frontier_subset_closure hy)
  have tw : ¬Inside t := fun hp => hy.2 (ht ▸ inside _ hp)
  obtain ⟨q,hq⟩ := h.surjective ⟨t,tw⟩
  exact ⟨q,(val q).symm.trans ((congrArg (fun z : Wall => F z.val) hq).trans ht)⟩

open HoneycombEuler EmbeddedHoneycomb RegionRows PlanarComplement FaceOccurrences FaceCorners Rays
/-- The physical face disks can all be parametrized on their entire boundary
using exactly the paths chosen by the marked graph cover, with a distinct
parameter occurrence at each corner of the hexagon. -/
theorem marked_face_boundaries {a b : ℤ} [Fintype (X a b)] (c : Labels a b) (hc : Proper c)
    (cop : IsCoprime a b) (pos : 0<nBranch c) :
    ∃ P : X a b → Grid, (∀ x, project a b (P x)=x) ∧
      (∀ r : Region c, (∃ H : ↥(interior (domain c P r)) ≃ₜ ↥(FaceClosures.regionOpen c r), ∀ x, (H x).val=Q a b x.val) ∧
        frontier (domain c P r)=domain c P r ∩ (Q a b) ⁻¹' support c) ∧
      ∀ dart : End c × Dir,
      let w (i : Fin 6) := (face c hc)^[i.val] dart
      ∃ (F : C(Square,Plane)) (h : Space cycleEnds ≃ₜ Wall), IsEmbedding F ∧
        range F=domain c P (mark c hc dart) ∧
        F '' (Subtype.val '' (univ : Set Wall))=frontier (range F) ∧
        ∀ i t, Q a b (F (h (edge cycleEnds i t)).val)=
          CompressedGraph.arc c hc (namedEdge c hc (w i).1 (w i).2) (sideTime c (w i).1 t) := by
  obtain ⟨P,lifted,strata,charts,curves⟩ := embedded_boundary c hc cop pos
  refine ⟨P,lifted,strata,fun dart => ?_⟩
  obtain ⟨F,emb,rng,inner⟩ := charts (mark c hc dart)
  obtain ⟨u,p,simple,sides⟩ := curves dart
  let d := realize cycleEnds u p
  have bound (x) : d x∈frontier (range F) := by
    rw [rng]
    have full : d x∈range u ∪ ⋃ i, range (p i) := realize_range cycleEnds u p ▸ mem_range_self x
    rcases full with ⟨i,hi⟩|side
    · exact hi ▸ (sides i).1 (p i).source_mem_range
    · obtain ⟨i,hit⟩ := mem_iUnion.mp side; exact (sides i).1 hit
  obtain ⟨h,exactly,bdy⟩ := parameterize F emb (fun x hx => rng.symm ▸ inner x hx) d simple bound
  refine ⟨F,h,emb,rng,?_,fun i t => (congrArg (Q a b) (exactly (edge cycleEnds i t))).trans ((sides i).2 t)⟩
  rw [←bdy]
  ext q; constructor
  · rintro ⟨_,⟨b,_,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := h.surjective b
    exact ⟨x,(exactly x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨h x,mem_univ _,rfl⟩,exactly x⟩

end
end Toroidal.SquareBoundary
