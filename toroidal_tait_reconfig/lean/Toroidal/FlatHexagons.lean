import Toroidal.TorusCover
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

namespace Toroidal.FlatHexagons
open Topology TorusCover Set
abbrev Plane := ℝ × ℝ
abbrev Grid := ℤ × ℤ

/-- The three pairs of opposite sides of one face in triangular lattice coordinates. -/
def gauge (p : Plane) : ℝ := max |2*p.1+p.2| (max |p.1+2*p.2| |p.1-p.2|)
def tile : Set Plane := {p | gauge p<1}
private theorem nonneg (p : Plane) : 0≤gauge p := (abs_nonneg _).trans (le_max_left _ _)
private theorem cont : Continuous gauge := by unfold gauge; fun_prop
theorem open_tile : IsOpen tile := isOpen_lt cont continuous_const

private theorem scale (t : ℝ) (ht : 0≤t) (p : Plane) : gauge (t • p)=t*gauge p := by
  change max |2*(t*p.1)+t*p.2| (max |t*p.1+2*(t*p.2)| |t*p.1-t*p.2|)=_
  rw [show 2*(t*p.1)+t*p.2=t*(2*p.1+p.2) by ring,
    show t*p.1+2*(t*p.2)=t*(p.1+2*p.2) by ring,←mul_sub]
  simp [gauge,abs_mul,abs_of_nonneg ht,mul_max_of_nonneg _ _ ht]

/-- An explicit radial chart exhibits the open hexagon as an open two-disk. -/
noncomputable def radial : Plane ≃ₜ tile where
  toFun p := ⟨(1+gauge p)⁻¹ • p,by
    change gauge ((1+gauge p)⁻¹ • p)<1
    have h : 0<1+gauge p := by linarith [nonneg p]
    rw [scale _ (inv_nonneg.mpr h.le),inv_mul_eq_div]
    exact (div_lt_one h).2 (by linarith)⟩
  invFun p := (1-gauge p.val)⁻¹ • p.val
  left_inv p := by
    have h : 0<1+gauge p := by linarith [nonneg p]
    change (1-gauge ((1+gauge p)⁻¹ • p))⁻¹ • ((1+gauge p)⁻¹ • p)=p
    rw [scale _ (inv_nonneg.mpr h.le),smul_smul]
    have h' : 1-(1+gauge p)⁻¹*gauge p=(1+gauge p)⁻¹ := by field_simp; ring
    rw [h',inv_inv,mul_inv_cancel₀ h.ne',one_smul]
  right_inv p := by
    apply Subtype.ext
    have h : 0<1-gauge p.val := sub_pos.mpr p.property
    change (1+gauge ((1-gauge p.val)⁻¹ • p.val))⁻¹ • ((1-gauge p.val)⁻¹ • p.val)=p.val
    rw [scale _ (inv_nonneg.mpr h.le),smul_smul]
    have h' : 1+(1-gauge p.val)⁻¹*gauge p.val=(1-gauge p.val)⁻¹ := by field_simp; ring
    rw [h',inv_inv,mul_inv_cancel₀ h.ne',one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.add cont).inv₀ (fun x => by change 1+gauge x≠0; linarith [nonneg x])).smul continuous_id
  continuous_invFun := ((continuous_const.sub (cont.comp continuous_subtype_val)).inv₀
    (fun x : tile => (sub_pos.mpr (show gauge x.val<1 from x.property)).ne')).smul continuous_subtype_val

private theorem inside (p : tile) :
    |2*p.val.1+p.val.2|<1 ∧ |p.val.1+2*p.val.2|<1 ∧ |p.val.1-p.val.2|<1 := by
  simpa [tile,gauge,max_lt_iff] using p.property

/-- Two interior points of the hexagon differing by an integer vector coincide. -/
theorem separated (u : tile) (v : Plane) (hv : gauge v≤1) (z : Grid) (eq : u.val-v=integerGrid z) : z=0 := by
  obtain ⟨i,j⟩ := z
  have fst : u.val.1-v.1=(i:ℝ) := congrArg Prod.fst eq
  have snd : u.val.2-v.2=(j:ℝ) := congrArg Prod.snd eq
  obtain ⟨a,b,c⟩ := inside u
  simp only [gauge,max_le_iff,abs_le] at hv
  simp only [abs_lt] at a b c
  have bounds : (-2 < 2*i+j ∧ 2*i+j < 2) ∧ (-2 < i+2*j ∧ i+2*j < 2) ∧ (-2 < i-j ∧ i-j<2) := by
    have re : (-2 < 2*(i:ℝ)+j ∧ 2*(i:ℝ)+j<2) ∧ (-2 < (i:ℝ)+2*j ∧ (i:ℝ)+2*j<2) ∧
        (-2 < (i:ℝ)-j ∧ (i:ℝ)-j<2) := by refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    exact_mod_cast re
  exact Prod.ext (by change i=0; omega) (by change j=0; omega)

theorem unique_lift (u v : tile) (z : Grid) (eq : u.val-v.val=integerGrid z) : z=0 :=
  separated u v.val v.property.le z eq

def place (L : AddSubgroup Plane) (z : Grid) (u : tile) : Plane ⧸ L :=
  QuotientAddGroup.mk' L (integerGrid z+u.val)

theorem open_embedding (L : AddSubgroup Plane) (sub : L ≤ integerGrid.range) (z : Grid) :
    IsOpenEmbedding (place L z) := by
  have op : IsOpenMap (place L z) :=
    (QuotientAddGroup.isOpenMap_coe (N := L)).comp ((Homeomorph.addLeft (integerGrid z)).isOpenMap.comp open_tile.isOpenEmbedding_subtypeVal.isOpenMap)
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨QuotientAddGroup.continuous_mk.comp
    (continuous_const.add continuous_subtype_val),?_,op⟩
  intro u v eq
  change (QuotientAddGroup.mk' L) (_+u.val)=(QuotientAddGroup.mk' L) (_+v.val) at eq
  simp only [map_add,add_right_inj] at eq
  have diff : (QuotientAddGroup.mk' L) (u.val-v.val)=0 := by rw [map_sub,eq,sub_self]
  obtain ⟨t,ht⟩ := sub ((QuotientAddGroup.eq_zero_iff _).1 diff)
  have eq0 := unique_lift u v t ht.symm
  have zero : u.val-v.val=0 := by rw [←ht,eq0,map_zero]
  exact Subtype.ext (sub_eq_zero.mp zero)

abbrev source (K : AddSubgroup Grid) (z : Grid) := place (K.map integerGrid) z
abbrev base := place integerGrid.range 0

private theorem included (K : AddSubgroup Grid) : K.map integerGrid ≤ integerGrid.range :=
  fun _ ⟨t,_,e⟩ => ⟨t,e⟩

theorem projects (K : AddSubgroup Grid) (z : Grid) (u : tile) :
    projection integerGrid K (source K z u)=base u := by
  change (QuotientAddGroup.mk' integerGrid.range) (integerGrid z+u.val)=
    (QuotientAddGroup.mk' integerGrid.range) (integerGrid 0+u.val)
  rw [map_add,show QuotientAddGroup.mk' integerGrid.range (integerGrid z)=0 from
    (QuotientAddGroup.eq_zero_iff _).2 ⟨z,rfl⟩,map_zero,zero_add,zero_add]

/-- On each open source hexagon the *restriction of the covering projection*
is a homeomorphism onto the single open base hexagon. -/
noncomputable def faceMap (K : AddSubgroup Grid) (z : Grid) :
    Set.range (source K z) ≃ₜ Set.range base :=
  (open_embedding _ (included K) z).isEmbedding.toHomeomorph.symm.trans
    (open_embedding _ le_rfl 0).isEmbedding.toHomeomorph

theorem faceMap_projects (K : AddSubgroup Grid) (z : Grid) (u : Set.range (source K z)) :
    (faceMap K z u).val=projection integerGrid K u.val := by
  obtain ⟨_,w,rfl⟩ := u
  simpa [faceMap,IsEmbedding.toHomeomorph_symm_apply] using (projects K z w).symm

theorem disk (K : AddSubgroup Grid) (z : Grid) : Nonempty (Plane ≃ₜ Set.range (source K z)) :=
  ⟨radial.trans (open_embedding _ (included K) z).isEmbedding.toHomeomorph⟩

/-- The entire preimage of the base open hexagon consists of the integer
translates of the source patch. -/
theorem preimage_face (K : AddSubgroup Grid) :
    (projection integerGrid K) ⁻¹' Set.range base=⋃ z, Set.range (source K z) := by
  ext x; constructor
  · rintro ⟨u,hu⟩
    obtain ⟨p,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    have h : (QuotientAddGroup.mk' integerGrid.range) u.val=(QuotientAddGroup.mk' integerGrid.range) p := by
      change (QuotientAddGroup.mk' integerGrid.range) (integerGrid 0+u.val)=(QuotientAddGroup.mk' integerGrid.range) p at hu
      simpa only [map_zero,zero_add] using hu
    have zero : (QuotientAddGroup.mk' integerGrid.range) (p-u.val)=0 := by rw [map_sub,h,sub_self]
    obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff (p-u.val)).1 zero
    exact Set.mem_iUnion.mpr ⟨z,u,by change (QuotientAddGroup.mk' _) (_+_)=_; rw [hz,sub_add_cancel]⟩
  · intro h
    obtain ⟨z,u,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨u,(projects K z u).symm⟩

end Toroidal.FlatHexagons
