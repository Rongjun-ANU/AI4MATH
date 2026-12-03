import Toroidal.PhysicalTiles
import Mathlib.Topology.LocalAtTarget

namespace Toroidal.PlanarComplement
open Dir TorusCover FlatHexagons EmbeddedHoneycomb HoneycombEuler PhysicalTiles Topology
noncomputable section
variable {a b : ℤ}
abbrev Q (a b : ℤ) := QuotientAddGroup.mk' ((lattice a b).map integerGrid)

/-- Two points have the same image exactly when their difference is an original period. -/
theorem fiber {p q : Plane} (eq : Q a b p = Q a b q) :
    ∃ k ∈ lattice a b, p = q + integerGrid k := by
  have hk : (p-q) ∈ (lattice a b).map integerGrid := (QuotientAddGroup.eq_zero_iff _).1
    (show Q a b (p-q)=0 by rw [map_sub,eq,sub_self])
  obtain ⟨k,h,rfl'⟩ := hk
  exact ⟨k,h,by rw [rfl']; abel⟩

theorem local_projection (a b : ℤ) : IsLocalHomeomorph (Q a b) := by
  have disc : IsDiscrete ((lattice a b).map integerGrid : Set Plane) :=
    (show IsDiscrete (lattice a b : Set Grid) from isDiscrete_iff_discreteTopology.mpr inferInstance).image grid_embedding.isEmbedding.isInducing
  exact (((lattice a b).map integerGrid).isAddQuotientCoveringMap_of_comm disc).isLocalHomeomorph

theorem avoided {c : Labels a b} {x : Grid} {d : Dir} {t : Time}
    (h : Q a b (line x d t) ∉ support c) : keep c (project a b x,d) = false := by
  by_contra h'
  have ne : c (project a b x) d ≠ d := by
    intro eq
    exact h' (decide_eq_false (not_not.mpr eq))
  apply h; rw [line_projects]
  apply Set.mem_iUnion.mpr
  refine ⟨Rays.other d (c (project a b x) d),Set.mem_iUnion.mpr ?_⟩
  exact ⟨⟨(project a b x,d),ne,rfl⟩,t,rfl⟩

variable (c : Labels a b) (P : X a b → Cell)
variable (lifted : ∀ x, project a b (P x)=x)
variable (across : ∀ e : RegionEuler.Mesh.Omitted (keep c),
  P ((mesh a b).left e)-P ((mesh a b).right e)=RegionDevelopment.delta e.val.2)

include across in
theorem overlap {z w : Grid} {p : Plane} (hz : p ∈ hex z) (hw : p ∈ hex w)
    (safe : Q a b p ∉ support c) : P (project a b z)-P (project a b w)=z-w := by
  have forward (z : Grid) (d : Dir) (h₁ : p ∈ hex z) (h₂ : p ∈ hex (neighborCenter z d)) :
      P (project a b z)-P (project a b (neighborCenter z d))=z-neighborCenter z d := by
    obtain ⟨t,ht⟩ := common_side z d h₁ h₂
    have om := avoided (ht ▸ safe)
    have eq := across ⟨(project a b (anchor z d),d),om⟩
    rcases incidence (a:=a) (b:=b) z d with ⟨hl,hr,hd⟩|⟨hr,hl,hd⟩
    · rwa [hl,hr,hd] at eq
    · rw [hl,hr,hd] at eq
      simpa using congrArg Neg.neg eq
  rcases neighbors hz hw with rfl|⟨d,rfl⟩|⟨d,rfl⟩
  · simp
  · exact forward _ d hz hw
  · simpa using congrArg Neg.neg (forward _ d hw hz)

def patch (P : X a b → Cell) : Set Plane := ⋃ x, hex (P x)
def imagePatch (P : X a b → Cell) (p : patch P) : Realization (lattice a b) := Q a b p.val

theorem compact_patch [Finite (X a b)] : IsCompact (patch P) :=
  isCompact_iUnion (fun x => compact_hex (P x))

include lifted in
theorem onto_patch : Function.Surjective (imagePatch P) := by
  intro y
  obtain ⟨p,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨z,hz⟩ := covers p
  let k := P (project a b z)-z
  have kp : k ∈ lattice a b := (QuotientAddGroup.eq_zero_iff _).1
    (show project a b k=0 by dsimp only [k]; rw [map_sub,lifted,sub_self])
  have shifted := (translated z k p).2 hz
  have eq : z+k=P (project a b z) := by dsimp [k]; abel
  rw [eq] at shifted
  refine ⟨⟨p+integerGrid k,Set.mem_iUnion.mpr ⟨_,shifted⟩⟩,?_⟩
  change Q a b (p+integerGrid k) = Q a b p
  rw [map_add,show Q a b (integerGrid k)=0 from (QuotientAddGroup.eq_zero_iff _).2 ⟨k,kp,rfl⟩,add_zero]

include lifted across in
theorem injective_off_support {p q : patch P} (safe : imagePatch P p ∉ support c)
    (eq : imagePatch P p=imagePatch P q) : p=q := by
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp p.property
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp q.property
  obtain ⟨k,hk,shift⟩ := fiber eq
  have shifted := (translated (P y) k q.val).2 hy
  rw [← shift] at shifted
  have same := overlap c P across hx shifted safe
  have zero : project a b k=0 := (QuotientAddGroup.eq_zero_iff _).2 hk
  rw [lifted,map_add,lifted,zero,add_zero] at same
  have k0 : k=0 := by
    have h := sub_eq_sub_iff_add_eq_add.mp same
    apply add_left_cancel (a := P x + P y)
    simpa [add_assoc,add_comm,add_left_comm] using h.symm
  apply Subtype.ext
  simpa [k0] using shift

include lifted across in
/-- The open complement embeds by a section of the original period projection. -/
theorem section_of_development [Finite (X a b)] :
    ∃ lift : ↥((support c)ᶜ) → Plane, IsOpenEmbedding lift ∧
      Set.range lift ⊆ patch P ∧ (∀ x, Q a b (lift x) = x.val) ∧
      ∀ p ∈ patch P, ∀ hp : Q a b p ∉ support c, lift ⟨Q a b p,hp⟩=p := by
  classical
  let B := patch P
  let U := (support c)ᶜ
  let f := imagePatch P
  have cf : Continuous f := QuotientAddGroup.continuous_mk.comp continuous_subtype_val
  let : CompactSpace B := isCompact_iff_compactSpace.mp (compact_patch P)
  have cl : IsClosed ((lattice a b).map integerGrid : Set Plane) := grid_embedding.isClosedMap _ (isClosed_discrete _)
  let : T1Space (Realization (lattice a b)) := QuotientAddGroup.t1Space_iff.mpr cl
  let g := U.restrictPreimage f
  have bij : Function.Bijective g := by
    constructor
    · intro p q h
      exact Subtype.ext (injective_off_support c P lifted across p.property (congrArg Subtype.val h))
    · intro y
      obtain ⟨p,hp⟩ := onto_patch P lifted y.val
      exact ⟨⟨p,show imagePatch P p ∈ U by rw [hp]; exact y.property⟩,Subtype.ext hp⟩
  have hg : IsHomeomorph g := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨cf.restrictPreimage,cf.isClosedMap.restrictPreimage _,bij⟩
  let inv := (hg.homeomorph g).symm
  let s (y : U) : Plane := (inv y).val.val
  have right (y : U) : Q a b (s y)=y.val := congrArg Subtype.val ((hg.homeomorph g).apply_symm_apply y)
  have cont : Continuous s := continuous_subtype_val.comp (continuous_subtype_val.comp inv.continuous)
  have openU : IsOpen U := (compact_support c).isClosed.isOpen_compl
  have comp : (Q a b) ∘ s = Subtype.val := funext right
  refine ⟨s,(local_projection a b).isOpenEmbedding_of_comp (comp ▸ openU.isOpenEmbedding_subtypeVal) cont,
    ?_,right,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact (inv y).val.property
  · intro p hp safe
    have q : g ⟨⟨p,hp⟩,safe⟩ = ⟨Q a b p,safe⟩ := rfl
    exact congrArg (fun x => x.val.val) ((congrArg inv q).symm.trans ((hg.homeomorph g).symm_apply_apply _))

theorem planar_section [Fintype (X a b)] (hc : Proper c) (cop : IsCoprime a b)
    (pos : 0<nBranch c) :
    ∃ lift : ↥((support c)ᶜ) → Plane, IsOpenEmbedding lift ∧
      Bornology.IsBounded (Set.range lift) ∧ ∀ x, Q a b (lift x)=x.val := by
  classical
  obtain ⟨P,hP,along⟩ := RegionDevelopment.develop c hc cop pos
  obtain ⟨s,op,sub,right,_⟩ := section_of_development c P hP along
  exact ⟨s,op,(compact_patch P).isBounded.subset sub,right⟩

end
end Toroidal.PlanarComplement
