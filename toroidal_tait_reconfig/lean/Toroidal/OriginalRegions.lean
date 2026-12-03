import Toroidal.PhysicalCellPaths

namespace Toroidal.OriginalRegions
open Dir TorusCover HoneycombEuler FlatHexagons EmbeddedHoneycomb PhysicalTiles PhysicalCellPaths PlanarComplement
noncomputable section
variable {a b : ℤ}

private def rep (x : X a b) := (QuotientAddGroup.mk'_surjective (lattice a b) x).choose
private theorem rep_proj (x : X a b) : project a b (rep x)=x :=
  (QuotientAddGroup.mk'_surjective (lattice a b) x).choose_spec

def tileImage (x : X a b) : Set (Realization (lattice a b)) := Q a b '' hex (rep x)

theorem placed (z : Grid) : tileImage (project a b z) = Q a b '' hex z := by
  let i := rep (project a b z)-z
  have pi : project a b i=0 := by dsimp only [i]; rw [map_sub,rep_proj,sub_self]
  have qi : Q a b (integerGrid i)=0 := (QuotientAddGroup.eq_zero_iff _).2
    ⟨i,(QuotientAddGroup.eq_zero_iff _).1 pi,rfl⟩
  have center : rep (project a b z)=z+i := by dsimp only [i]; abel
  unfold tileImage; rw [center]
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨p-integerGrid i,(translated z i _).mp (by simpa using hp),?_⟩
    rw [map_sub,qi,sub_zero]
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p+integerGrid i,(translated z i _).mpr hp,by rw [map_add,qi,add_zero]⟩

private theorem compact_tile (x : X a b) : IsCompact (tileImage x) :=
  (compact_hex _).image QuotientAddGroup.continuous_mk

private theorem cover (y : Realization (lattice a b)) : ∃ x : X a b, y∈tileImage x := by
  obtain ⟨p,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨z,hz⟩ := covers p
  exact ⟨project a b z,placed z ▸ ⟨p,hz,rfl⟩⟩

private theorem plane_overlap (c : Labels a b) {z w : Grid} {p : Plane} (hz : p ∈ hex z)
    (hw : p ∈ hex w) (safe : Q a b p ∉ support c) : region c (project a b z)=region c (project a b w) := by
  have fwd (u : Grid) (d : Dir) (h₁ : p∈hex u) (h₂ : p∈hex (neighborCenter u d)) :
      region c (project a b u)=region c (project a b (neighborCenter u d)) := by
    obtain ⟨t,ht⟩ := common_side u d h₁ h₂
    have om := avoided (ht ▸ safe)
    have he := cross_omitted c (project a b (anchor u d),d) (not_not.mp (decide_eq_false_iff_not.mp om))
    rcases incidence (a:=a) (b:=b) u d with ⟨hl,hr,_⟩|⟨hr,hl,_⟩
    · rwa [hl,hr] at he
    · rw [hl,hr] at he; exact he.symm
  rcases neighbors hz hw with rfl|⟨d,rfl⟩|⟨d,rfl⟩
  · rfl
  · exact fwd _ d hz hw
  · exact (fwd _ d hw hz).symm

theorem overlap_label (c : Labels a b) {p : Realization (lattice a b)} (safe : p ∉ support c)
    {x y : X a b} (hx : p∈tileImage x) (hy : p∈tileImage y) : region c x=region c y := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,eq⟩ := hy
  obtain ⟨i,hi,shift⟩ := fiber eq.symm
  have shifted := (translated (rep y) i v).2 hv
  rw [← shift] at shifted
  have same := plane_overlap c hu shifted safe
  have pi : project a b i=0 := (QuotientAddGroup.eq_zero_iff _).2 hi
  simpa only [rep_proj,map_add,pi,add_zero] using same

def label (c : Labels a b) (p : ↥((support c)ᶜ)) : Region c := region c (cover p.val).choose

theorem label_spec (c : Labels a b) (p : ↥((support c)ᶜ)) {x : X a b} (h : p.val∈tileImage x) :
    label c p=region c x := overlap_label c p.property (cover p.val).choose_spec h

private theorem center_proj (z : Grid) :
    Q a b (integerGrid z) = cellOrigin (lattice a b) (project a b z) := rfl

private theorem center_eq (c : Labels a b) {x y : X a b} (he : region c x=region c y) :
    connectedComponentIn (support c)ᶜ (cellOrigin _ x)=connectedComponentIn (support c)ᶜ (cellOrigin _ y) := by
  let C (x : X a b) := connectedComponentIn (support c)ᶜ (cellOrigin _ x)
  have along (z : Grid) (d : Dir) (om : c (project a b (anchor z d)) d=d) :
      C (project a b z)=C (project a b (neighborCenter z d)) := by
    have safe := midpoint_safe c z d om
    obtain ⟨h₁,h₂⟩ := side_tiles z d mid
    exact (to_center c h₁ safe).symm.trans (to_center c h₂ safe)
  have step : ∀ u v,(mesh a b).Across (keep c) u v → C u=C v := by
    rintro _ _ ⟨⟨⟨u,d⟩,h⟩,rfl,rfl⟩
    let z := if d=up then rep u+(0,1) else rep u
    have aa : project a b (anchor z d)=u := by cases d <;> simp [anchor,z] <;> exact rep_proj _
    have om : c u d=d := not_not.mp (decide_eq_false_iff_not.mp h)
    have eq := along z d (aa ▸ om)
    rcases incidence (a:=a) (b:=b) z d with ⟨hl,hr,_⟩|⟨hr,hl,_⟩
    · rw [aa] at hl hr; rw [hl,hr]; exact eq
    · rw [aa] at hl hr; rw [hl,hr]; exact eq.symm
  exact congrArg (Quot.lift C step) he

theorem same_component_of_label (c : Labels a b) (p q : ↥((support c)ᶜ)) (eq : label c p=label c q) :
    connectedComponentIn (support c)ᶜ p.val=connectedComponentIn (support c)ᶜ q.val := by
  have atCenter (u : ↥((support c)ᶜ)) :
      connectedComponentIn (support c)ᶜ u.val =
        connectedComponentIn (support c)ᶜ (cellOrigin _ (cover u.val).choose) := by
    obtain ⟨w,hw,eq⟩ := (cover u.val).choose_spec
    have path := to_center c hw (eq ▸ u.property)
    simpa only [center_proj,rep_proj,eq] using path
  exact (atCenter p).trans ((center_eq c eq).trans (atCenter q).symm)

theorem clopen_label [Finite (X a b)] (c : Labels a b) (r : Region c) :
    IsClopen ((label c) ⁻¹' {r}) := by
  classical
  let : T1Space (Realization (lattice a b)) := QuotientAddGroup.t1Space_iff.mpr
    (grid_embedding.isClosedMap _ (isClosed_discrete _))
  have closed (P : Region c → Prop) : IsClosed {p | P (label c p)} := by
    have replace : {p | P (label c p)} =
        Subtype.val ⁻¹' (⋃ x : {x : X a b // P (region c x)}, tileImage x.val) := by
      ext p; constructor
      · intro h; exact Set.mem_iUnion.mpr ⟨⟨(cover p.val).choose,h⟩,(cover p.val).choose_spec⟩
      · intro h
        obtain ⟨x,hx⟩ := Set.mem_iUnion.mp h
        change P (label c p)
        rw [label_spec c p hx]; exact x.property
    rw [replace]
    exact (isCompact_iUnion (fun _ => compact_tile _)).isClosed.preimage continuous_subtype_val
  exact ⟨closed (·=r),isClosed_compl_iff.mp (closed (·≠r))⟩

/-- The label of a point identifies its actual topological connected component. -/
theorem same_component_iff [Finite (X a b)] (c : Labels a b) (p q : ↥((support c)ᶜ)) :
    q.val ∈ connectedComponentIn (support c)ᶜ p.val ↔ label c q=label c p := by
  constructor
  · intro h
    rw [connectedComponentIn_eq_image p.property] at h
    obtain ⟨u,hu,eq⟩ := h
    have same : u=q := Subtype.ext eq
    exact (isPreconnected_connectedComponent.subset_isClopen (clopen_label c (label c p))
      ⟨p,mem_connectedComponent,rfl⟩) (same ▸ hu)
  · intro eq
    rw [same_component_of_label c p q eq.symm]
    exact mem_connectedComponentIn q.property

end
end Toroidal.OriginalRegions
