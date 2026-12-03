import Toroidal.BrickChart
import Toroidal.StripDisk
import Toroidal.OriginalRegions
import Toroidal.RegionRows

namespace Toroidal.OriginalDisks
open Dir HoneycombEuler FlatHexagons TorusCover EmbeddedHoneycomb PhysicalTiles PhysicalCellPaths
open OriginalRegions RegionRows DevelopedHeights PlanarComplement BrickChart Topology Set
noncomputable section
variable {a b : ℤ}

private theorem row_tile (x : ℝ) (j : ℤ) : ∃ i : ℤ, |x-(2*i-j)|≤1 := by
  let i := ⌊(x+j+1)/2⌋
  exact ⟨i,abs_le.mpr ⟨by dsimp [i]; linarith [Int.floor_le ((x+j+1)/2)],
    by dsimp [i]; linarith [Int.lt_floor_add_one ((x+j+1)/2)]⟩⟩

private theorem tile_order {u x : ℝ} {i k j : ℤ} (lt : u<x)
    (hu : |u-(2*i-j)|≤1) (hx : |x-(2*k-j)|≤1) : i ≤ k := by
  by_contra! bad
  have h : (k:ℝ)+1≤(i:ℝ) := by exact_mod_cast (show k+1 ≤ i by omega)
  linarith [(abs_le.mp hu).1,(abs_le.mp hx).2]

private theorem row_interval (C : Set Cell)
    (hc : ∀ z d n, z∈C → advance d z n∈C → ∀ i≤n, advance d z i∈C) (y u v : ℝ)
    (hu : ∀ z, (u,y)∈brick z → z∈C) (hv : ∀ z, (v,y)∈brick z → z∈C)
    (x : ℝ) (hx : x∈Icc u v) : ∀ z, (x,y)∈brick z → z∈C := by
  rintro ⟨k,j⟩ ⟨h₁,h₂⟩
  rcases hx.1.eq_or_lt with rfl|ux
  · exact hu _ ⟨h₁,h₂⟩
  rcases hx.2.eq_or_lt with rfl|xv
  · exact hv _ ⟨h₁,h₂⟩
  obtain ⟨i,hi⟩ := row_tile u j
  obtain ⟨l,hl⟩ := row_tile v j
  have ik := tile_order ux hi h₁
  have kl := tile_order xv h₁ hl
  have adv (n : ℕ) : advance up (i,j) n=(i+(n:ℤ),j) := by
    ext <;> simp [advance,neighborCenter]
  have loc (z : ℤ) (le : i≤z) : advance up (i,j) (z-i).toNat=(z,j) := by
    rw [adv,Int.toNat_of_nonneg (sub_nonneg.mpr le)]; congr 1; omega
  have start := hu (i,j) ⟨hi,h₂⟩
  have finish := hv (l,j) ⟨hl,h₂⟩
  have h := hc _ up (l-i).toNat start ((loc l (ik.trans kl)) ▸ finish) (k-i).toNat (by omega)
  rwa [loc k ik] at h

private def sector (c : Labels a b) (r : Region c) := (label c) ⁻¹' {r}

private def componentChart [Finite (X a b)] (c : Labels a b) (p : ↥((support c)ᶜ)) :
    connectedComponentIn (support c)ᶜ p.val ≃ₜ sector c (label c p) where
  toFun z := ⟨⟨z.val,connectedComponentIn_subset _ _ z.property⟩,(same_component_iff c p _).1 z.property⟩
  invFun w := ⟨w.val.val,(same_component_iff c p w.val).2 w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Every actual component of the complement in the original torus is an open
disk. The homeomorphism is constructed from the original line segments. -/
theorem physical_disks [Fintype (X a b)] (c : Labels a b) (hc : Proper c)
    (cop : IsCoprime a b) (pos : 0<nBranch c) : DiskComplement c := by
  classical
  obtain ⟨P,hP,across,rows⟩ := row_convex c hc cop pos
  obtain ⟨s,embedding,inPatch,right,inverse⟩ := section_of_development c P hP across
  intro x safe
  let p : ↥((support c)ᶜ) := ⟨x,safe⟩
  let r := label c p
  let V := sector c r
  let f (q : V) := unbrick.symm (s q.val)
  have ef : IsOpenEmbedding f :=
    unbrick.symm.isOpenEmbedding.comp (embedding.comp (clopen_label c r).isOpen.isOpenEmbedding_subtypeVal)
  let U := range f
  have membership (bpt : Plane) : bpt∈U ↔ ∀ z, bpt∈brick z → z∈centers c P r := by
    constructor
    · rintro ⟨q,rfl⟩ z hz
      have here := (maps_brick z (f q)).2 hz
      change unbrick (unbrick.symm (s q.val)) ∈ hex z at here
      rw [unbrick.apply_symm_apply] at here
      obtain ⟨j,hj⟩ := mem_iUnion.mp (inPatch (mem_range_self q.val))
      have loc := PlanarComplement.overlap c P across hj here (show Q a b (s q.val) ∉ support c by rw [right]; exact q.val.property)
      rw [hP] at loc
      have zpos : P (project a b z)=z := sub_right_inj.mp loc
      have incident : q.val.val∈tileImage (project a b z) := by
        rw [placed]; exact ⟨s q.val,here,right _⟩
      exact ⟨zpos,(label_spec c q.val incident).symm.trans q.property⟩
    · intro all
      let t := unbrick bpt
      have tiles (z : Grid) (hz : t∈hex z) : z∈centers c P r := all z ((maps_brick z _).1 hz)
      obtain ⟨z,hz⟩ := covers t
      have cen := tiles z hz
      have inP : t∈patch P := mem_iUnion.mpr ⟨project a b z,by rw [cen.1]; exact hz⟩
      have avoid : Q a b t∉support c := by
        intro hit
        obtain ⟨w,d,u,eq,ne⟩ := on_changed hit
        obtain ⟨hw,hw'⟩ := side_tiles w d u
        rw [← eq] at hw hw'
        have a₁ := tiles w hw
        have a₂ := tiles _ hw'
        have one : advance d w 1 = neighborCenter w d := by cases d <;> simp [advance,neighborCenter]
        have a₃ := (rows r w d 1 a₁ (one ▸ a₂)).2 0 (by decide)
        exact ne (by simpa [advance] using a₃)
      let q : ↥((support c)ᶜ) := ⟨Q a b t,avoid⟩
      have lab : label c q=r := (label_spec c q (show q.val∈tileImage (project a b z) by
        rw [placed]; exact ⟨t,hz,rfl⟩)).trans cen.2
      refine ⟨⟨q,lab⟩,?_⟩
      change unbrick.symm (s ⟨Q a b t,avoid⟩)=bpt
      rw [inverse t inP avoid]; exact unbrick.symm_apply_apply _
  have between (y u v : ℝ) (hu : (u,y)∈U) (hv : (v,y)∈U) (t : ℝ) (ht : t∈Icc u v) : (t,y)∈U :=
    (membership _).2 (row_interval (centers c P r) (fun z d n h k => (rows r z d n h k).1)
      y u v ((membership _).1 hu) ((membership _).1 hv) t ht)
  let original := componentChart c p
  let chart := original.trans ef.isEmbedding.toHomeomorph
  have pre : IsPreconnected U := by
    let : PreconnectedSpace (connectedComponentIn (support c)ᶜ p.val) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    have img := isPreconnected_range (continuous_subtype_val.comp chart.continuous)
    simpa only [range_comp,chart.surjective.range_eq,image_univ,Subtype.range_coe] using img
  have point : U.Nonempty := ⟨_,mem_range_self (⟨p,rfl⟩ : V)⟩
  have bounded : Bornology.IsBounded U := ((compact_patch P).image unbrick.symm.continuous).isBounded.subset (by
    rintro _ ⟨q,rfl⟩; exact ⟨s q.val,inPatch (mem_range_self _),rfl⟩)
  obtain ⟨disk⟩ := StripDisk.disk U ef.isOpen_range point pre bounded between
  exact ⟨chart.trans disk⟩

end
end Toroidal.OriginalDisks
