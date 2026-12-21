import Toroidal.PlanarComplement

namespace Toroidal.PhysicalCellPaths
open Dir PhysicalTiles PlanarComplement EmbeddedHoneycomb FlatHexagons TorusCover
noncomputable section
variable {a b : ℤ}

def inner (z : Grid) : Set Plane := {p |
  |2*(p.1-z.1)-(p.2-z.2)| < 1 ∧ |2*(p.2-z.2)-(p.1-z.1)| < 1 ∧ |(p.1-z.1)+(p.2-z.2)| < 1}

private theorem inner_sub {z : Grid} {p : Plane} (h : p∈inner z) : p∈hex z :=
  ⟨h.1.le,h.2.1.le,h.2.2.le⟩

theorem interior_disjoint (z w : Grid) {p : Plane} (hz : p ∈ inner z) (hw : p ∈ hex w) : z=w := by
  have no (s : Grid) (d : Dir) (h : p ∈ inner s ∧ p ∈ hex (neighborCenter s d) ∨
      p ∈ hex s ∧ p ∈ inner (neighborCenter s d)) : False := by
    rcases h with ⟨h,k⟩|⟨h,k⟩ <;> cases d <;> norm_num [inner,hex,neighborCenter,abs_lt,abs_le] at * <;> linarith
  rcases neighbors (inner_sub hz) hw with e|⟨d,rfl⟩|⟨d,rfl⟩
  · exact e
  · exact (no _ d (.inl ⟨hz,hw⟩)).elim
  · exact (no _ d (.inr ⟨hw,hz⟩)).elim

theorem side_tiles (z : Grid) (d : Dir) (t : Time) :
    line (anchor z d) d t ∈ hex z ∧ line (anchor z d) d t ∈ hex (neighborCenter z d) := by
  obtain ⟨t,lo,hi⟩ := t
  cases d <;> norm_num [line,anchor,neighborCenter,hex,integerGrid,physA,physB,offset,abs_le] <;>
    repeat' apply And.intro
  all_goals linarith

def mid : Time := ⟨1/2,by constructor <;> norm_num⟩

theorem midpoint_tiles {z w : Grid} {d : Dir} (hw : line (anchor z d) d mid ∈ hex w) :
    w=z ∨ w=neighborCenter z d := by
  have hz := (side_tiles z d mid).1
  rcases neighbors hz hw with rfl|⟨k,rfl⟩|⟨k,eq⟩
  · exact Or.inl rfl
  · cases k <;> cases d <;> first | exact Or.inr rfl | exfalso; norm_num [line,anchor,mid,neighborCenter,hex,integerGrid,physA,physB,offset,abs_le] at hw
  · subst z
    cases k <;> cases d <;> exfalso <;>
      norm_num [line,anchor,mid,neighborCenter,hex,integerGrid,physA,physB,offset,abs_le] at hw <;> linarith

private theorem line_shift (x k : Grid) (d : Dir) (t : Time) :
    line (x+k) d t = line x d t + integerGrid k := by unfold line; rw [map_add]; abel

/-- Lift membership of the original changed support at a specified physical point. -/
theorem on_changed {p : Plane} {c : Labels a b} (h : Q a b p ∈ support c) :
    ∃ (w : Grid) (d : Dir) (t : Time), p=line (anchor w d) d t ∧ c (project a b (anchor w d)) d≠d := by
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
  obtain ⟨⟨⟨x,d⟩,ne,_⟩,t,ht⟩ := Set.mem_iUnion.mp hk
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨i,hi,eq⟩ := fiber (ht.symm.trans (line_projects z d t).symm)
  rw [← line_shift] at eq
  let w := if d=up then z+i+(0,1) else z+i
  have ew : anchor w d=z+i := by cases d <;> simp [w, anchor]
  refine ⟨w,d,t,ew ▸ eq,?_⟩
  have pi : project a b i=0 := (QuotientAddGroup.eq_zero_iff _).2 hi
  rw [ew,map_add,pi,add_zero]; exact ne

theorem inner_safe {z : Grid} {p : Plane} (c : Labels a b) (hp : p∈inner z) : Q a b p ∉ support c := by
  intro bad
  obtain ⟨w,d,t,rfl,_⟩ := on_changed bad
  obtain ⟨hw,hw'⟩ := side_tiles w d t
  have e := (interior_disjoint _ _ hp hw).symm.trans (interior_disjoint _ _ hp hw')
  cases d <;> simp [neighborCenter,Prod.ext_iff] at e

theorem midpoint_safe (c : Labels a b) (z : Grid) (d : Dir) (om : c (project a b (anchor z d)) d=d) :
    Q a b (line (anchor z d) d mid) ∉ support c := by
  intro bad
  obtain ⟨w,k,t,h,ne⟩ := on_changed bad
  obtain ⟨h₁,h₂⟩ := side_tiles w k t
  rw [← h] at h₁ h₂
  have s := midpoint_tiles h₁
  have t' := midpoint_tiles h₂
  have pair : w=z ∧ k=d := by
    rcases s with rfl|rfl <;> cases k <;> cases d <;>
      simp_all [neighborCenter,Prod.ext_iff] <;> omega
  exact ne (by simpa only [pair.1,pair.2] using om)

def radialPath (z : Grid) (p : Plane) (t : Time) := integerGrid z + t.val • (p-integerGrid z)
theorem innerPath {z : Grid} {p : Plane} (hp : p∈hex z) (t : Time) (ht : t.val<1) :
    radialPath z p t ∈ inner z := by
  obtain ⟨i,j⟩ := z
  obtain ⟨x,y⟩ := p
  obtain ⟨t,lo,hi⟩ := t
  have mul (f : ℝ) (h : |f|≤1) : |t*f|<1 := by
    rw [abs_mul,abs_of_nonneg lo]; exact (mul_le_of_le_one_right lo h).trans_lt ht
  obtain ⟨h₁,h₂,h₃⟩ := hp
  change |2*(_-_)-(_-_)|<1 ∧ |2*(_-_)-(_-_)|<1 ∧ |(_-_)+(_-_)|<1
  dsimp [radialPath,integerGrid]
  convert! And.intro (mul _ h₁) (And.intro (mul _ h₂) (mul _ h₃)) using 3 <;> congr 1 <;> ring

/-- Even points originally on an unchanged edge or vertex can be joined
to the center of *any* incident closed tile within the actual open complement. -/
theorem to_center (c : Labels a b) {z : Grid} {p : Plane} (hp : p∈hex z) (safe : Q a b p ∉ support c) :
    connectedComponentIn (support c)ᶜ (Q a b p) =
      connectedComponentIn (support c)ᶜ (Q a b (integerGrid z)) := by
  let f (t : Time) := Q a b (radialPath z p t)
  have cont : Continuous f := QuotientAddGroup.continuous_mk.comp
    (continuous_const.add (continuous_subtype_val.smul continuous_const))
  have z0 : integerGrid z=radialPath z p ⟨0,by constructor <;> norm_num⟩ := by simp [radialPath]
  have z1 : p=radialPath z p ⟨1,by constructor <;> norm_num⟩ := by simp [radialPath]
  have reach : Set.range f ⊆ (support c)ᶜ := by
    rintro _ ⟨t,rfl⟩
    rcases eq_or_lt_of_le t.property.2 with eq|lt
    · change Q a b (radialPath z p t) ∉ support c
      simpa [radialPath,eq] using safe
    · exact inner_safe c (innerPath hp t lt)
  apply connectedComponentIn_eq
  exact (isPreconnected_range cont).subset_connectedComponentIn
    (show Q a b p ∈ Set.range f from ⟨_,congrArg (Q a b) z1.symm⟩) reach
    (show Q a b (integerGrid z) ∈ Set.range f from ⟨_,congrArg (Q a b) z0.symm⟩)

end
end Toroidal.PhysicalCellPaths
