import Toroidal.EmbeddedHoneycomb

namespace Toroidal.HexagonWalls
open Dir TorusCover FlatHexagons EmbeddedHoneycomb
noncomputable section

/-- A lifted edge of the theta lattice with its actual endpoints. -/
def edge (s : Grid) (d : Dir) (t : ℝ) : Plane :=
  integerGrid s+(standardA+t • ((standardB+integerGrid (HexagonCover.generator d))-standardA))

private def insideBox (x y : ℝ) := |2*x+y|≤1 ∧ |x+2*y|≤1 ∧ |x-y|≤1
private theorem square (x y : ℝ) (x0 : 0≤x) (x1 : x≤1) (y0 : 0≤y) (y1 : y≤1) :
    insideBox x y ∨ insideBox (x-1) y ∨ insideBox x (y-1) ∨ insideBox (x-1) (y-1) := by
  simp only [insideBox,abs_le]
  by_cases xy : y≤x
  · by_cases h : 2*x+y≤1
    · left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    · by_cases j : x+2*y≤2
      · right; left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
      · right; right; right; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  · by_cases h : x+2*y≤1
    · left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    · by_cases j : 2*x+y≤2
      · right; right; left; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
      · right; right; right; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem tiles_cover (p : Plane) : ∃ z : Grid, gauge (p-integerGrid z)≤1 := by
  obtain ⟨x,y⟩ := p
  have cover := square (x-⌊x⌋) (y-⌊y⌋) (by linarith [Int.floor_le x])
    (by linarith [Int.lt_floor_add_one x]) (by linarith [Int.floor_le y]) (by linarith [Int.lt_floor_add_one y])
  rcases cover with h|h|h|h
  · use (⌊x⌋,⌊y⌋)
    simpa [gauge,insideBox,integerGrid,max_le_iff] using h
  · use (⌊x⌋+1,⌊y⌋)
    simpa [gauge,insideBox,integerGrid,max_le_iff,sub_add_eq_sub_sub] using h
  · use (⌊x⌋,⌊y⌋+1)
    simpa [gauge,insideBox,integerGrid,max_le_iff,sub_add_eq_sub_sub] using h
  · use (⌊x⌋+1,⌊y⌋+1)
    simpa [gauge,insideBox,integerGrid,max_le_iff,sub_add_eq_sub_sub] using h

private theorem boundary_cases (x y : ℝ) (h : gauge (x,y)=1) :
    2*x+y= -1 ∨ x-y= -1 ∨ x+2*y=1 ∨ 2*x+y=1 ∨ x-y=1 ∨ x+2*y= -1 := by
  unfold gauge at h; dsimp only at h
  simp only [max_def,abs] at h
  split_ifs at h <;> first | exact Or.inl (by linarith) | exact Or.inr (.inl (by linarith)) | exact Or.inr (.inr (.inl (by linarith))) | exact Or.inr (.inr (.inr (.inl (by linarith)))) | exact Or.inr (.inr (.inr (.inr (.inl (by linarith))))) | exact Or.inr (.inr (.inr (.inr (.inr (by linarith)))))

/-- Every point of the six straight sides is on one of the indicated theta
edges with its actual parameter. This includes all six corners. -/
theorem boundary_edge (p : Plane) (h : gauge p=1) :
    ∃ (z : Grid) (d : Dir) (t : Time), edge z d t.val=p := by
  obtain ⟨x,y⟩ := p
  have bounds : insideBox x y := by simpa [gauge,insideBox,max_le_iff] using h.le
  simp only [insideBox,abs_le] at bounds
  rcases boundary_cases x y h with w|w|w|w|w|w
  · refine ⟨(0,0),left,⟨-3*x-1,by constructor <;> linarith⟩,?_⟩
    apply Prod.ext <;> norm_num [edge,standardA,standardB,HexagonCover.generator,integerGrid] <;> linarith
  · refine ⟨(0,1),flat,⟨-3*x-1,by constructor <;> linarith⟩,?_⟩
    apply Prod.ext <;> norm_num [edge,standardA,standardB,HexagonCover.generator,integerGrid] <;> linarith
  · refine ⟨(0,1),up,⟨(3*x+1)/2,by constructor <;> linarith⟩,?_⟩
    apply Prod.ext <;> norm_num [edge,standardA,standardB,HexagonCover.generator,integerGrid] <;> linarith
  · refine ⟨(1,0),left,⟨2-3*x,by constructor <;> linarith⟩,?_⟩
    apply Prod.ext <;> norm_num [edge,standardA,standardB,HexagonCover.generator,integerGrid] <;> linarith
  · refine ⟨(1,0),flat,⟨2-3*x,by constructor <;> linarith⟩,?_⟩
    apply Prod.ext <;> norm_num [edge,standardA,standardB,HexagonCover.generator,integerGrid] <;> linarith
  · refine ⟨(0,0),up,⟨(3*x+1)/2,by constructor <;> linarith⟩,?_⟩
    apply Prod.ext <;> norm_num [edge,standardA,standardB,HexagonCover.generator,integerGrid] <;> linarith

private theorem wall (p : Plane) (inner : insideBox p.1 p.2)
    (hit : 2*p.1+p.2= -1 ∨ p.1+2*p.2= -1 ∨ p.1-p.2=1) : gauge p=1 := by
  refine le_antisymm (by simpa [gauge,insideBox,max_le_iff] using inner) ?_
  unfold gauge
  rw [le_max_iff,le_max_iff]
  rcases hit with h|h|h
  · left; rw [h]; norm_num
  · right; left; rw [h]; norm_num
  · right; right; rw [h]; norm_num

/-- Every standard colored ray belongs to the boundary of a translate of the hexagon. -/
theorem edge_boundary (s : Grid) (d : Dir) (t : Time) :
    ∃ z, gauge (edge s d t.val-integerGrid z)=1 := by
  have lo := t.property.1; have hi := t.property.2
  have reduce (v : Grid) : edge s d t.val-integerGrid (s+v)=edge 0 d t.val-integerGrid v := by
    unfold edge; rw [map_add,map_zero,zero_add]; abel
  refine ⟨s+(if d=flat then (-1,0) else 0),?_⟩
  rw [reduce]
  cases d <;> apply wall
  all_goals norm_num [edge,standardA,standardB,integerGrid,HexagonCover.generator,insideBox,abs_le]
  all_goals ring_nf <;> grind

def drawing (K : AddSubgroup Grid) : Set (Realization K) := ⋃ d, modelColor K d

private theorem segment_proj (K : AddSubgroup Grid) (z : Grid) (d : Dir) (t : Time) :
    QuotientAddGroup.mk' (K.map integerGrid) (edge z d t.val)=
      segment K (QuotientAddGroup.mk' K z) standardA (standardB+integerGrid (HexagonCover.generator d)) t := by
  unfold edge EmbeddedHoneycomb.segment; rw [map_add]; rfl

private theorem translated (i z : Grid) (d : Dir) (t : ℝ) :
    edge (i+z) d t=integerGrid i+edge z d t := by unfold edge; rw [map_add,add_assoc]

private theorem lift_drawing (K : AddSubgroup Grid) (x : Realization K) :
    x∈drawing K ↔ ∃ z d t, (QuotientAddGroup.mk' (K.map integerGrid)) (edge z d (t : Time).val)=x := by
  constructor
  · intro hx
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hx
    obtain ⟨s,t,eq⟩ := Set.mem_iUnion.mp hd
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective K s
    exact ⟨z,d,t,(segment_proj K z d t).trans eq⟩
  · rintro ⟨z,d,t,rfl⟩
    exact Set.mem_iUnion.mpr ⟨d,Set.mem_iUnion.mpr ⟨_,t,(segment_proj K z d t).symm⟩⟩

theorem on_wall (K : AddSubgroup Grid) (p : Plane) :
    QuotientAddGroup.mk' (K.map integerGrid) p ∈ drawing K ↔ ∃ z, gauge (p-integerGrid z)=1 := by
  rw [lift_drawing]
  constructor
  · rintro ⟨z,d,t,eq⟩
    have zero : QuotientAddGroup.mk' (K.map integerGrid) (p-edge z d t.val)=0 := by rw [map_sub,eq,sub_self]
    obtain ⟨i,_,hi⟩ := (QuotientAddGroup.eq_zero_iff _).1 zero
    obtain ⟨w,hw⟩ := edge_boundary z d t
    exact ⟨i+w,by rw [map_add,hi,show p-(p-edge z d t.val+integerGrid w)=edge z d t.val-integerGrid w by abel,hw]⟩
  · rintro ⟨z,h⟩
    obtain ⟨i,d,t,he⟩ := boundary_edge _ h
    exact ⟨z+i,d,t,by rw [translated,he,add_sub_cancel]⟩

theorem complement (K : AddSubgroup Grid) :
    (drawing K)ᶜ=⋃ z : Grid, Set.range (source K z) := by
  ext x
  obtain ⟨p,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  constructor
  · intro outside
    obtain ⟨z,h⟩ := tiles_cover p
    have inside : gauge (p-integerGrid z)<1 := h.lt_of_ne (fun eq => outside ((on_wall K p).2 ⟨z,eq⟩))
    exact Set.mem_iUnion.mpr ⟨z,⟨p-integerGrid z,inside⟩,by change QuotientAddGroup.mk' _ (_+_)=_; rw [add_sub_cancel]⟩
  · intro image hx
    obtain ⟨z,u,eu⟩ := Set.mem_iUnion.mp image
    rw [←eu] at hx
    obtain ⟨w,hw⟩ := (on_wall K (integerGrid z+u.val)).1 hx
    let v := integerGrid z+u.val-integerGrid w
    have veq : u.val-v=integerGrid (w-z) := by rw [map_sub]; dsimp [v]; abel
    have z0 := separated u v hw.le _ veq
    have equal : w=z := sub_eq_zero.mp z0
    rw [equal,add_sub_cancel_left] at hw
    exact u.property.ne hw

private theorem overlap (K : AddSubgroup Grid) (z w : Grid)
    (nonempty : (Set.range (source K z) ∩ Set.range (source K w)).Nonempty) :
    Set.range (source K z)=Set.range (source K w) := by
  obtain ⟨_,⟨u,rfl⟩,v,eq⟩ := nonempty
  have same := congrArg (projection integerGrid K) eq
  simp only [projects] at same
  have uv : v=u := (open_embedding _ le_rfl 0).injective same
  subst v
  change QuotientAddGroup.mk' (K.map integerGrid) (_+u.val)=QuotientAddGroup.mk' _ (_+u.val) at eq
  simp only [map_add,add_left_inj] at eq
  apply congrArg Set.range; funext t
  change QuotientAddGroup.mk' _ (_+t.val)=QuotientAddGroup.mk' _ (_+t.val)
  simp only [map_add,eq]

/-- Every connected component of the complement of the *drawn* standard
colored graph in the period quotient is one of the open hexagon images. -/
theorem component (K : AddSubgroup Grid) (x : Realization K) (hx : x∈(drawing K)ᶜ) :
    ∃ z, connectedComponentIn (drawing K)ᶜ x=Set.range (source K z) := by
  classical
  let U (z : Grid) := Set.range (source K z)
  have incl : K.map integerGrid ≤ integerGrid.range := fun _ ⟨i,_,h⟩ => ⟨i,h⟩
  have opens (z) : IsOpen (U z) := (open_embedding _ incl z).isOpen_range
  have inside (z) : U z ⊆ (drawing K)ᶜ := by rw [complement]; exact Set.subset_iUnion _ z
  have cx := hx
  rw [complement] at cx; obtain ⟨z,hz⟩ := Set.mem_iUnion.mp cx
  let rest := ⋃ w : {w // U w≠U z}, U w.val
  have op : IsOpen rest := isOpen_iUnion (fun w => opens w.val)
  have dis : Disjoint (U z) rest := by
    apply Set.disjoint_left.mpr
    intro y hy hrest
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hrest
    exact w.2 (overlap K _ _ ⟨y,hw,hy⟩)
  have union : (drawing K)ᶜ ⊆ U z ∪ rest := by
    intro y hy
    rw [complement] at hy; obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hy
    by_cases same : U w=U z
    · exact Or.inl (same ▸ hw)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨w,same⟩,hw⟩)
  have lower : IsPreconnected (U z) := by
    have eq : Set.range (source K z ∘ radial)=U z := by simp [Set.range_comp,radial.surjective.range_eq,U]
    exact eq ▸ isPreconnected_range ((open_embedding _ incl z).continuous.comp radial.continuous)
  refine ⟨z,Set.Subset.antisymm ?_ (lower.subset_connectedComponentIn hz (inside z))⟩
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (opens z) op dis
    ((connectedComponentIn_subset _ _).trans union) ⟨x,mem_connectedComponentIn hx,hz⟩

theorem model_disks (K : AddSubgroup Grid) : ∀ x ∈ (drawing K)ᶜ,
    Nonempty (connectedComponentIn (drawing K)ᶜ x ≃ₜ Plane) := by
  intro x hx
  obtain ⟨z,hz⟩ := component K x hx
  obtain ⟨homeo⟩ := disk K z
  exact ⟨(Homeomorph.setCongr hz).trans homeo.symm⟩

/-- The marked realization would also prove the original disk statement. The
input is printed explicitly so it cannot disappear from the theorem's audit. -/
theorem physical_disks_of_realizes {a b : ℤ} [Finite (TorusCell a b)] (c : Labels a b) (hc : Proper c)
    (K : AddSubgroup Grid) (chart : Cell ⧸ K ≃ Rays.BranchOn c false)
    (g : Realization (lattice a b) ≃ₜ Realization K) (mark : Realizes c hc K chart g) :
    DiskComplement c := by
  have whole : g '' support c=drawing K := by simp only [support,drawing,Set.image_iUnion,mark.1]
  have cmp : g '' (support c)ᶜ=(drawing K)ᶜ := (g.image_compl _).trans (congrArg (fun S => Sᶜ) whole)
  intro x hx
  have hx' : g x∈(drawing K)ᶜ := cmp ▸ Set.mem_image_of_mem g hx
  have image := g.image_connectedComponentIn hx
  rw [cmp] at image
  obtain ⟨e⟩ := model_disks K _ hx'
  exact ⟨((g.image _).trans (Homeomorph.setCongr image)).trans e⟩

end
end Toroidal.HexagonWalls
