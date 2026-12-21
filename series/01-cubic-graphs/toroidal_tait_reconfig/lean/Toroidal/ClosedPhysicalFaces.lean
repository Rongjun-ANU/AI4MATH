import Toroidal.ClosedRowStack
import Toroidal.FaceClosures

/-! A closed parameter disk for each *original* face, obtained before taking the
period quotient. The lift is embedded in the plane. Projection is bijective
over the physical open face and retains separate boundary occurrences. -/
namespace Toroidal.ClosedPhysicalFaces
open Dir TorusCover FlatHexagons EmbeddedHoneycomb HoneycombEuler PhysicalTiles PlanarComplement
open RegionDevelopment RegionRows DevelopedHeights OriginalRegions FaceClosures BrickChart ClosedRowStack Set Topology
noncomputable section
variable {a b : ℤ} [Fintype (X a b)]

private def centerX (z : Cell) : ℤ := 2*z.1-z.2

private theorem adjacent_rows (c : Labels a b) (P : X a b → Cell) (lifted : ∀ x, project a b (P x)=x)
    (across : ∀ e : RegionEuler.Mesh.Omitted (keep c), P ((mesh a b).left e)-P ((mesh a b).right e)=delta e.val.2)
    (r : Region c) (j : ℤ) {s t : Cell} (hs : s∈centers c P r) (ht : t∈centers c P r) (sl : s.2≤j) (th : j<t.2) :
    ∃ z∈centers c P r, ∃ w∈centers c P r, z.2=j ∧ w.2=j+1 ∧ |centerX z-centerX w|≤1 := by
  classical
  by_contra no
  let low (x : X a b) : Prop := region c x=r ∧ (P x).2≤j
  have same : ∀ u v, (mesh a b).Across (keep c) u v → low u=low v := by
    rintro u v ⟨e,rfl,rfl⟩
    let u := (mesh a b).left e
    let v := (mesh a b).right e
    have eq : region c u=region c v := Quot.sound ⟨e,rfl,rfl⟩
    by_cases h : region c u=r
    · have h' := eq.symm.trans h
      have cu : P u∈centers c P r := by constructor <;> rw [lifted]; exact h
      have cv : P v∈centers c P r := by constructor <;> rw [lifted]; exact h'
      have fx := congrArg Prod.fst (across e); have fy := congrArg Prod.snd (across e)
      change (P u).1-(P v).1=(delta e.val.2).1 at fx
      change (P u).2-(P v).2=(delta e.val.2).2 at fy
      have cross {p q : Cell} (pC : p∈centers c P r) (qC : q∈centers c P r)
          (dy : q.2=p.2+1) (near : |centerX p-centerX q|≤1) :
          p.2≤j ↔ q.2≤j := by
        constructor
        · intro hp; by_contra hq
          exact no ⟨p,pC,q,qC,by omega,by omega,near⟩
        · omega
      apply propext
      change (region c u=r ∧ (P u).2≤j) ↔ region c v=r ∧ (P v).2≤j
      simp only [h,h',true_and]
      cases d : e.val.2 <;> rw [d] at fx fy <;> simp only [delta] at fx fy
      · apply cross cu cv (by omega)
        simp only [centerX,abs_le]; omega
      · symm; apply cross cv cu (by omega)
        simp only [centerX,abs_le]; omega
      · omega
    · have h' : region c v≠r := fun hr => h (eq.trans hr)
      apply propext; change (_ ∧ _) ↔ (_ ∧ _); simp [h,h',u,v] at *
  have test := congrArg (Quot.lift low same) (hs.2.trans ht.2.symm)
  change low (project a b s)=low (project a b t) at test
  have lo : low (project a b s) := ⟨hs.2,hs.1.symm ▸ sl⟩
  have hi : low (project a b t) := test ▸ lo
  exact (not_le.mpr th) (ht.1 ▸ hi.2)

private def RowBounds (C : Set Cell) (j i k : ℤ) := (i,j)∈C ∧ (k,j)∈C ∧
  ∀ m, (m,j)∈C → i≤m ∧ m≤k

private theorem extremes {C : Set Cell} (fin : C.Finite) (j : ℤ) (occ : ∃ i, (i,j)∈C) :
    ∃ i k, RowBounds C j i k := by
  let R := C ∩ {z | z.2=j}
  have f : R.Finite := fin.subset inter_subset_left
  obtain ⟨i,hi⟩ := occ
  have ne : R.Nonempty := ⟨(i,j),hi,rfl⟩
  obtain ⟨⟨l,u⟩,⟨hl,rfl⟩,least⟩ := R.exists_min_image Prod.fst f ne
  obtain ⟨⟨k,v⟩,⟨hk,eq⟩,greatest⟩ := R.exists_max_image Prod.fst f ne
  change v=u at eq; subst v
  exact ⟨l,k,hl,hk,fun m h => ⟨least _ ⟨h,rfl⟩,greatest _ ⟨h,rfl⟩⟩⟩

private def makeRow (j l r : ℤ) (w : l≤r) : Row :=
  ⟨2*(l:ℝ)-j-1,2*(r:ℝ)-j+1,(j:ℝ)-1/2,by exact_mod_cast (by omega : 2*l-j-1<2*r-j+1)⟩

private theorem in_row {C : Set Cell} {j l r : ℤ} (h : RowBounds C j l r) (le : l≤r)
    (fill : ∀ (i : ℤ), (l ≤ i) → (i ≤ r) → (i,j)∈C) (p : Plane) :
    p∈(makeRow j l r le).rect ↔ ∃ i, (i,j)∈C ∧ p∈brick (i,j) := by
  have form : p∈(makeRow j l r le).rect ↔
      (2*(l:ℝ)-j-1≤p.1 ∧ p.1≤2*(r:ℝ)-j+1) ∧ |p.2-j|≤1/2 := by
    change ((_≤p.1 ∧ _≤p.2) ∧ (p.1≤_ ∧ p.2≤_)) ↔ _
    dsimp [makeRow]; rw [abs_le]; constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  rw [form]; constructor
  · rintro ⟨⟨xl,xr⟩,hy⟩
    let i := ⌊(p.1+j+1)/2⌋
    have above : (l:ℝ)≤(p.1+j+1)/2 := by linarith
    have il : l ≤ i := Int.le_floor.mpr above
    let k := min i r
    have kk : l≤k := le_min il le
    refine ⟨k,fill k kk (min_le_right _ _),?_,hy⟩
    change |p.1-(2*(k:ℝ)-j)|≤1; rw [abs_le]
    by_cases bound : i≤r
    · have eq : k=i := min_eq_left bound
      rw [eq]; dsimp [i]
      constructor <;> linarith [Int.floor_le ((p.1+j+1)/2),Int.lt_floor_add_one ((p.1+j+1)/2)]
    · rw [show k=r from min_eq_right (le_of_not_ge bound)]
      have h' : (r:ℝ)≤(i:ℝ) := by exact_mod_cast (le_of_not_ge bound)
      have h₁ := Int.floor_le ((p.1+j+1)/2)
      change (i:ℝ)≤_ at h₁; constructor <;> linarith
  · rintro ⟨i,hi,hx,hy⟩
    have bnd := h.2.2 i hi
    have lo : (l:ℝ)≤(i:ℝ) := by exact_mod_cast bnd.1
    have up : (i:ℝ)≤(r:ℝ) := by exact_mod_cast bnd.2
    change |p.1-(2*(i:ℝ)-j)|≤1 at hx
    exact ⟨⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩,hy⟩

/-- Each developed region, with all its tile boundaries, is a closed disk in
the brick coordinates. Different physical boundary occurrences are still separate. -/
theorem developed_disk_chart (c : Labels a b) (P : X a b → Cell) (lifted : ∀ x, project a b (P x)=x)
    (across : ∀ e : RegionEuler.Mesh.Omitted (keep c), P ((mesh a b).left e)-P ((mesh a b).right e)=delta e.val.2)
    (r : Region c)
    (fill : ∀ z d n, z∈centers c P r → advance d z n∈centers c P r → ∀ i≤n, advance d z i∈centers c P r) :
    ∃ F : C(PortalSquare.Square,Plane), IsEmbedding F ∧
      range F=(⋃ z : centers c P r, brick z.val) ∧ ∀ p, PortalSquare.Inside p → F p∈interior (range F) := by
  classical
  let C := centers c P r
  have fin : C.Finite := (finite_range P).subset fun z h => ⟨project a b z,h.1⟩
  obtain ⟨x,hx⟩ : ∃ x, region c x=r := Quot.inductionOn r (fun x => ⟨x,rfl⟩)
  have px : P x∈C := by constructor <;> rw [lifted]; exact hx
  have ne : C.Nonempty := ⟨P x,px⟩
  obtain ⟨low,hl,minimal⟩ := C.exists_min_image Prod.snd fin ne
  obtain ⟨high,hh,maximal⟩ := C.exists_max_image Prod.snd fin ne
  have lh := minimal high hh
  let n := (high.2-low.2).toNat
  have span : (n:ℤ)=high.2-low.2 := Int.toNat_of_nonneg (sub_nonneg.mpr lh)
  let level (i : ℕ) := low.2+(i:ℤ)
  have cross (i : ℕ) (hi : i<n) := adjacent_rows c P lifted across r (level i) hl hh
    (show low.2≤level i by dsimp [level]; omega) (show level i<high.2 by dsimp [level]; omega)
  have occ (i : ℕ) (hi : i≤n) : ∃ x, (x,level i)∈C := by
    by_cases e : i=n
    · subst i; exact ⟨high.1,(show level n=high.2 by dsimp [level]; omega) ▸ hh⟩
    obtain ⟨z,hz,w,hw,eq,_⟩ := cross i (by omega)
    exact ⟨z.1,eq ▸ hz⟩
  choose L R bounds using fun i : Fin (n+1) => extremes fin (level i.val) (occ i.val (by omega))
  let atIndex (i : ℕ) : Fin (n+1) := ⟨min i n,by omega⟩
  let A (i : ℕ) := makeRow (level i) (L (atIndex i)) (R (atIndex i))
    ((bounds (atIndex i)).2.2 _ (bounds (atIndex i)).2.1).1
  have idx (i : Fin (n+1)) : atIndex i.val=i := Fin.ext (min_eq_left (by omega))
  have heights (i : ℕ) : (A i).y=(level i:ℝ)-1/2 := rfl
  have steps (j : ℕ) (hj : j<n) : (A j).y+1=(A (j+1)).y := by simp [heights,level]; ring
  have portals (j : ℕ) (hj : j<n) : max (A j).l (A (j+1)).l < min (A j).r (A (j+1)).r := by
    obtain ⟨z,hz,w,hw,zj,wj,near⟩ := cross j hj
    let i : Fin (n+1) := ⟨j,by omega⟩
    let k : Fin (n+1) := ⟨j+1,by omega⟩
    have wk : w.2=level k.val := by dsimp [k,level] at *; omega
    have zb := (bounds i).2.2 z.1 (zj ▸ hz)
    have wb := (bounds k).2.2 w.1 (wk ▸ hw)
    have eji : atIndex j=i := idx i
    have ejk : atIndex (j+1)=k := idx k
    unfold A; simp only [makeRow,eji,ejk,max_lt_iff,lt_min_iff]
    simp only [centerX,abs_le] at near
    change _≤_ ∧ _≤_ at zb wb
    rw [←zj,←wk]
    repeat' apply And.intro
    all_goals exact_mod_cast (by omega : _)
  obtain ⟨T⟩ := closed_stack A n steps portals
  refine ⟨T.map,(T.map.continuous.isClosedEmbedding T.inj).isEmbedding,T.image.trans ?_,?_⟩
  swap
  · rw [T.image]; exact T.inside
  have row (i : Fin (n+1)) (p : Plane) : p∈(A i.val).rect ↔ ∃ x, (x,level i.val)∈C ∧ p∈brick (x,level i.val) := by
    unfold A; simp only [idx]
    apply in_row (bounds i)
    intro x xl xr
    let l := L i; let y := level i.val
    have step (n : ℕ) : advance up (l,y) n=(l+(n:ℤ),y) := by ext <;> simp [advance,neighborCenter]
    have atX {m : ℤ} (hm : l≤m) : advance up (l,y) (m-l).toNat=(m,y) := by
      rw [step,Int.toNat_of_nonneg (sub_nonneg.mpr hm)]; congr 1; omega
    exact atX xl ▸ fill (l,y) up (R i-l).toNat (bounds i).1
      ((atX (le_trans xl xr)).symm ▸ (bounds i).2.1) (x-l).toNat (by omega)
  ext p; constructor
  · intro hit; obtain ⟨i,h⟩ := mem_iUnion.mp hit
    obtain ⟨x,hx,hp⟩ := (row i p).1 h
    exact mem_iUnion.mpr ⟨⟨_,hx⟩,hp⟩
  · intro hit; obtain ⟨z,hz⟩ := mem_iUnion.mp hit
    have lower := minimal z.val z.property; have upper := maximal z.val z.property
    let i : Fin (n+1) := ⟨(z.val.2-low.2).toNat,by omega⟩
    have y : level i.val=z.val.2 := by dsimp [level,i]; omega
    exact mem_iUnion.mpr ⟨i,(row i p).2 ⟨z.val.1,y ▸ z.property,y ▸ hz⟩⟩

theorem developed_closed_disk (c : Labels a b) (P : X a b → Cell) (lifted : ∀ x, project a b (P x)=x)
    (across : ∀ e : RegionEuler.Mesh.Omitted (keep c), P ((mesh a b).left e)-P ((mesh a b).right e)=delta e.val.2)
    (r : Region c)
    (fill : ∀ z d n, z∈centers c P r → advance d z n ∈centers c P r → ∀ i≤n, advance d z i ∈centers c P r) :
    ∃ F : C(PortalSquare.Square,Plane), IsEmbedding F ∧ range F=⋃ z : centers c P r, brick z.val := by
  obtain ⟨F,emb,rng,_⟩ := developed_disk_chart c P lifted across r fill
  exact ⟨F,emb,rng⟩

/-- Each face in the paper has an actual continuous closed-disk map from a
square. It covers the physical closure and is injective over every open-face
point. Its planar lift stays an embedding all the way to the boundary. -/
theorem physical_closed_disks (c : Labels a b) (hc : Proper c) (cop : IsCoprime a b) (pos : 0<nBranch c)
    (r : Region c) :
    ∃ (F : C(PortalSquare.Square,Plane)) (cap : C(PortalSquare.Square,Realization (lattice a b))),
      IsEmbedding F ∧ (∀ p, cap p=Q a b (F p)) ∧ range cap=closure (regionOpen c r) ∧
      ∀ p q, cap p∈regionOpen c r → cap p=cap q → p=q := by
  obtain ⟨P,hP,across,rows⟩ := row_convex c hc cop pos
  obtain ⟨f,emb,rng⟩ := developed_closed_disk c P hP across r (fun z d n h k => (rows r z d n h k).1)
  let F := (unbrick : C(Plane,Plane)).comp f
  let cap := (⟨Q a b,QuotientAddGroup.continuous_mk⟩ : C(Plane,Realization (lattice a b))).comp F
  have cover : range F=⋃ z : centers c P r, hex z.val := by
    ext x; constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨z,hz⟩ := mem_iUnion.mp (rng ▸ mem_range_self p)
      exact mem_iUnion.mpr ⟨z,(maps_brick _ _).2 hz⟩
    · intro h; obtain ⟨z,hz⟩ := mem_iUnion.mp h
      have hb := (maps_brick z.val (unbrick.symm x)).1 (by simpa using hz)
      obtain ⟨p,hp⟩ := (show unbrick.symm x∈range f from rng.symm ▸ mem_iUnion.mpr ⟨z,hb⟩)
      exact ⟨p,(congrArg unbrick hp).trans (unbrick.apply_symm_apply x)⟩
  have inner (p) : F p∈patch P := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp (cover ▸ mem_range_self p)
    exact mem_iUnion.mpr ⟨project a b z.val,z.property.1.symm ▸ hz⟩
  have embedded : IsEmbedding F := unbrick.isEmbedding.comp emb
  refine ⟨F,cap,embedded,fun _ => rfl,?_,?_⟩
  · rw [closure_face]; ext x; constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨z,hz⟩ := mem_iUnion.mp (cover ▸ mem_range_self p)
      exact mem_iUnion.mpr ⟨⟨project a b z.val,z.property.2⟩,placed z.val ▸ ⟨F p,hz,rfl⟩⟩
    · intro h; obtain ⟨⟨v,hv⟩,hit⟩ := mem_iUnion.mp h
      have atTile : tileImage v=Q a b '' hex (P v) := by simpa only [hP] using placed (a:=a) (b:=b) (P v)
      obtain ⟨w,hw,rfl⟩ := atTile ▸ hit
      have cen : P v∈centers c P r := by constructor <;> rw [hP]; exact hv
      obtain ⟨p,hp⟩ := (show w∈range F from cover.symm ▸ mem_iUnion.mpr ⟨⟨P v,cen⟩,hw⟩)
      exact ⟨p,congrArg (Q a b) hp⟩
  · rintro p q ⟨v,_,eq⟩ same
    have inU : cap p∉support c := eq ▸ v.property
    exact embedded.injective (congrArg Subtype.val (injective_off_support c P hP across
      (p:=⟨F p,inner p⟩) (q:=⟨F q,inner q⟩) inU same))

end
end Toroidal.ClosedPhysicalFaces
