import Toroidal.HexagonWalls

namespace Toroidal.MarkedGluing
open Dir FlatHexagons TorusCover EmbeddedHoneycomb HexagonWalls Topology Set
noncomputable section

abbrev Hex := {p : Plane // gauge p≤1}
abbrev Parameter (K : AddSubgroup Grid) := (Grid ⧸ K) × Hex
def wall {K : AddSubgroup Grid} (z : Parameter K) : Prop := gauge z.2.val=1
def place (K : AddSubgroup Grid) (p : Parameter K) : Realization K :=
  cellOrigin K p.1+QuotientAddGroup.mk' _ p.2.val

private theorem compact_hex : IsCompact {p : Plane | gauge p≤1} := by
  have cont : Continuous gauge := by unfold gauge; fun_prop
  apply (isCompact_Icc (a:=((-2:ℝ),(-2:ℝ))) (b:=((2:ℝ),(2:ℝ)))).of_isClosed_subset (isClosed_le cont continuous_const)
  intro p hp
  simp only [gauge,mem_ofPred_eq,max_le_iff,abs_le] at hp
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem placed (K : AddSubgroup Grid) (z : Grid) (p : Hex) :
    place K (QuotientAddGroup.mk' K z,p) = QuotientAddGroup.mk' _ (integerGrid z+p.val) := by
  rw [map_add]; rfl

theorem onto (K : AddSubgroup Grid) : Function.Surjective (place K) := by
  intro y
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨z,hz⟩ := tiles_cover u
  exact ⟨(QuotientAddGroup.mk' _ z,⟨u-integerGrid z,hz⟩),by rw [placed,add_sub_cancel]⟩

theorem on_drawing (K : AddSubgroup Grid) (p : Parameter K) (h : wall p) : place K p ∈ drawing K := by
  obtain ⟨x,t⟩ := p
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [placed,on_wall]
  exact ⟨z,by simpa only [add_sub_cancel_left] using (show gauge t.val=1 from h)⟩

/-- Every identification involving an interior point of a parameter hexagon is trivial. -/
theorem interior_unique (K : AddSubgroup Grid) (p q : Parameter K) (inter : ¬wall p)
    (eq : place K p=place K q) : p=q := by
  obtain ⟨x,u⟩ := p; obtain ⟨y,v⟩ := q
  obtain ⟨i,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨j,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  rw [placed,placed] at eq
  let Q := QuotientAddGroup.mk' (K.map integerGrid)
  have mem : (integerGrid i+u.val)-(integerGrid j+v.val) ∈ K.map integerGrid :=
    (QuotientAddGroup.eq_zero_iff _).1 (show Q (_-_) = 0 by rw [map_sub,eq,sub_self])
  obtain ⟨k,hk,he⟩ := mem
  have grid : u.val-v.val=integerGrid (k+j-i) := by rw [map_sub,map_add,he]; abel
  have zero := separated ⟨u.val,lt_of_le_of_ne u.property inter⟩ v.val v.property _ grid
  rw [zero,map_zero] at grid
  have ij : i-j=k := by rw [sub_eq_zero] at zero; rw [← zero]; abel
  apply Prod.ext
  · apply sub_eq_zero.mp; rw [← map_sub,ij]; exact (QuotientAddGroup.eq_zero_iff _).2 hk
  · exact Subtype.ext (sub_eq_zero.mp grid)

private theorem quotient_place (K : AddSubgroup Grid) [Finite (Grid ⧸ K)] : IsQuotientMap (place K) := by
  let : CompactSpace Hex := isCompact_iff_compactSpace.mp compact_hex
  let : T1Space (Realization K) := QuotientAddGroup.t1Space_iff.mpr (grid_embedding.isClosedMap _ (isClosed_discrete _))
  have cont : Continuous (place K) := (continuous_of_discreteTopology (f:=cellOrigin K)).comp continuous_fst |>.add
    (QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.comp continuous_snd))
  exact cont.isClosedMap.isQuotientMap cont (onto K)

/-- Local characteristic maps suffice to recover the marked homeomorphism.
Only boundary-to-boundary collisions have to be compared. This includes the
two appearances of an edge on the boundary of the one-face theta map. -/
theorem glue {K : AddSubgroup Grid} [Finite (Grid ⧸ K)] {X : Type*} [TopologicalSpace X] [T2Space X]
    (cap : Parameter K → X) (cont : Continuous cap) (sur : Function.Surjective cap)
    (inter : ∀ p q, ¬wall p → cap p=cap q → p=q)
    (seams : ∀ p q, wall p → wall q → (cap p=cap q ↔ place K p=place K q)) :
    ∃ h : X ≃ₜ Realization K, ∀ p, h (cap p)=place K p := by
  classical
  let : CompactSpace Hex := isCompact_iff_compactSpace.mp compact_hex
  have qc := cont.isClosedMap.isQuotientMap cont sur
  have eqs (p q : Parameter K) : cap p=cap q ↔ place K p=place K q := by
    by_cases hp : wall p
    · by_cases hq : wall q
      · exact seams p q hp hq
      · exact ⟨fun h => congrArg (place K) (inter q p hq h.symm).symm,
          fun h => congrArg cap (interior_unique K q p hq h.symm).symm⟩
    · exact ⟨fun h => congrArg (place K) (inter p q hp h),fun h => congrArg cap (interior_unique K p q hp h)⟩
  let f (x : X) := place K (sur x).choose
  let g (y : Realization K) := cap ((onto K y).choose)
  have fp (p) : f (cap p)=place K p := (eqs _ _).1 (sur _).choose_spec
  have gp (p) : g (place K p)=cap p := (eqs _ _).2 (onto K _).choose_spec
  refine ⟨⟨⟨f,g,fun x => ?_,fun y => ?_⟩,?_,?_⟩,fp⟩
  · obtain ⟨p,rfl⟩ := sur x; rw [fp,gp]
  · obtain ⟨p,rfl⟩ := onto K y; rw [gp,fp]
  · apply qc.continuous_iff.mpr; rw [show f ∘ cap = place K from funext fp]; exact (quotient_place K).continuous
  · apply (quotient_place K).continuous_iff.mpr; rw [show g ∘ place K = cap from funext gp]; exact cont

/-- On the actual torus the face maps need only agree on the colored boundary
data and named vertices. The global witness and its topological covering are constructed. -/
theorem marked_cover {a b : ℤ} [Finite (TorusCell a b)] (c : Labels a b) (hc : Proper c)
    (K : AddSubgroup Grid) [Finite (Grid ⧸ K)] (chart : Grid ⧸ K ≃ Rays.BranchOn c false)
    (cap : Parameter K → Realization (lattice a b)) (cont : Continuous cap) (sur : Function.Surjective cap)
    (inter : ∀ p q, ¬wall p → cap p=cap q → p=q)
    (seams : ∀ p q, wall p → wall q → (cap p=cap q ↔ place K p=place K q))
    (colors : ∀ p d, cap p ∈ changed c d ↔ place K p ∈ modelColor K d)
    (sources : ∀ x, ∃ p, cap p=point (chart x).val ∧ place K p=cellOrigin K x+QuotientAddGroup.mk' _ standardA)
    (sinks : ∀ x, ∃ p, cap p=point ((Rays.opposite c hc flat) (chart x)).val ∧
      place K p=cellOrigin K x+QuotientAddGroup.mk' _ standardB) :
    ∃ g : Realization (lattice a b) ≃ₜ Realization K, Realizes c hc K chart g ∧
      IsCoveringMap ((projection integerGrid K) ∘ g) := by
  let : T1Space (Realization (lattice a b)) := QuotientAddGroup.t1Space_iff.mpr
    (grid_embedding.isClosedMap _ (isClosed_discrete _))
  obtain ⟨g,h⟩ := glue cap cont sur inter seams
  refine ⟨g,⟨fun d => ?_,fun x => ?_⟩,transport_cover K g⟩
  · ext y; constructor
    · rintro ⟨z,hz,rfl⟩; obtain ⟨p,rfl⟩ := sur z
      rw [h]; exact (colors p d).1 hz
    · intro hy; obtain ⟨p,rfl⟩ := onto K y; exact ⟨cap p,(colors p d).2 hy,h p⟩
  · obtain ⟨p,ha,pa⟩ := sources x; obtain ⟨q,hb,pb⟩ := sinks x
    rw [← ha,← hb,h,h]; exact ⟨pa,pb⟩

/-- The one-face theta torus identifies distinct corners of its parameter
hexagon. A closed face embedded in the quotient cannot be used as its cap. -/
theorem theta_boundary_identification :
    ∃ p q : Parameter (⊤ : AddSubgroup Grid), wall p ∧ wall q ∧ p≠q ∧
      place ⊤ p=place ⊤ q := by
  let u : Hex := ⟨(-1/3,-1/3),by norm_num [gauge]⟩
  let v : Hex := ⟨(2/3,-1/3),by norm_num [gauge]⟩
  let Q := QuotientAddGroup.mk' ((⊤ : AddSubgroup Grid).map integerGrid)
  refine ⟨(0,u),(0,v),by norm_num [wall,u,gauge],by norm_num [wall,v,gauge],?_,?_⟩
  · intro eq
    have X := congrArg (fun z : Parameter (⊤ : AddSubgroup Grid) => z.2.val.1) eq
    norm_num [u,v] at X
  · change _+Q u.val=_+Q v.val
    congr 1
    apply sub_eq_zero.mp
    rw [←map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact ⟨(-1,0),trivial,by ext <;> norm_num [integerGrid,u,v]⟩

end
end Toroidal.MarkedGluing
