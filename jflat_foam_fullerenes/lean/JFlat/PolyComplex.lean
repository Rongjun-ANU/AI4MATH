/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PolyBalls
import JFlat.PolyFaces

/-! A finite CW structure on a compact set cut out by affine tests.
The same characteristic maps work on all indicated subcomplexes. -/

namespace JFlat.PL.Cuts
noncomputable section
open Set Topology Filter Metric
open scoped Classical

variable {H : ListOfCuts} {S T : Set Space} {n m : ℕ}

abbrev Index (H : ListOfCuts) (S : Set Space) (n : ℕ) :=
  {r : ↥H → Bool × Bool // ∃ x ∈ S, signs H x = r ∧ dim H x = n}

def whichCell (H : ListOfCuts) {x : Space} (a : x ∈ S) : Index H S (dim H x) :=
  ⟨signs H x,x,a,rfl,rfl⟩

namespace Index
variable (i : Index H S n)

def point : Space := i.property.choose
theorem contains : i.point ∈ S := i.property.choose_spec.1
theorem code : signs H i.point = i.val := i.property.choose_spec.2.1
theorem degree : dim H i.point = n := i.property.choose_spec.2.2

theorem located {x : Space} (a : x ∈ S) (H : ListOfCuts) :
    x ∈ zone H (whichCell H a).point := (code (whichCell H a)).symm

theorem unique {i : Index H S n} {j : Index H S m}
    {x : Space} (a : x ∈ zone H i.point) (b : x ∈ zone H j.point) :
    (⟨n,i⟩ : Σ r, Index H S r) = ⟨m,j⟩ := by
  have e : n = m := by
    rw [← i.degree,← j.degree,dim,dim,← dir_eq a,← dir_eq b]
  subst m
  have q : i = j := by
    apply Subtype.ext
    rw [← i.code,← j.code]
    exact (show signs H x = signs H i.point from a).symm.trans b
  rw [q]

end Index

structure Layout (H : ListOfCuts) (S : Set Space) : Prop where
  compact : IsCompact S
  cells : Fits H S 2

namespace Layout
variable (u : Layout H S)

include u in
theorem limit (i : Index H S n) : n ≤ 2 :=
  i.degree ▸ (u.cells _ i.contains).2

include u in
theorem ends : ∀ᶠ n in atTop, IsEmpty (Index H S n) := by
  filter_upwards [eventually_gt_atTop 2] with n h
  exact ⟨fun i => h.not_ge (u.limit i)⟩

include u in
theorem available (i : Index H S n) : Nonempty (Chart n (zone H i.point)) :=
  chart i.degree u.compact (u.cells _ i.contains).1

def get (u : Layout H S) (i : Index H S n) := (u.available i).some

theorem separate :
    (univ : Set (Σ n, Index H S n)).PairwiseDisjoint
      (fun i => (u.get i.2).map '' ball 0 1) := by
  rintro ⟨n,i⟩ _ ⟨m,j⟩ _ ne
  change Disjoint ((u.get i).map '' ball 0 1) ((u.get j).map '' ball 0 1)
  rw [(u.get i).opens,(u.get j).opens,Set.disjoint_left]
  exact fun _ a b => ne (Index.unique a b)

theorem attaches (n : ℕ) (i : Index H S n) :
    MapsTo (u.get i).map (sphere 0 1)
      (⋃ (m < n) (j : Index H S m), (u.get j).map '' closedBall 0 1) := by
  intro v b
  obtain ⟨a,k⟩ := (u.get i).rim b
  have j := closure_minimal (u.cells _ i.contains).1 u.compact.isClosed a
  have l := (drop a k).trans_eq i.degree
  refine mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨whichCell H j,?_⟩⟩⟩
  rw [(u.get _).closes]
  exact subset_closure (Index.located _ _)

theorem cover : (⋃ n, ⋃ i : Index H S n, (u.get i).map '' closedBall 0 1) = S := by
  apply Subset.antisymm
  · refine iUnion_subset fun n => iUnion_subset fun i => ?_
    rw [(u.get _).closes]
    exact closure_minimal (u.cells _ i.contains).1 u.compact.isClosed
  · intro x h
    refine mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨whichCell H h,?_⟩⟩
    rw [(u.get _).closes]
    exact subset_closure (Index.located _ _)

@[instance_reducible] def complex (u : Layout H S) : CWComplex S :=
  CWComplex.mkFinite S (Index H S) (fun _ i => (u.get i).map)
    u.ends (fun _ => inferInstance) (fun _ i => (u.get i).source)
    (fun _ i => (u.get i).embed.continuous.continuousOn)
    (fun _ i => (u.get i).inverse) u.separate u.attaches u.cover

end Layout

/-- All cells attach by embeddings and none has dimension above two. -/
def Regular (S : Set Space) [CWComplex S] :=
  RelCWComplex.Finite S ∧ ∀ n (i : RelCWComplex.cell S n), n ≤ 2 ∧
    IsClosedEmbedding (RelCWComplex.map (C := S) n i)

/-- The subcomplex uses the very same cells as the ambient space. -/
def Part (S : Set Space) [CWComplex S] (T : Set Space) (m : ℕ) :=
  ∃ E : CWComplex.Subcomplex S, (E : Set Space) = T ∧
    ∀ n, (E.I n).Nonempty → n ≤ m

namespace Layout
variable (u : Layout H S)

theorem regular : letI := u.complex; Regular S := by
  let _ := u.complex
  refine ⟨?_,fun _ i => ⟨u.limit i,(u.get i).embed⟩⟩
  exact { eventually_isEmpty_cell := u.ends
          finite_cell := fun n => inferInstanceAs (Finite (Index H S n)) }

theorem part (sub : T ⊆ S) (closed : IsClosed T) (fit : Fits H T m) :
    letI := u.complex; Part S T m := by
  let _ := u.complex
  let I := fun n => {i : Index H S n | i.point ∈ T}
  have p : (∅ : Set Space) ∪ ⋃ (n : ℕ) (j : ↥(I n)), (u.get j.val).map '' ball 0 1 = T := by
    rw [empty_union]
    apply Subset.antisymm
    · refine iUnion_subset fun n => iUnion_subset fun j => ?_
      rw [(u.get _).opens]
      exact (fit _ j.property).1
    · intro x a
      let i := whichCell H (sub a)
      have w : x ∈ zone H i.point := Index.located _ _
      have l : i.point ∈ zone H x := by rw [same w]; exact center _ _
      have e : i ∈ I _ := (fit x a).1 l
      refine mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨⟨i,e⟩,?_⟩⟩
      exact (u.get i).opens.symm ▸ w
  refine ⟨⟨T,I,closed,p⟩,rfl,?_⟩
  change ∀ n, (I n).Nonempty → n ≤ m
  rintro n ⟨i,h⟩
  exact i.degree ▸ (fit _ h).2

end Layout
end
end JFlat.PL.Cuts
