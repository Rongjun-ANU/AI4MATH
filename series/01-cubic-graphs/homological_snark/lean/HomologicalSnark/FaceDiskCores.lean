import HomologicalSnark.EmbeddingFaces

/-! Approximating a graph neighbourhood by removing disks in its actual faces.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open Set Metric Topology

namespace HomologicalSnark.Singular.EmbeddingFaces

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- The radius is measured in the chosen coordinate plane for this face. -/
noncomputable def openCore (chart : ∀ t : Face A, region A t ≃ₜ Plane) (t : Face A) (n : ℕ) : Set X :=
  (fun p : Plane => ((chart t).symm p : X)) '' ball 0 ((n : ℝ) + 1)

/-- Inside any neighbourhood of the embedded graph there is a closed set
obtained by removing finitely many disjoint open round disks from the surface.
The collection of complementary faces is allowed to be infinite in this proof. -/
theorem finite_disk_cores [CompactSpace X] [LocallyConnectedSpace X]
    (closed : IsClosed A) (chart : ∀ t : Face A, region A t ≃ₜ Plane)
    {U : Set X} (op : IsOpen U) (inside : A ⊆ U) :
    ∃ (faces : Finset (Face A)) (n : ℕ),
      A ⊆ (⋃ t ∈ faces, openCore chart t n)ᶜ ∧
      (⋃ t ∈ faces, openCore chart t n)ᶜ ⊆ U ∧
      IsClosed (⋃ t ∈ faces, openCore chart t n)ᶜ ∧
      (∀ t u, t ≠ u → Disjoint (openCore chart t n) (openCore chart u n)) := by
  classical
  have within (t : Face A) (n : ℕ) : openCore chart t n ⊆ region A t := by
    rintro y ⟨p,_,rfl⟩
    exact ((chart t).symm p).property
  have opened (t : Face A) (n : ℕ) : IsOpen (openCore chart t n) :=
    ((region_open closed t).isOpenMap_subtype_val.comp (chart t).symm.isOpenMap) _ isOpen_ball
  let B (i : Face A × ℕ) := openCore chart i.1 i.2
  have cover : Uᶜ ⊆ ⋃ i, B i := by
    intro x hx
    have out : x ∈ Aᶜ := fun ha => hx (inside ha)
    rw [← regions_cover A] at out
    obtain ⟨t,ht⟩ := mem_iUnion.mp out
    let p := chart t ⟨x,ht⟩
    obtain ⟨n,hn⟩ := exists_nat_gt ‖p‖
    refine mem_iUnion.mpr ⟨(t,n),p,?_,congrArg Subtype.val ((chart t).symm_apply_apply _)⟩
    simpa using (show ‖p‖ < (n : ℝ) + 1 by linarith)
  obtain ⟨s,hs⟩ := op.isClosed_compl.isCompact.elim_finite_subcover B
    (fun i => opened i.1 i.2) cover
  let faces := s.image Prod.fst
  let n := s.sup Prod.snd
  refine ⟨faces,n,?_,?_,(isOpen_biUnion (fun t _ => opened t n)).isClosed_compl,?_⟩
  · intro x ha h
    obtain ⟨t,h⟩ := mem_iUnion.mp h
    obtain ⟨_,h⟩ := mem_iUnion.mp h
    exact region_subset t (within t n h) ha
  · intro x hx
    by_contra hU
    obtain ⟨i,h⟩ := mem_iUnion.mp (hs hU)
    obtain ⟨hi,p,hp,eq⟩ := mem_iUnion.mp h
    apply hx
    refine mem_iUnion.mpr ⟨i.1,mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hi,p,?_,eq⟩⟩
    have leN : i.2 ≤ n := Finset.le_sup (f := Prod.snd) hi
    exact ball_subset_ball (by exact_mod_cast Nat.succ_le_succ leN : (i.2 : ℝ) + 1 ≤ (n : ℝ) + 1) hp
  · intro t u ne
    exact (regions_disjoint ne).mono (within t n) (within u n)

end HomologicalSnark.Singular.EmbeddingFaces
