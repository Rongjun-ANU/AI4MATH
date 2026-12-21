/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellDrawingLift

/-! Following a strand through any finite family of old arcs.
The construction starts at a surviving vertex. At a suppressed
vertex there is exactly one way forward. The frontier of the
traversed arcs consists of at most the current exit. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open Exhaust Cells
open Terminal (Strand Ends)
open scoped Classical
variable {w v r : Web} {z : Patch} {R : Sketch} {D V W S T : Set Space}
  {x y u : Space} {i j k : ℕ} {l : List ℕ}

theorem ends_of_strand (s : Strand x y S) : x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  obtain ⟨f,_,inj,rfl,rfl,rfl⟩ := s
  have a : (-1:ℝ) ∈ Icc (-1) 1 := by norm_num
  have b : (1:ℝ) ∈ Icc (-1) 1 := by norm_num
  exact ⟨mem_image_of_mem f a,mem_image_of_mem f b,fun e =>
    (by norm_num : (-1:ℝ) ≠ 1) (inj a b e)⟩

def trace (E : ℕ → Set Space) (A : Set ℕ) : Set Space :=
  {p | ∃ i ∈ A, p ∈ E i}

structure Family (E : ℕ → Set Space) (A : Set ℕ) (V W : Set Space) : Prop where
  finite : A.Finite
  sub : W ⊆ V
  segment : ∀ i ∈ A, CellTree (E i) ∧ ∃ x ∈ V, ∃ y ∈ V, Strand x y (E i) ∧
    ∀ p ∈ E i, p ∈ V → p = x ∨ p = y
  cross : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → E i ∩ E j ⊆ V
  stop : ∀ i ∈ A, ∀ p ∈ E i, p ∈ V → (p ∈ W ↔ ∀ j ∈ A, p ∈ E j → i = j)
  degree : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, ∀ p ∈ E i, p ∈ E j → p ∈ E k →
    i = j ∨ i = k ∨ j = k
  connected : ∀ B ⊆ A, B.Nonempty →
    (∀ i ∈ B, ∀ j ∈ A, (E i ∩ E j).Nonempty → j ∈ B) → A ⊆ B

variable {E : ℕ → Set Space} {A B : Set ℕ}

theorem Family.start (d : Family E A V W) (m : i ∈ A) (p : x ∈ E i) (a : x ∈ V) :
    ∃ y ∈ V, Strand x y (E i) ∧ ∀ t ∈ E i, t ∈ V → t = x ∨ t = y := by
  obtain ⟨_,u,h,v,k,f,s⟩ := d.segment i m
  rcases s _ p a with rfl|rfl
  · exact ⟨v,k,f,s⟩
  · exact ⟨u,h,f.flip,fun t b c => (s t b c).symm⟩

structure Prefix (E : ℕ → Set Space) (A B : Set ℕ) (V W : Set Space)
    (x y : Space) : Prop where
  sub : B ⊆ A
  used : B.Nonempty
  tree : CellTree (trace E B)
  arc : Strand x y (trace E B)
  endMem : y ∈ V
  boundary : ∀ p ∈ trace E B, p ∈ W → p = x ∨ p = y
  exit : ∀ j ∈ A, j ∉ B → ∀ p ∈ E j, p ∈ trace E B → p = y
  tip : y ∈ W ∨ ∃ j ∈ A, j ∉ B ∧ y ∈ E j

theorem Family.beginAt (d : Family E A V W) (m : i ∈ A) (p : x ∈ E i) (a : x ∈ W) :
    ∃ y, Prefix E A {i} V W x y := by
  obtain ⟨y,b,f,h⟩ := d.start m p (d.sub a)
  have q : trace E {i} = E i := by ext; simp [trace]
  refine ⟨y, singleton_subset_iff.mpr m,singleton_nonempty _,q.symm ▸ (d.segment i m).1,
    q.symm ▸ f,b,?_,?_,?_⟩
  · rw [q]
    exact fun t g e => h t g (d.sub e)
  · rw [q]
    intro j n ne t u e
    have l : i ≠ j := fun r => ne (by simp [r])
    exact (h _ e (d.cross _ m _ n l ⟨e,u⟩)).resolve_left
      (fun r => l ((d.stop _ m _ p (d.sub a)).mp a _ n (r ▸ u)))
  · by_cases hy : y ∈ W
    · exact .inl hy
    have k := (d.stop _ m y (ends_of_strand f).2.1 b).not.mp hy
    push Not at k
    obtain ⟨j,n,u,e⟩ := k
    exact .inr ⟨j,n,fun r => e (Eq.symm (show j = i from r)),u⟩

theorem Family.advance (d : Family E A V W) (h : Prefix E A B V W x y)
    (m : j ∈ A) (n : j ∉ B) (e : y ∈ E j) :
    ∃ z, Prefix E A (insert j B) V W x z := by
  obtain ⟨z,b,g,t⟩ := d.start m e h.endMem
  obtain ⟨i,k,a⟩ := (show y ∈ trace E B from (ends_of_strand h.arc).2.1)
  have l : i ≠ j := by rintro rfl; contradiction
  have hy : y ∉ W := fun r => l ((d.stop _ (h.sub k) _ a h.endMem).mp r _ m e)
  have q : trace E (insert j B) = trace E B ∪ E j := by
    ext p
    simp only [trace,mem_ofPred_eq,mem_insert_iff,mem_union]
    grind
  have u : ∀ p ∈ trace E B, p ∈ E j → p = y :=
    fun p r s => h.exit j m n p s r
  have meet : trace E B ∩ E j = {y} :=
    Set.Subset.antisymm (fun _ f => u _ f.1 f.2)
      (singleton_subset_iff.mpr ⟨(ends_of_strand h.arc).2.1,e⟩)
  have az := ends_of_strand g
  have nz : z ∉ trace E B := fun r => az.2.2 (u _ r az.2.1).symm
  refine ⟨z,insert_subset m h.sub,insert_nonempty ..,?_,?_,b,?_,?_,?_⟩
  · rw [q]
    exact .weld h.tree (d.segment j m).1 (meet.symm ▸ Prescribed.point_tree y)
  · rw [q]; exact h.arc.chain g u
  · rw [q]
    rintro p (s|s) r
    · exact .inl ((h.boundary _ s r).resolve_right (fun o => hy (o ▸ r)))
    · exact .inr ((t _ s (d.sub r)).resolve_left (fun o => hy (o ▸ r)))
  · rw [q]
    intro o mo no p s v
    simp only [mem_insert_iff,not_or] at no
    have ne : p ≠ y := by
      rintro rfl
      have eq := (d.degree _ (h.sub k) _ m _ mo _ a e s).resolve_left l
      rcases eq with rfl|rfl
      · exact no.2 k
      · exact no.1 rfl
    rcases v with v|v
    · exact (ne (h.exit o mo no.2 p s v)).elim
    · exact (t _ v (d.cross _ mo _ m no.1 ⟨s,v⟩)).resolve_left ne
  · by_cases hz : z ∈ W
    · exact .inl hz
    have r := (d.stop _ m _ az.2.1 b).not.mp hz
    push Not at r
    obtain ⟨o,mo,s,ne⟩ := r
    refine .inr ⟨o,mo,?_,s⟩
    rintro r
    rcases mem_insert_iff.mp r with rfl|r'
    · exact ne rfl
    · exact nz ⟨o,r',s⟩

theorem Family.finish (d : Family E A V W) {B : Set ℕ} {y : Space} (h : Prefix E A B V W x y) :
    ∃ z ∈ W, CellTree (trace E A) ∧ Strand x z (trace E A) ∧
      ∀ p ∈ trace E A, p ∈ W → p = x ∨ p = z := by
  rcases h.tip with r|⟨j,m,n,e⟩
  · have q : A ⊆ B := by
      refine d.connected _ h.sub h.used ?_
      rintro i a j b ⟨p,s,t⟩
      by_contra no
      have f := h.exit j b no p t ⟨i,a,s⟩
      subst p
      exact no (((d.stop i (h.sub a) y s h.endMem).mp r j b t) ▸ a)
    rw [Set.Subset.antisymm q h.sub]
    exact ⟨y,r,h.tree,h.arc,h.boundary⟩
  · obtain ⟨z,f⟩ := d.advance h m n e
    exact d.finish f
termination_by (A \ B).ncard
decreasing_by
  refine Set.ncard_lt_ncard ?_ d.finite.sdiff
  exact ⟨sdiff_subset_sdiff Subset.rfl (subset_insert _ _),fun p =>
    (p (show j ∈ A \ B from ⟨m,n⟩)).2 (mem_insert _ _)⟩

theorem Family.join (d : Family E A V W) (a : x ∈ W) (b : x ∈ trace E A) :
    ∃ z ∈ W, CellTree (trace E A) ∧ Strand x z (trace E A) ∧
      ∀ p ∈ trace E A, p ∈ W → p = x ∨ p = z := by
  obtain ⟨i,m,p⟩ := b
  obtain ⟨_,h⟩ := d.beginAt m p a
  exact d.finish h

end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
