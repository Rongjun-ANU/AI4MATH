/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellMount

/-! Simple polygonal arcs on the prescribed plane give embedded
strands and cell trees on the actual lift. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Prescribed
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy atLevel)
open PL.Cone (ray)
open Terminal (Strand)
open scoped Classical
variable {a b c : Plane} {A B : Set Plane} {k : ℝ} {x y : Space}

inductive Arc : Plane → Plane → Set Plane → Prop
  | line {a b : Plane} (ne : a ≠ b) : Arc a b (PL.interval a (b-a))
  | join {a b c : Plane} {A B : Set Plane} (left : Arc a b A) (right : Arc b c B)
      (meet : ∀ u ∈ A, u ∈ B → u = b) : Arc a c (A ∪ B)

theorem Arc.ends (h : Arc a b A) : a ∈ A ∧ b ∈ A := by
  induction h with
  | line h =>
    exact ⟨⟨0,by norm_num [PL.unit],by simp [PL.line]⟩,
      ⟨1,by norm_num [PL.unit],by ext <;> simp [PL.line]⟩⟩
  | join _ _ _ i j => exact ⟨.inl i.1,.inr j.2⟩

theorem FitsBox.inj (p : 0 < k) (d : FitsBox k A) : InjOn (put k) A := by
  intro u h v i e
  exact (position p (d u h)).symm.trans ((congrArg (fun z => large k (xy (lens.map z))) e).trans
    (position p (d v i)))

theorem put_segment (d : FitsBox k (PL.interval a (b-a))) :
    put k '' PL.interval a (b-a) = Between (put k a) (put k b) := by
  let q := fun p => atLevel (small k p) 0
  have v : PL.line a (b-a) 1 = b := by ext <;> simp [PL.line]
  have u : q '' PL.interval a (b-a) = Between (q a) (q b) := by
    have i := interval_wire k a (b-a)
    rw [v] at i
    exact i
  have m : ∀ x ∈ Between (q a) (q b), sq (xy x) := by
    rw [← u]
    rintro _ ⟨x,h,rfl⟩
    exact d _ h
  have j := mount_segment _ _ m
  rw [← u,image_image] at j
  exact j

theorem segment_strand (h : x ≠ y) : Strand x y (Between x y) := by
  let f := fun t : ℝ => ray x y ((t+1)/2)
  have e (t : ℝ) : f t = x + ((t+1)/2) • (y-x) := by
    ext <;> simp [f,ray] <;> ring
  refine ⟨f,by unfold f ray; fun_prop,?_,by norm_num [f,ray],by norm_num [f,ray],?_⟩
  · intro u _ v _ j
    rw [e,e,add_right_inj] at j
    have eq := smul_left_injective ℝ (sub_ne_zero.mpr h.symm) j
    linarith
  · ext z
    constructor
    · rintro ⟨u,⟨l,r⟩,rfl⟩
      exact ⟨(u+1)/2,⟨by linarith,by linarith⟩,rfl⟩
    · rintro ⟨u,⟨l,r⟩,rfl⟩
      exact ⟨2*u-1,⟨by linarith,by linarith⟩,
        by unfold f; rw [show (2*u-1+1)/2 = u by ring]⟩

theorem segment_tree (x y : Space) : CellTree (Between x y) := by
  have q : Between x y = PL.face x (y-x) 0 false := by
    have u (s t : ℝ) : PL.affinePoint x (y-x) 0 s t = ray x y s := by
      ext <;> simp [PL.affinePoint,ray] <;> ring
    ext z
    constructor
    · rintro ⟨s,h,rfl⟩
      exact ⟨s,0,h,⟨le_rfl,zero_le_one⟩,by simp,u _ _⟩
    · rintro ⟨s,t,h,_,_,rfl⟩
      exact ⟨s,h,(u _ _).symm⟩
  exact .block (q.symm ▸ page_block x (y-x) 0 false) ⟨_,0,by norm_num,rfl⟩

theorem point_tree (x : Space) : CellTree {x} := by
  have r : Between x x = {x} := by
    ext y
    constructor
    · rintro ⟨t,_,rfl⟩
      simp [ray,← add_smul]
    · intro h
      rw [mem_singleton_iff] at h
      exact ⟨0,by norm_num,by simp [ray,h]⟩
  rw [← r]
  exact segment_tree _ _

theorem Arc.lift (i : Arc a b A) (p : 0 < k) (d : FitsBox k A) :
    Strand (put k a) (put k b) (put k '' A) ∧ CellTree (put k '' A) := by
  induction i with
  | line ne =>
    have t := (Arc.line ne).ends
    rw [put_segment d]
    exact ⟨segment_strand (fun e => ne (d.inj p t.1 t.2 e)),segment_tree _ _⟩
  | @join a b c A B h j m i u =>
    obtain ⟨i₀,i₁⟩ := i (fun _ w => d _ (.inl w))
    obtain ⟨u₀,u₁⟩ := u (fun _ w => d _ (.inr w))
    have meet : ∀ z ∈ put k '' A, z ∈ put k '' B → z = put k b := by
      rintro _ ⟨v,g,rfl⟩ ⟨w,l,t⟩
      have e := d.inj p (.inr l) (.inl g) t
      exact congrArg _ (m _ g (e ▸ l))
    have e : (put k '' A) ∩ (put k '' B) = {put k b} :=
      Subset.antisymm (fun x s => mem_singleton_iff.mpr (meet x s.1 s.2))
        (singleton_subset_iff.mpr ⟨mem_image_of_mem _ h.ends.2,mem_image_of_mem _ j.ends.1⟩)
    rw [image_union]
    exact ⟨i₀.chain u₀ meet,.weld i₁ u₁ (by rw [e]; exact point_tree _)⟩

/-- Reparametrize a strand on the unit interval. Its only marked
vertices are its ends. -/
theorem trace_interval {S V : Set Space} (i : Strand x y S) (l : x ∈ V) (r : y ∈ V)
    (m : ∀ z ∈ S, z ∈ V → z = x ∨ z = y) :
    ∃ f : ℝ → Space, ContinuousOn f (Icc 0 1) ∧
      f '' Icc 0 1 = S ∧ f '' Ioo 0 1 = S \ V := by
  obtain ⟨f,g,j,q,u,h⟩ := i
  refine ⟨fun v => f (2*v-1),(g.comp (by fun_prop : Continuous (fun v : ℝ => 2*v-1))).continuousOn,
    ?_,?_⟩
  · rw [← h]
    ext z
    constructor
    · rintro ⟨t,⟨a,b⟩,rfl⟩
      exact ⟨_,⟨by linarith,by linarith⟩,rfl⟩
    · rintro ⟨t,⟨a,b⟩,rfl⟩
      exact ⟨(t+1)/2,⟨by linarith,by linarith⟩,congrArg f (show 2*((t+1)/2)-1 = t by ring)⟩
  · ext z
    constructor
    · rintro ⟨t,⟨a,b⟩,rfl⟩
      have n : 2*t-1 ∈ Icc (-1:ℝ) 1 := ⟨by linarith,by linarith⟩
      have k : f (2*t-1) ∈ S := h ▸ mem_image_of_mem f n
      refine ⟨k,fun v => ?_⟩
      rcases m _ k v with e|e
      · have := j n (by norm_num : (-1:ℝ) ∈ Icc (-1) 1) (e.trans q.symm)
        linarith
      · have := j n (by norm_num : (1:ℝ) ∈ Icc (-1) 1) (e.trans u.symm)
        linarith
    · rintro ⟨k,d⟩
      rw [← h] at k
      obtain ⟨t,⟨a,b⟩,rfl⟩ := k
      have t₀ : t ≠ -1 := fun e => d (by rw [e,q]; exact l)
      have t₁ : t ≠ 1 := fun e => d (by rw [e,u]; exact r)
      exact ⟨(t+1)/2,⟨by linarith [lt_of_le_of_ne a t₀.symm],
        by linarith [lt_of_le_of_ne b t₁]⟩,congrArg f (show 2*((t+1)/2)-1 = t by ring)⟩

end
end JFlat.Disk.Unbounded.Shell.Joint.Prescribed
