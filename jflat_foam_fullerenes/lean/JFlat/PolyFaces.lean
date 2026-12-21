/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PolyZones
import JFlat.PLStrata

/-! All the pages and marked graphs can be cut simultaneously.
The bound on dimension is inherited from the original affine face
containing a sign class. -/

namespace JFlat.PL.Cuts
noncomputable section
open Set Topology
open Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
open scoped Classical
variable {H K : ListOfCuts} {S T : Set Space} {n : ℕ}

def Fits (H : ListOfCuts) (S : Set Space) (n : ℕ) :=
  ∀ x ∈ S, zone H x ⊆ S ∧ dim H x ≤ n

theorem Fits.finer (h : Fits H S n) (s : H ⊆ K) : Fits K S n := by
  intro x m
  have a : dir K x ≤ dir H x := fun _ b f e => b f (s e)
  exact ⟨(refine_zone s _).trans (h x m).1,(Submodule.finrank_mono a).trans (h x m).2⟩

theorem Fits.union (h : Fits H S n) (k : Fits K T n) : Fits (H ∪ K) (S ∪ T) n := by
  rintro x (b|b)
  · obtain ⟨i,j⟩ := h.finer (show H ⊆ H ∪ K from Finset.subset_union_left) x b
    exact ⟨i.trans subset_union_left,j⟩
  · obtain ⟨i,j⟩ := k.finer (show K ⊆ H ∪ K from Finset.subset_union_right) x b
    exact ⟨i.trans subset_union_right,j⟩

theorem rank_bound {x : Space} (d : Finset Space)
    (b : ∀ y ∈ zone H x, y-x ∈ Submodule.span ℝ (d : Set Space)) : dim H x ≤ d.card :=
  (Submodule.finrank_mono (subspace _ b)).trans (finrank_span_finset_le_card d)

theorem cut_pages (s : Polyhedral S) : ∃ H, Fits H S 2 := by
  induction s with
  | empty => exact ⟨∅,by simp [Fits]⟩
  | join _ _ p q =>
    obtain ⟨H,h⟩ := p
    obtain ⟨K,k⟩ := q
    exact ⟨_,h.union k⟩
  | page p v w b =>
    obtain ⟨H,u⟩ := identify (page p v w b)
    refine ⟨H,fun x j => ⟨u _ j,?_⟩⟩
    let d : Finset Space := {v,w}
    have l : d.card ≤ 2 := by
      by_cases t : v = w <;> simp [d,t]
    apply le_trans (rank_bound d ?_) l
    intro y i
    obtain ⟨a,c,_,_,_,rfl⟩ := u x j i
    obtain ⟨s,t,_,_,_,rfl⟩ := j
    let D := Submodule.span ℝ (d : Set Space)
    have h : v ∈ D := Submodule.subset_span (by simp [d])
    have k : w ∈ D := Submodule.subset_span (by simp [d])
    have e : affinePoint p v w a c - affinePoint p v w s t =
        (a-s) • v + (c-t) • w := by
      ext <;> simp [affinePoint] <;> ring
    rw [e]
    exact D.add_mem (D.smul_mem _ h) (D.smul_mem _ k)

theorem cut_line (a b : Space) : ∃ H, Fits H (Between a b) 1 := by
  have e : Between a b = face a (b-a) 0 false := by
    have u (s t : ℝ) : affinePoint a (b-a) 0 s t = Cone.ray a b s := by
      ext <;> simp [affinePoint,Cone.ray] <;> ring
    ext x
    constructor
    · rintro ⟨s,h,rfl⟩
      exact ⟨s,0,h,⟨le_rfl,zero_le_one⟩,by simp,u _ _⟩
    · rintro ⟨s,t,h,_,_,rfl⟩
      exact ⟨s,h,(u _ _).symm⟩
  have r : Region (Between a b) := by rw [e]; exact page _ _ _ _
  obtain ⟨H,u⟩ := identify r
  refine ⟨H,fun x j => ⟨u _ j,?_⟩⟩
  let d : Finset Space := {b-a}
  refine (rank_bound d ?_).trans (by simp [d])
  intro y i
  obtain ⟨s,_,rfl⟩ := u x j i
  obtain ⟨t,_,rfl⟩ := j
  have q : Cone.ray a b s - Cone.ray a b t = (s-t) • (b-a) := by
    ext <;> simp [Cone.ray] <;> ring
  rw [q]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [d]))

theorem cut_wires (g : Wires S) : ∃ H, Fits H S 1 := by
  induction g with
  | nil => exact ⟨∅,by simp [Fits]⟩
  | cons p _ ih =>
    obtain ⟨a,b,rfl⟩ := p
    obtain ⟨_,i⟩ := cut_line a b
    obtain ⟨_,j⟩ := ih
    exact ⟨_,i.union j⟩

theorem cut_points (f : S.Finite) : ∃ H, Fits H S 0 := by
  induction S, f using Set.Finite.induction_on with
  | empty => exact ⟨∅,by simp [Fits]⟩
  | @insert a T _ _ ih =>
    obtain ⟨H,h⟩ := cut_line a a
    have e : Between a a = {a} := by
      ext x
      constructor
      · rintro ⟨s,_,rfl⟩
        simp [Cone.ray,← add_smul]
      · intro m
        obtain rfl := mem_singleton_iff.mp m
        exact ⟨0,left_mem_Icc.mpr zero_le_one,by simp [Cone.ray]⟩
    rw [e] at h
    have u : Fits H {a} 0 := by
      intro x j
      have b := (h x j).1
      refine ⟨b,(rank_bound ∅ ?_).trans (by simp)⟩
      intro y i
      have v : y = x := (mem_singleton_iff.mp (b i)).trans (mem_singleton_iff.mp j).symm
      rw [v,sub_self]
      exact Submodule.zero_mem _
    obtain ⟨K,k⟩ := ih
    rw [← singleton_union]
    exact ⟨_,u.union k⟩

end
end JFlat.PL.Cuts
