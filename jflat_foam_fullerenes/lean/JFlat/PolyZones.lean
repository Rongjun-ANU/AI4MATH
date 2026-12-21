/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PolyTests
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The direction space of a sign class is the common kernel of its
vanishing tests. A point on the relative boundary acquires at least
one independent equation. -/

namespace JFlat.PL.Cuts
noncomputable section
open Set Topology Filter
open scoped Classical

abbrev ListOfCuts := Finset (Test Space)
variable {H K : ListOfCuts} {x y z : Space} {S T : Set Space}

def signs (H : ListOfCuts) (x : Space) (f : ↥H) : Bool × Bool :=
  (decide (f.val x < 0),decide (0 < f.val x))

def zone (H : ListOfCuts) (x : Space) := {y | signs H y = signs H x}

theorem center (H : ListOfCuts) (x : Space) : x ∈ zone H x := rfl
theorem same (a : y ∈ zone H x) : zone H y = zone H x := by
  change signs H y = signs H x at a
  unfold zone
  rw [a]

theorem in_zone : y ∈ zone H x ↔ ∀ f ∈ H,
    (f y < 0 ↔ f x < 0) ∧ (0 < f y ↔ 0 < f x) := by
  change signs H y = signs H x ↔ _
  simp [funext_iff,signs,Subtype.forall,decide_eq_decide]

theorem refine_zone (p : H ⊆ K) (x : Space) : zone K x ⊆ zone H x :=
  fun _ b => in_zone.mpr fun f m => in_zone.mp b f (p m)

theorem zero_on (a : y ∈ zone H x) (f : Test Space) (b : f ∈ H) (q : f x = 0) :
    f y = 0 := by
  obtain ⟨i,j⟩ := in_zone.mp a f b
  exact le_antisymm (le_of_not_gt (fun k => (ne_of_gt (j.mp k)) q))
    (le_of_not_gt (fun k => (ne_of_lt (i.mp k)) q))

def dir (H : ListOfCuts) (x : Space) : Submodule ℝ Space where
  carrier := {u | ∀ f ∈ H, f x = 0 → f.linear u = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v a b f h e
    rw [map_add,a f h e,b f h e,add_zero]
  smul_mem' := by
    intro c u a f h e
    rw [map_smul,a f h e,smul_zero]

def dim (H : ListOfCuts) (x : Space) := Module.finrank ℝ (dir H x)

theorem delta (f : Test Space) (v w : Space) : f.linear (v-w) = f v - f w :=
  f.linear_apply_vsub v w

theorem translate (f : Test Space) (v w : Space) : f (v+w) = f.linear v + f w :=
  f.map_vadd w v

theorem difference (a : y ∈ zone H x) : y-x ∈ dir H x := by
  intro f b e
  rw [delta,zero_on a f b e,e,sub_zero]

theorem dir_eq (a : y ∈ zone H x) : dir H y = dir H x := by
  have h : x ∈ zone H y := by rw [same a]; exact center _ _
  exact le_antisymm (fun _ b f n e => b f n (zero_on a f n e))
    (fun _ b f n e => b f n (zero_on h f n e))

theorem weak (a : y ∈ closure (zone H x)) (f : Test Space) (b : f ∈ H) :
    (f x ≤ 0 → f y ≤ 0) ∧ (0 ≤ f x → 0 ≤ f y) := by
  refine ⟨fun e => ?_,fun e => ?_⟩
  · exact closure_minimal (t := {u | f u ≤ 0}) (fun _ h =>
      le_of_not_gt fun k => (not_lt_of_ge e) ((in_zone.mp h f b).2.mp k))
      (isClosed_le f.continuous_of_finiteDimensional continuous_const) a
  · exact closure_minimal (t := {u | 0 ≤ f u}) (fun _ h =>
      le_of_not_gt fun k => (not_lt_of_ge e) ((in_zone.mp h f b).1.mp k))
      (isClosed_le continuous_const f.continuous_of_finiteDimensional) a

theorem drop (a : y ∈ closure (zone H x)) (k : y ∉ zone H x) :
    dim H y < dim H x := by
  have e (f : Test Space) (b : f ∈ H) (j : f x = 0) : f y = 0 :=
    le_antisymm ((weak a f b).1 j.le) ((weak a f b).2 j.ge)
  have r : x-y ∈ dir H x := by
    intro f b j
    rw [delta,e f b j,j,sub_zero]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (fun _ t f b j => t f b (e f b j)) ?_
  intro q
  apply k
  apply in_zone.mpr
  intro f b
  have u : f y = 0 → f x = 0 := by
    intro j
    have h := q r f b j
    rwa [delta,j,sub_zero] at h
  obtain ⟨v,w⟩ := weak a f b
  constructor <;> constructor <;> intro h
  · exact lt_of_not_ge fun n => h.not_ge (w n)
  · exact lt_of_le_of_ne (v h.le) fun j => h.ne (u j)
  · exact lt_of_not_ge fun n => h.not_ge (v n)
  · exact lt_of_le_of_ne (w h.le) fun j => h.ne (u j.symm).symm

theorem open_zone {A : Type} [TopologicalSpace A] {g : A → Space}
    (c : Continuous g) (m : ∀ u, g u - x ∈ dir H x) : IsOpen (g ⁻¹' zone H x) := by
  let T := fun f : Test Space =>
    {u | (f (g u) < 0 ↔ f x < 0) ∧ (0 < f (g u) ↔ 0 < f x)}
  have e : g ⁻¹' zone H x = ⋂ f ∈ H, T f := by
    ext u
    simp only [mem_preimage,in_zone,mem_iInter,T,mem_ofPred_eq]
  rw [e]
  apply isOpen_biInter_finset
  intro f b
  have h := f.continuous_of_finiteDimensional.comp c
  rcases lt_trichotomy (f x) 0 with l|l|l
  · have r : T f = {u | f (g u) < 0} := by
      ext u
      simp only [T,mem_ofPred_eq]
      exact ⟨fun k => k.1.mpr l,fun i => ⟨iff_of_true i l,iff_of_false i.not_gt l.not_gt⟩⟩
    rw [r]
    exact isOpen_lt h continuous_const
  · have r : T f = univ := by
      apply eq_univ_of_forall
      intro u
      have j := m u f b l
      rw [delta,sub_eq_zero] at j
      simp [T,j]
    rw [r]
    exact isOpen_univ
  · have r : T f = {u | 0 < f (g u)} := by
      ext u
      simp only [T,mem_ofPred_eq]
      exact ⟨fun k => k.2.mpr l,fun i => ⟨iff_of_false i.not_gt l.not_gt,iff_of_true i l⟩⟩
    rw [r]
    exact isOpen_lt continuous_const h

/-- Every direction occurs in the class after multiplication by a
positive scalar. In particular a class in one page has rank at most two. -/
theorem subspace (D : Submodule ℝ Space)
    (a : ∀ y ∈ zone H x, y-x ∈ D) : dir H x ≤ D := by
  intro v h
  let g : ℝ → Space := fun u => u • v + x
  have o : IsOpen (g ⁻¹' zone H x) := open_zone (by unfold g; fun_prop)
    (fun u => by simpa [g] using (dir H x).smul_mem u h)
  have j : (0:ℝ) ∈ g ⁻¹' zone H x := by simpa [g] using center H x
  have near : ∀ᶠ u in nhdsWithin (0:ℝ) (Ioi 0), g u ∈ zone H x :=
    mem_nhdsWithin_of_mem_nhds (o.mem_nhds j)
  obtain ⟨u,m,b⟩ := (near.and self_mem_nhdsWithin).exists
  have t : u • v ∈ D := by simpa [g] using a _ m
  have n : u ≠ 0 := ne_of_gt b
  simpa [smul_smul,n] using D.smul_mem u⁻¹ t

theorem identify (a : Region S) : ∃ H, ∀ x ∈ S, zone H x ⊆ S := by
  induction a with
  | empty => exact ⟨∅,by simp⟩
  | piece H =>
    refine ⟨H,fun x b y m f u => ?_⟩
    exact le_of_not_gt fun h => (not_lt_of_ge (b f u)) ((in_zone.mp m f u).1.mp h)
  | join _ _ i j =>
    obtain ⟨H,p⟩ := i
    obtain ⟨K,q⟩ := j
    refine ⟨H ∪ K,?_⟩
    rintro x (m|m)
    · exact (refine_zone Finset.subset_union_left _).trans
        ((p x m).trans subset_union_left)
    · exact (refine_zone Finset.subset_union_right _).trans
        ((q x m).trans subset_union_right)

end
end JFlat.PL.Cuts
