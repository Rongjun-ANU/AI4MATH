/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellPLDisk

/-! At a regular cut of the boundary, the remaining half-edge points
out of the disk. A line segment cannot lie in a finite contact set. -/

namespace JFlat.Disk.Unbounded.Shell.Joint.Splice
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.BallMap (size)
open PL.Cone (ray)
open Exhaust Cells
open scoped Classical

namespace Atlas
variable {S T D V M E : Set Space} {x y : Space}

open Directions (beam Pair Single)
open Filter

variable {X Y Z A B : Set Space} {u v : Space}

theorem finite_contact (h : (S ∩ T).Finite) (p : v ∈ coneAt S x) (q : v ∈ coneAt T x) :
    v = 0 := by
  obtain ⟨a,i,j⟩ := test.mp p
  obtain ⟨b,k,l⟩ := test.mp q
  have e : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  obtain ⟨c,f,g⟩ := short (e.eventually ((h.sdiff (t:={x})).isClosed.isOpen_compl.mem_nhds
    (show x ∉ (S ∩ T) \ {x} by simp)))
  let r := min a (min b c)
  have n : 0 < r := lt_min i (lt_min k f)
  have d : r ≤ b ∧ r ≤ c := le_min_iff.mp (min_le_right _ _)
  by_contra z
  exact g r ⟨n,d.2⟩ ⟨⟨j _ ⟨n,min_le_left _ _⟩,l _ ⟨n,d.1⟩⟩,by simp [n.ne',z]⟩

theorem contained (a : v ∈ coneAt Z x) (m : x ∈ Z) : beam v ⊆ coneAt Z x := by
  rintro _ ⟨t,h,rfl⟩
  rcases h.eq_or_lt with h|h
  · simpa [← h] using at_origin m
  exact (scale h).mpr a

theorem last_ray (m : x ∈ Z) (p : (Z ∩ D).Finite) (b : X ⊆ D) (a : Single X x)
    (i : ‖u‖ = 1) (j : ‖v‖ = 1) (n : u ≠ v)
    (e : coneAt Z x ∪ coneAt X x = beam u ∪ beam v) (h : u ∈ coneAt X x) :
    Ray (coneAt Z x) ∧ ¬ coneAt Z x ⊆ coneAt D x := by
  have g : v ∈ coneAt Z x :=
    (e.symm.subset (.inr (unit_mem v))).resolve_right
      (fun t => n (Ray.unique a _ _ i j h t))
  refine ⟨⟨v,j,Subset.antisymm ?_ (contained g m)⟩,fun k => ?_⟩
  · intro w t
    rcases e.subset (.inl t) with k|k
    · have r : beam u ⊆ coneAt D x := by
        obtain ⟨q,c,l⟩ := a
        rw [l] at h
        have y := Ray.unique (A := beam q) ⟨q,c,rfl⟩ _ _ i c h (unit_mem q)
        rw [y,← l]
        exact cone_mono x b
      exact ⟨0,le_rfl,by simp [finite_contact p t (r k)]⟩
    exact k
  have z := finite_contact p g (k g)
  simp [z] at j

theorem exterior_ray (m : x ∈ Z) (p : (Z ∩ D).Finite) (b : X ⊆ D)
    (a : Single X x) (c : Pair S x) (e : coneAt S x = coneAt Z x ∪ coneAt X x) :
    Ray (coneAt Z x) ∧ ¬ coneAt Z x ⊆ coneAt D x := by
  obtain ⟨u,v,i,j,n,t⟩ := c
  have k := e.symm.trans t
  obtain ⟨w,r,f⟩ := a
  have g : w ∈ coneAt X x := f.symm ▸ unit_mem w
  rcases k.subset (.inr g) with h|h
  · have z := Ray.unique (A := beam u) ⟨u,i,rfl⟩ _ _ r i h (unit_mem u)
    exact last_ray m p b ⟨w,r,f⟩ i j n k (z ▸ g)
  have z := Ray.unique (A := beam v) ⟨v,j,rfl⟩ _ _ r j h (unit_mem v)
  exact last_ray m p b ⟨w,r,f⟩ j i n.symm (k.trans (union_comm _ _)) (z ▸ g)

theorem splice {Q : Beam} (p : DiskLinks D (X ∪ Y)) (m : x ∈ D)
    (a : x ∈ X ∩ Y) (n : (X ∩ Y).Finite) (b : X ⊆ D)
    (d : PL.Polyhedral X) (y : PL.Polyhedral Y)
    (z : x ∈ Z) (ambient : OnSphere Z) (k : (Z ∩ D).Finite) (s : Single X x) (t : Single Y x)
    (r : Pair Q.outer x) (e : coneAt Q.outer x = coneAt Z x ∪ coneAt X x)
    (low : coneAt Q.inner x = coneAt Z x ∪ coneAt Y x) (f : Q.panel = D) :
    Nonempty (Rows x Q .splice) := by
  obtain ⟨h,g⟩ := exterior_ray z k b s r e
  have u : coneAt Y x ≠ coneAt X x := by
    obtain ⟨v,j,l⟩ := t
    intro c
    have w : v ∈ coneAt Y x := l.symm ▸ unit_mem v
    have q := finite_contact n (c ▸ w : v ∈ coneAt X x) w
    simp [q] at j
  obtain ⟨c⟩ := p.corner m (.inl a.1) t h s u
    ((union_comm _ _).trans (cone_union d y x).symm) (cone_mono _ (fun _ h => ambient _ h)) g
  refine ⟨c.f,c.back,c.cont,c.inv,c.radial,?_,?_,?_,?_⟩
  · intro v w
    apply c.left
    simp only [localRows,e,low,f,mem_union] at w ⊢
    tauto
  · rw [low,image_union,c.stem,c.first,← legs_append]; rfl
  · rw [f]; exact c.face
  rw [e,image_union,c.stem,c.last,← legs_append]; rfl

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
