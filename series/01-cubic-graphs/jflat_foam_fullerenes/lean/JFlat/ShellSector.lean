/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellUnitLink

/-! Recover sectors from intervals on the unit link.
All corner and strip coordinates come from the same construction. -/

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

variable {L : Loop} {i j : ℕ} {A B C F : Set Space}

theorem cone_pair : cone (S ∪ T) = cone S ∪ cone T := by
  ext v
  simp only [cone,mem_ofPred_eq,mem_union]
  grind

theorem cone_point (i : ℕ) : cone {spoke i} = legs [i] := by
  ext v
  simp [cone,legs]

theorem cone_side (i j : ℕ) : cone (side i j) = angles [(i,j)] := by
  ext x
  constructor
  · rintro ⟨_,⟨u,⟨a,b⟩,rfl⟩,t,h,rfl⟩
    exact ⟨_,List.mem_singleton_self _,_,_,mul_nonneg h (sub_nonneg.mpr b),
      mul_nonneg h a,by simp [ray,smul_add,smul_smul]⟩
  rintro ⟨e,m,t,b,a,d,rfl⟩
  cases List.mem_singleton.mp m
  rcases (add_nonneg a d).eq_or_lt with h|h
  · exact ⟨_,⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩,0,le_rfl,by
      simp [show t = 0 by linarith,show b = 0 by linarith]⟩
  refine ⟨_,⟨b/(t+b),⟨div_nonneg d h.le,(div_le_one h).mpr (by linarith)⟩,rfl⟩,
    t+b,h.le,?_⟩
  rw [ray,smul_add,smul_smul,smul_smul,mul_sub,mul_one,mul_div_cancel₀ _ h.ne',
    add_sub_cancel_right]

theorem angles_join (g h : Spherical.Germ.Graph) :
    angles (g ++ h) = angles g ∪ angles h := by
  ext v
  simp only [angles,List.mem_append,mem_union,mem_ofPred_eq]
  grind

theorem ab : side 0 1 ⊆ cycle := fun _ m => .inl (.inl m)
theorem bc : side 1 2 ⊆ cycle := fun _ m => .inl (.inr m)
theorem ca : side 2 0 ⊆ cycle := fun _ m => .inr m

theorem base (h : side i j ⊆ cycle) : {spoke i} ⊆ cycle :=
  singleton_subset_iff.mpr (h ⟨0,⟨le_rfl,zero_le_one⟩,by simp [ray]⟩)

def Loop.point (L : Loop) (i : ℕ) := L.span {spoke i}
def Loop.arc (L : Loop) (i j : ℕ) := L.span (side i j)
def Loop.circle (L : Loop) := L.span cycle

/-- Only the intersection with the unit sphere has to be identified
at a point of a polygon or disk. -/
theorem from_unit (m : x ∈ S) (n : D.Nonempty)
    (e : {v | size v = 1} ∩ coneAt S x = L.map '' D) :
    coneAt S x = L.span D := by
  unfold Loop.span
  have q := n.image L.map
  rw [← e] at q ⊢
  ext v
  constructor
  · intro u
    by_cases h : v = 0
    · obtain ⟨y,a⟩ := q
      exact ⟨y,a,0,le_rfl,by simp [h]⟩
    have k := Spherical.Fixed.Solid.size_pos h
    exact ⟨_,⟨(Spherical.Fixed.Solid.size_scale _ (inv_pos.mpr k).le).trans
      (inv_mul_cancel₀ k.ne'),(scale (inv_pos.mpr k)).mpr u⟩,
      size v,k.le,(smul_inv_smul₀ k.ne' v).symm⟩
  rintro ⟨y,⟨_,u⟩,t,h,rfl⟩
  rcases h.eq_or_lt with h|h
  · simpa [← h] using at_origin m
  exact (scale h).mpr u

namespace Coordinates
variable (c : Coordinates L)
def Matches (c : Coordinates L) (A B : Set Space) :=
  (∀ v ∈ A, c.g (c.f v) = v) ∧ c.f '' A = B

theorem on_link (h : S ⊆ cycle) : c.Matches (L.span S) (cone S) :=
  ⟨fun _ m => c.fix h m,c.image h⟩

theorem point (h : side i j ⊆ cycle) : c.Matches (L.point i) (legs [i]) := by
  rw [← cone_point]
  exact c.on_link (base h)

theorem arc (h : side i j ⊆ cycle) : c.Matches (L.arc i j) (angles [(i,j)]) := by
  rw [← cone_side]
  exact c.on_link h

theorem circle : c.Matches L.circle (angles [(0,1),(1,2),(2,0)]) := by
  have m := c.on_link (S := cycle) Subset.rfl
  unfold cycle at m
  rw [cone_pair,cone_pair,cone_side,cone_side,cone_side,← angles_join,← angles_join] at m
  exact m

theorem none : c.Matches ∅ (legs []) := by simp [Matches,legs]

variable {c}
theorem Matches.pair (m : c.Matches S A) (n : c.Matches T B) :
    c.Matches (S ∪ T) (A ∪ B) :=
  ⟨fun x h => h.elim (m.1 x) (n.1 x),by rw [image_union,m.2,n.2]⟩

theorem Matches.join {a b : List ℕ} (m : c.Matches S (legs a))
    (n : c.Matches T (legs b)) : c.Matches (S ∪ T) (legs (a ++ b)) := by
  rw [legs_append]
  exact m.pair n

theorem rows {s : Site} {Q : Beam} (m : c.Matches (coneAt Q.outer x) (legs s.star.upper))
    (n : c.Matches (coneAt Q.inner x) (legs s.star.lower))
    (p : c.Matches (coneAt Q.panel x) (angles s.star.sectors)) :
    Nonempty (Rows x Q s) :=
  ⟨c.f,c.g,c.cont,c.inv,c.radial,((n.pair p).pair m).1,n.2,p.2,m.2⟩

end Coordinates

theorem Loop.angular (L : Loop) :
    Nonempty (Angle (L.point 0) (L.point 1) (L.point 2) (L.arc 1 2)) := by
  obtain ⟨c⟩ := L.coordinates
  have t := c.point ab
  have b := c.point bc
  have a := c.point ca
  have p := c.arc bc
  exact ⟨c.f,c.g,c.cont,c.inv,c.radial,(((t.pair b).pair a).pair p).1,t.2,b.2,a.2,p.2⟩

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
