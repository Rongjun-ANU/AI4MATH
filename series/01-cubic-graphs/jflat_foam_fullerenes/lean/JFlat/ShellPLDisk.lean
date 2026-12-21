/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellSector

/-! Triangulations and links of an ordinary polygonal disk. The input
uses only triangle attachments, directions, and marked intervals on
the link of a point in a surface. -/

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

def triangle (a b c : Space) := PL.face a (b-a) (c-a) true

/-- A triangle meets the preceding subdisk in one or two adjacent edges. -/
inductive Attachment : Set Space → Prop
  | one (a b : Space) : Attachment (Between a b)
  | two (a b c : Space) (e : Between a b ∩ Between b c = {b}) :
      Attachment (Between a b ∪ Between b c)

inductive Shelling : Set Space → Prop
  | start (a b c : Space) : Shelling (triangle a b c)
  | add {D : Set Space} {a b c : Space} (w : Shelling D)
      (h : Attachment (D ∩ triangle a b c)) : Shelling (D ∪ triangle a b c)

theorem Attachment.tree (a : Attachment S) : CellTree S := by
  cases a with
  | one => exact Prescribed.segment_tree _ _
  | two a b c e =>
    exact .weld (Prescribed.segment_tree _ _) (Prescribed.segment_tree _ _)
      (e.symm ▸ Prescribed.point_tree b)

theorem Shelling.faces (a : Shelling D) : PL.Polyhedral D ∧ CellTree D := by
  have t (x y z : Space) : CellTree (triangle x y z) :=
    .block (page_block _ _ _ _) ⟨_,0,0,⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩,
      by simp,rfl⟩
  induction a with
  | start => exact ⟨.page _ _ _ _,t _ _ _⟩
  | add _ e ih => exact ⟨.join ih.1 (.page _ _ _ _),.weld ih.2 (t _ _ _) e.tree⟩

theorem Shelling.panel (a : Shelling D) (p : OnSphere D) : FlatPanel D :=
  ⟨a.faces.1,p,a.faces.2⟩

def directions (A : Set Space) := {v | size v = 1} ∩ A
def link (S : Set Space) (x : Space) := directions (coneAt S x)
def Ray (A : Set Space) := ∃ u : Space, ‖u‖ = 1 ∧ A = beam u

theorem unit_mem (u : Space) : u ∈ beam u := ⟨1,zero_le_one,(one_smul _ _).symm⟩

theorem Ray.restore {A : Set Space} (a : Ray A) : cone (directions A) = A := by
  obtain ⟨u,h,rfl⟩ := a
  have k := Spherical.Fixed.Solid.size_pos (show u ≠ 0 by intro t; simp [t] at h)
  ext v
  constructor
  · rintro ⟨_,⟨_,⟨t,g,rfl⟩⟩,s,b,rfl⟩
    exact ⟨_,mul_nonneg b g,smul_smul _ _ _⟩
  rintro ⟨t,g,rfl⟩
  exact ⟨_,⟨(Spherical.Fixed.Solid.size_scale _ (inv_pos.mpr k).le).trans
    (inv_mul_cancel₀ k.ne'),_,(inv_pos.mpr k).le,rfl⟩,_,mul_nonneg g k.le,
    by rw [mul_smul,smul_inv_smul₀ k.ne']⟩

theorem Ray.unique {A : Set Space} (a : Ray A) (u v : Space)
    (i : ‖u‖ = 1) (j : ‖v‖ = 1) (m : u ∈ A) (n : v ∈ A) : u = v := by
  obtain ⟨w,h,rfl⟩ := a
  obtain ⟨t,g,rfl⟩ := m
  obtain ⟨s,b,rfl⟩ := n
  rw [norm_smul,Real.norm_of_nonneg g,h,mul_one] at i
  rw [norm_smul,Real.norm_of_nonneg b,h,mul_one] at j
  rw [i,j]

theorem Ray.point {A : Set Space} {L : Loop} {i : ℕ} (a : Ray A)
    (h : directions A = L.map '' {spoke i}) : A = L.point i := by
  rw [← a.restore,h]
  rfl

theorem pair_restore (a : Pair S x) : cone (link S x) = coneAt S x := by
  obtain ⟨u,v,h,g,_,e⟩ := a
  unfold link directions
  rw [e,inter_union_distrib_left,cone_pair]
  exact congrArg₂ (· ∪ ·) (Ray.restore ⟨u,h,rfl⟩) (Ray.restore ⟨v,g,rfl⟩)

theorem two_points {L : Loop} (a : Pair S x)
    (h : link S x = L.map '' {spoke 0,spoke 1}) :
    coneAt S x = L.point 0 ∪ L.point 1 := by
  rw [← pair_restore a,h,show ({spoke 0,spoke 1} : Set Space) =
    {spoke 0} ∪ {spoke 1} by ext; simp [or_comm],image_union,cone_pair]
  rfl

theorem side_ne (i j) : (side i j).Nonempty :=
  ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩

/-- Links of a PL surface disk with boundary B. At an interior point
the link is a circle. At a boundary point the occupied interval can
have an extra mark inside or outside. Only the images of unit vectors
are specified. No maps on the cones are part of this data. -/
structure DiskLinks (D B : Set Space) : Prop where
  full : ∀ x ∈ D, x ∉ B → ∃ L : Loop, link D x = L.map '' cycle
  across : ∀ x ∈ D, x ∉ B → ∀ T ⊆ D, Pair T x → ∃ L : Loop,
    link D x = L.map '' cycle ∧ link T x = L.map '' {spoke 0,spoke 1}
  rim : ∀ x ∈ B, ∃ L : Loop, link D x = L.map '' side 0 1 ∧
    link B x = L.map '' {spoke 0,spoke 1}
  divide : ∀ x ∈ B, ∀ T ⊆ D, Single T x → (B ∩ T).Finite → ∃ L : Loop,
    link D x = L.map '' (side 0 1 ∪ side 1 2) ∧
    link B x = L.map '' {spoke 0,spoke 2} ∧ link T x = L.map '' {spoke 1}
  outside : ∀ x ∈ B, ∀ I A O, Ray I → Ray A → Ray O →
    I ≠ O → I ∪ O = coneAt B x → A ⊆ coneAt {v | size v = 1} x →
    ¬ A ⊆ coneAt D x → ∃ L : Loop,
    link D x = L.map '' side 1 2 ∧ directions A = L.map '' {spoke 0} ∧
    directions I = L.map '' {spoke 1} ∧ directions O = L.map '' {spoke 2}


variable {B I A O : Set Space} {L : Loop} {i j : ℕ} {Q : Beam}

theorem end_points (a : x ∈ B) (h : link B x = L.map '' {spoke i,spoke j}) :
    coneAt B x = L.point i ∪ L.point j := by
  rw [from_unit a (insert_nonempty _ _) h]
  unfold Loop.span
  rw [show ({spoke i,spoke j} : Set Space) = {spoke i} ∪ {spoke j} by
    ext; simp [or_comm],image_union,cone_pair]
  rfl

theorem one_point (a : x ∈ B) (h : link B x = L.map '' {spoke i}) :
    coneAt B x = L.point i :=
  from_unit a (singleton_nonempty _) h

namespace DiskLinks

theorem interior (p : DiskLinks D B) (m : x ∈ D) (n : x ∉ B)
    (u : coneAt Q.outer x = ∅) (v : coneAt Q.inner x = ∅) (f : Q.panel = D) :
    Nonempty (Rows x Q .sheet) := by
  obtain ⟨L,h⟩ := p.full x m n
  obtain ⟨c⟩ := L.coordinates
  apply Coordinates.rows (c := c)
  · rw [u]; exact c.none
  · rw [v]; exact c.none
  rw [f,from_unit m ((side_ne _ _).mono ab) h]
  exact c.circle

theorem boundary (p : DiskLinks D B) (m : x ∈ D) (n : x ∈ B) :
    ∃ L : Loop, coneAt B x = L.point 0 ∪ L.point 1 ∧ coneAt D x = L.arc 0 1 := by
  obtain ⟨L,h,g⟩ := p.rim _ n
  exact ⟨L,end_points n g,from_unit m (side_ne _ _) h⟩

theorem cap (p : DiskLinks D B) (m : x ∈ D) (n : x ∈ B)
    (u : coneAt Q.outer x = coneAt B x) (v : coneAt Q.inner x = ∅) (f : Q.panel = D) :
    Nonempty (Rows x Q .upperCap) := by
  obtain ⟨L,h,g⟩ := p.boundary m n
  obtain ⟨c⟩ := L.coordinates
  apply Coordinates.rows (c := c)
  · rw [u,h]; exact (c.point ab).join (c.point bc)
  · rw [v]; exact c.none
  rw [f,g]
  exact c.arc ab

theorem reversed (p : DiskLinks D B) (m : x ∈ D) (n : x ∈ B)
    (u : coneAt Q.outer x = ∅) (v : coneAt Q.inner x = coneAt B x) (f : Q.panel = D) :
    Nonempty (Rows x Q .lowerCap) := by
  obtain ⟨L,h,g⟩ := p.boundary m n
  obtain ⟨c⟩ := L.coordinates
  apply Coordinates.rows (c := c)
  · rw [u]; exact c.none
  · rw [v,h]; exact (c.point ab).join (c.point bc)
  rw [f,g]
  exact c.arc ab

theorem corner (p : DiskLinks D B) (m : x ∈ D) (n : x ∈ B)
    (i : Ray I) (a : Ray A) (o : Ray O) (e : I ≠ O) (g : I ∪ O = coneAt B x)
    (ambient : A ⊆ coneAt {v | size v = 1} x) (k : ¬ A ⊆ coneAt D x) :
    Nonempty (Angle A I O (coneAt D x)) := by
  obtain ⟨L,d,r,s,t⟩ := p.outside _ n I A O i a o e g ambient k
  rw [a.point r,i.point s,o.point t,from_unit m (side_ne _ _) d]
  exact L.angular

theorem through (p : DiskLinks D B) (m : x ∈ D) (n : x ∉ B)
    (e : E ⊆ D) (r : Pair E x) (u : coneAt Q.outer x = coneAt E x)
    (v : coneAt Q.inner x = ∅) (f : Q.panel = D) : Nonempty (Rows x Q .coreZip) := by
  obtain ⟨L,h,g⟩ := p.across x m n E e r
  obtain ⟨c⟩ := L.coordinates
  apply Coordinates.rows (c := c)
  · rw [u,two_points r g]; exact (c.point ab).join (c.point bc)
  · rw [v]; exact c.none
  rw [f,from_unit m ((side_ne _ _).mono ab) h]
  exact c.circle

theorem tip (p : DiskLinks D B) (m : x ∈ D) (n : x ∈ B) (a : x ∈ E)
    (e : E ⊆ D) (r : Single E x) (b : (B ∩ E).Finite)
    (u : coneAt Q.outer x = coneAt B x ∪ coneAt E x)
    (v : coneAt Q.inner x = ∅) (f : Q.panel = D) : Nonempty (Rows x Q .endZip) := by
  obtain ⟨L,h,g,t⟩ := p.divide x n E e r b
  obtain ⟨c⟩ := L.coordinates
  apply Coordinates.rows (c := c)
  · rw [u,end_points n g,one_point a t,union_right_comm]
    exact ((c.point ab).join (c.point bc)).join (c.point ca)
  · rw [v]; exact c.none
  rw [f,from_unit m ((side_ne _ _).mono subset_union_left) h]
  have l := (c.arc ab).pair (c.arc bc)
  rw [← angles_join] at l
  unfold Loop.span
  rw [image_union,cone_pair]
  exact l

end DiskLinks

end Atlas
end
end JFlat.Disk.Unbounded.Shell.Joint.Splice
