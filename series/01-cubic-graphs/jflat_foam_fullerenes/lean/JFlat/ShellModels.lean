/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellJoints
import JFlat.LinkShapes
import JFlat.ConeDisk

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)

/-- The rows of the local diagram list the lower and upper half-edges
and the angular sectors filled in the plane of the cut. In a split
wing the extra horizontal direction subdivides the longer arc. -/
inductive Site
  | sheet | edge | vertex | upperCap | lowerCap | splice | ridge
  | side | hub | endZip | coreZip
  deriving DecidableEq, Repr

structure Star where
  lower : List ℕ
  upper : List ℕ
  sectors : Graph

def Site.star : Site → Star
  | .sheet => ⟨[],[],[(0,1),(1,2),(2,0)]⟩
  | .edge => ⟨[0,1],[0,1],[]⟩
  | .vertex => ⟨[0,1,2],[0,1,2],[]⟩
  | .upperCap => ⟨[],[0,1],[(0,1)]⟩
  | .lowerCap => ⟨[0,1],[],[(0,1)]⟩
  | .splice => ⟨[0,1],[0,2],[(1,2)]⟩
  | .ridge => ⟨[0,1],[0,1],[(0,1)]⟩
  | .side => ⟨[0,1],[0,1,2],[(1,2)]⟩
  | .hub => ⟨[0,1,2],[0,1,2],[(1,2)]⟩
  | .endZip => ⟨[],[0,1,2],[(0,1),(1,2)]⟩
  | .coreZip => ⟨[],[0,1],[(0,1),(1,2),(2,0)]⟩

def Star.graph (j : Star) : Graph :=
  (j.lower.map (3,·) ++ j.sectors) ++ j.upper.map (4,·)

def Site.kind : Site → Link
  | .sheet | .edge | .upperCap | .lowerCap | .splice => .regular
  | .hub => .tetra
  | _ => .seam

theorem Site.graph (s : Site) : Model s.star.graph s.kind := by
  apply Spherical.Germ.sound
  · cases s <;> simp [Spherical.Germ.proper,Star.graph,Site.star]
  · rw [Spherical.Germ.recognize]
    cases s <;> decide +kernel

theorem Site.vertex_iff (s : Site) : s.kind = .tetra ↔ s = .hub := by cases s <;> decide

def spoke : ℕ → Space
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | _ => (0,0,1)

def axis : ℕ → Axis
  | 3 => (-1,0)
  | 4 => (1,0)
  | i => (0,spoke i)

def legs (d : List ℕ) : Set Space :=
  {v | ∃ i ∈ d, ∃ t : ℝ, 0 ≤ t ∧ v = t • spoke i}

def angles (g : Graph) : Set Space :=
  {v | ∃ e ∈ g, ∃ t b : ℝ, 0 ≤ t ∧ 0 ≤ b ∧ v = t • spoke e.1 + b • spoke e.2}

def wedges (g : Graph) : Set Axis :=
  {v | ∃ e ∈ g, ∃ t b : ℝ, 0 ≤ t ∧ 0 ≤ b ∧ v = t • axis e.1 + b • axis e.2}

theorem wedges_join (g h : Graph) : wedges (g ++ h) = wedges g ∪ wedges h := by
  ext v
  simp only [wedges,mem_ofPred_eq,List.mem_append,mem_union]
  grind

theorem inward (d : List ℕ) (h : ∀ i ∈ d, i < 3) (v : Axis) :
    v ∈ wedges (d.map (3,·)) ↔ v.1 ≤ 0 ∧ v.2 ∈ legs d := by
  have e (i) (a : i ∈ d) : axis i = (0,spoke i) := by
    have k := h i a
    have r : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases r with rfl|rfl|rfl <;> rfl
  constructor
  · rintro ⟨j,a,t,b,l,m,rfl⟩
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp a
    simp only [e i u,show axis 3 = (-1,0) from rfl,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_zero,zero_add,smul_eq_mul,mul_neg_one,mul_zero,add_zero]
    exact ⟨neg_nonpos.mpr l,i,u,b,m,rfl⟩
  · rintro ⟨a,i,h,b,m,c⟩
    refine ⟨(3,i),List.mem_map.mpr ⟨i,h,rfl⟩,-v.1,b,neg_nonneg.mpr a,m,?_⟩
    rw [e i h,show axis 3 = (-1,0) from rfl]
    apply Prod.ext <;> simp [c]

end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)
theorem outward (d : List ℕ) (h : ∀ i ∈ d, i < 3) (v : Axis) :
    v ∈ wedges (d.map (4,·)) ↔ 0 ≤ v.1 ∧ v.2 ∈ legs d := by
  have e (i) (a : i ∈ d) : axis i = (0,spoke i) := by
    have k := h i a
    have r : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases r with rfl|rfl|rfl <;> rfl
  constructor
  · rintro ⟨j,a,t,b,l,m,rfl⟩
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp a
    simp only [e i u,show axis 4 = (1,0) from rfl,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_zero,zero_add,smul_eq_mul,mul_one,mul_zero,add_zero]
    exact ⟨l,i,u,b,m,rfl⟩
  · rintro ⟨a,i,h,b,m,c⟩
    refine ⟨(4,i),List.mem_map.mpr ⟨i,h,rfl⟩,v.1,b,a,m,?_⟩
    rw [e i h,show axis 4 = (1,0) from rfl]
    apply Prod.ext <;> simp [c]

theorem horizontal (g : Graph) (h : ∀ e ∈ g, e.1 < 3 ∧ e.2 < 3) (v : Axis) :
    v ∈ wedges g ↔ v.1 = 0 ∧ v.2 ∈ angles g := by
  have j {i : ℕ} (k : i < 3) : axis i = (0,spoke i) := by
    have r : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases r with rfl|rfl|rfl <;> rfl
  constructor
  · rintro ⟨e,u,t,b,o,p,rfl⟩
    rw [j (h _ u).1,j (h _ u).2]
    exact ⟨by simp,e,u,t,b,o,p,rfl⟩
  · rintro ⟨a,e,u,t,b,o,p,m⟩
    refine ⟨e,u,t,b,o,p,?_⟩
    rw [j (h _ u).1,j (h _ u).2]
    apply Prod.ext <;> simp [m,a]

theorem Site.bounded (s : Site) :
    (∀ i ∈ s.star.lower, i < 3) ∧ (∀ i ∈ s.star.upper, i < 3) ∧
      (∀ e ∈ s.star.sectors, e.1 < 3 ∧ e.2 < 3) := by
  cases s <;> simp [Site.star]

theorem Site.trace (s : Site) (p : Axis) :
    p ∈ wedges s.star.graph ↔
      (p.1 ≤ 0 ∧ p.2 ∈ legs s.star.lower) ∨
      (p.1 = 0 ∧ p.2 ∈ angles s.star.sectors) ∨
      (0 ≤ p.1 ∧ p.2 ∈ legs s.star.upper) := by
  obtain ⟨a,b,c⟩ := s.bounded
  rw [Star.graph,wedges_join,wedges_join,mem_union,mem_union,inward _ a,horizontal _ c,
    outward _ b,or_assoc]

/-- All information here concerns only the three tangent sets *on*
the same unit sphere. The input is a common change of coordinates on
these planar sectors, homogeneous on every ray. -/
def localRows (x : Space) (Q : Beam) :=
  coneAt Q.inner x ∪ coneAt Q.panel x ∪ coneAt Q.outer x

structure Rows (x : Space) (Q : Beam) (s : Site) where
  f : Space → Space
  back : Space → Space
  cont : Continuous f
  inv : Continuous back
  radial : ∀ v : Space, ∀ a : ℝ, 0 ≤ a → f (a • v) = a • f v
  left : ∀ v ∈ localRows x Q, back (f v) = v
  low : f '' coneAt Q.inner x = legs s.star.lower
  face : f '' coneAt Q.panel x = angles s.star.sectors
  high : f '' coneAt Q.outer x = legs s.star.upper

namespace Rows
variable {s : Site} (d : Rows x J₀ s)

def apply (a : Axis) : Axis := (a.1,d.f a.2)
def undo (a : Axis) : Axis := (a.1,d.back a.2)

theorem inverse {a} (h : a ∈ floorStar x J₀.inner J₀.panel J₀.outer) :
    d.undo (d.apply a) = a := by
  have k : a.2 ∈ localRows x J₀ := by
    rcases h with h|h|h
    · exact .inl (.inl h.2)
    · exact .inl (.inr h.2)
    · exact .inr h.2
  simp [undo,apply,d.left _ k]

theorem image :
    d.apply '' floorStar x J₀.inner J₀.panel J₀.outer = wedges s.star.graph := by
  ext p
  rw [Site.trace,← d.low,← d.face,← d.high]
  constructor
  · rintro ⟨a,(⟨l,h⟩|⟨l,h⟩|⟨l,h⟩),rfl⟩
    · exact .inl ⟨l,_,h,rfl⟩
    · exact .inr (.inl ⟨l,_,h,rfl⟩)
    · exact .inr (.inr ⟨l,_,h,rfl⟩)
  · rintro (⟨l,v,h,b⟩|⟨l,v,h,b⟩|⟨l,v,h,b⟩)
    · exact ⟨(p.1,v),.inl ⟨l,h⟩,Prod.ext rfl b⟩
    · exact ⟨(p.1,v),.inr (.inl ⟨l,h⟩),Prod.ext rfl b⟩
    · exact ⟨(p.1,v),.inr (.inr ⟨l,h⟩),Prod.ext rfl b⟩

theorem onto (a : wedges s.star.graph) : d.undo a.val ∈ floorStar x J₀.inner J₀.panel J₀.outer ∧
    d.apply (d.undo a.val) = a.val := by
  obtain ⟨v,k,j⟩ := d.image.symm.subset a.property
  rw [← j,d.inverse k]
  exact ⟨k,rfl⟩

def chart (d : Rows x J₀ s) :
    floorStar x J₀.inner J₀.panel J₀.outer ≃ₜ wedges s.star.graph where
  toFun a := ⟨_,d.image.subset (mem_image_of_mem d.apply a.property)⟩
  invFun b := ⟨_,(d.onto b).1⟩
  left_inv a := Subtype.ext (d.inverse a.property)
  right_inv b := Subtype.ext (d.onto b).2
  continuous_toFun := by
    exact ((continuous_fst.prodMk (d.cont.comp continuous_snd)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact ((continuous_fst.prodMk (d.inv.comp continuous_snd)).comp continuous_subtype_val).subtype_mk _

end Rows

end Joint
end
end JFlat.Disk.Unbounded.Shell

namespace JFlat.Disk.Unbounded.Shell
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space}
open Exhaust Cells
variable {c : Paint} {k : ℕ} {z : Patch}
variable {a b c₀ d e f g h n : ℕ} {R : Sketch}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}
variable {Z : Set Space}

open Roots
variable {B C V W M : Set Space} {r t : ℝ} {P G : Sketch} {J K : Ink}
variable {N : Tape} {l : List ℕ}
variable {D E F X Y H : Set Space}
variable {O : Set Space}
namespace Joint
open Filter
open PL.Cone (tangent conical scaling)
variable {r₀ r₁ α β : ℝ} {v₀ v₁ v₂ : Space}
variable {J₀ : Beam} {L₀ : List Beam}
open Spherical (Link)
open Spherical.Germ (Graph Model)

/-- A point of the actual support with a conical neighborhood and a
homeomorphism of its tangent cone to the union of coordinate sectors
over an explicitly classified graph. -/
def OrdinaryAt (S Z : Set Space) (x : Space) :=
  (∀ᶠ y in 𝓝 x, y ∈ S ↔ y-x ∈ coneAt S x) ∧
  ∃ s : Site, Model s.star.graph s.kind ∧ (s.kind = .regular ↔ x ∉ Z) ∧
    ∃ e : coneAt S x ≃ₜ wedges s.star.graph, ∀ v, v.val = 0 → (e v).val = 0

theorem cone_near (p : PL.Polyhedral S) (x : Space) :
    ∀ᶠ y in 𝓝 x, y ∈ S ↔ y-x ∈ coneAt S x := by
  filter_upwards [conical p x] with y k
  simpa only [coneAt,mem_ofPred_eq,add_sub_cancel] using k

def RowsAt (J₀ : Beam) (M : Set Space) (x : Space) :=
  ∃ s : Site, Nonempty (Rows x J₀ s) ∧ (s.kind = .regular ↔ x ∉ M)

def Upright (S V : Set Space) :=
  ∀ x ∈ S, RowsAt ⟨S,S,∅⟩ V x

theorem decode_zero (x : Space) : decode x 0 = 0 := by
  simpa using decode_scale x 0 (α:=0) le_rfl

theorem Rows.apply_zero {s : Site} (a : Rows x J₀ s) : a.apply 0 = 0 := by
  have b : a.f 0 = 0 := by simpa using a.radial 0 0 le_rfl
  exact Prod.ext rfl b

theorem joint_ordinary (f : Beam.Fit S L₀) (g : J₀.Valid)
    (e : J₀.inner = Beam.boundary S L₀) (u : size x = 1) (k : RowsAt J₀ M x)
    (m : Beam.height L₀ • x ∈ Z ↔ x ∈ M) :
    OrdinaryAt (Beam.body S (J₀::L₀)) Z (Beam.height L₀ • x) := by
  obtain ⟨s,⟨a⟩,r⟩ := k
  let h := chart (show OnSphere J₀.inner from e.symm ▸ f.result.1.rim) g.sphere g.top u
    (joint_formula f g e u)
  have f' : Beam.Fit S (J₀::L₀) := .add g e f
  refine ⟨cone_near f'.result.1.poly _,s,s.graph,r.trans (not_congr m.symm),
    h.symm.trans a.chart,?_⟩
  intro v l
  change a.apply (decode x v.val) = 0
  rw [l,decode_zero,Rows.apply_zero]

theorem upright (x : Space) (S : Set Space) :
    floorStar x S ∅ S = univ ×ˢ coneAt S x := by
  ext a
  have e (y : Space) : y ∉ coneAt ∅ x := by
    intro t
    obtain ⟨b,h,k⟩ := test.mp t
    exact k b ⟨h,le_rfl⟩
  simp only [floorStar,mem_ofPred_eq,mem_prod,mem_univ,true_and,e,and_false,false_or]
  exact ⟨fun i => i.elim And.right And.right,fun i =>
    (le_total a.1 0).elim (fun y => .inl ⟨y,i⟩) (fun y => .inr ⟨y,i⟩)⟩

theorem wall_ordinary (f : Beam.Fit S L₀) (m : Beam.height L₀ - 1 < r)
    (p : 0 < r) (h : r < Beam.height L₀) (u : size x = 1)
    (k : RowsAt ⟨Beam.boundary S L₀,Beam.boundary S L₀,∅⟩ V x)
    (v : r • x ∈ Z ↔ x ∈ V) : OrdinaryAt (Beam.body S L₀) Z (r • x) := by
  obtain ⟨s,⟨a⟩,z⟩ := k
  have e := interior f m p h u
  rw [← upright] at e
  have d := f.result.1
  let t := chart d.rim (show OnSphere ∅ from fun _ m => m.elim) d.rim u e
  refine ⟨cone_near d.poly _,s,s.graph,z.trans (not_congr v.symm),t.symm.trans a.chart,?_⟩
  intro v l
  change a.apply (decode x v.val) = 0
  rw [l,decode_zero,Rows.apply_zero]

theorem OrdinaryAt.move (p : OrdinaryAt S Z x) (q : PL.Polyhedral T)
    (g : coneAt T x = coneAt S x) (m : x ∈ V ↔ x ∈ Z) : OrdinaryAt T V x := by
  obtain ⟨_,s,b,c,l⟩ := p
  refine ⟨cone_near q _,s,b,c.trans (not_congr m.symm),?_⟩
  rwa [g]

end Joint
end
end JFlat.Disk.Unbounded.Shell
