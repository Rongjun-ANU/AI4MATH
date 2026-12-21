/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.EdgeLimit
import JFlat.HalfResults

/-! The hypotheses on an additional test mention the given boundary,
the interior singular graph, the regular components and the dots.
The complete list of contributions agrees with the one used by the
universal construction after normalization. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

open Extension
open PL (xy atLevel)
open Sewn.Film Sewn.Film.Boundary
variable {s : ℤ} {r : Spherical.Ring}

namespace Half
variable (A : Half V) (D : Boundary.Drawing V s r) (o : AtRim V)
  (h : PL.Polygonal V.diagram) {c : Paint}

def Admissible (c : Paint) (f : Components A.regular → ℕ) :=
  (∀ i, f i < 3) ∧
    (∀ x ∈ A.singular, PL.up x < A.level → ∀ k < 3, x ∈ nearColor f k) ∧
    A.EdgeColors c f

include D o in
theorem admissible (t : Exhaust.Tait w (hue c)) (f : Components A.regular → ℕ) :
    A.Legal c f ↔ A.Admissible c f := by
  constructor
  · rintro ⟨a,b,_,m⟩
    exact ⟨a,fun x r _ => b x r,m⟩
  · rintro ⟨a,b,m⟩
    have onEdge := A.colors_at_rim D o t m
    refine ⟨a,?_,onEdge,m⟩
    intro x u k v
    rcases (A.wires x u).lt_or_eq with p|p
    · exact b x u p k v
    have eq : atLevel (xy x) A.level = x := by rw [← p]; rfl
    have top := onEdge (xy x) (show atLevel (xy x) A.level ∈ A.singular by rwa [eq]) k v
    have maps : MapsTo (fun y => atLevel y A.level)
        {y | ∃ r : atLevel y A.level ∈ A.regular, f (atom r) = k}
        {y | ∃ r : y ∈ A.regular, f (atom r) = k} := fun _ r => r
    have z := maps.closure (by unfold atLevel; fun_prop) top
    change atLevel (xy x) A.level ∈ nearColor f k at z
    rwa [eq] at z

def bijection (t : Exhaust.Tait w (hue c)) :
    (A.collar h).body.Color c ≃ {f // A.Admissible c f} :=
  (A.colors h c).trans (Equiv.subtypeEquivRight (A.admissible D o t))

def term (f : Components A.regular → ℕ) : Roots.Term :=
  ⟨Sweep.euler (band f (· ≠ 0)),Sweep.euler (band f (· ≠ 1)),Sweep.euler (band f (· ≠ 2)),
    A.dots.map fun x => (f (atom x.property),1)⟩

include D o in
theorem exact_term (t : Exhaust.Tait w (hue c)) (f : (A.collar h).body.Color c) :
    (A.collar h).body.term f = A.term (A.bijection D o h t f).val := by
  change (A.collar h).body.term f = A.term (A.colors h c f).val
  rw [Body.term,term,A.count h f,A.count h f,A.count h f,A.groups h f]

include D o in
theorem entries (u : c ∈ (enumerate w).toList) :
    ∃ (n : ℕ) (e : Fin n ≃ {f // A.Admissible c f}),
      (A.collar h).body.over c u = List.ofFn fun i => A.term (e i).val := by
  let L := (A.collar h).body.labels c u
  have t := o.2.2.sound c u
  exact ⟨_,L.2.trans (A.bijection D o h t),
    congrArg List.ofFn (funext fun i => A.exact_term D o h t (L.2 i))⟩

end Half

def ExactTests (V : View w) :=
  ∃ h : PL.Polygonal V.diagram, ∀ A : Half V,
    (A.collar h).body.degree = A.degree ∧
    ∀ c, ∀ u : c ∈ (enumerate w).toList,
    ∃ (n : ℕ) (e : Fin n ≃ {f // A.Admissible c f}),
      (A.collar h).body.over c u = List.ofFn fun i => A.term (e i).val

def Four {a : Input} (G : Geometry a) :=
  ExactTests G.x ∧ ExactTests G.y ∧ ExactTests G.z ∧ ExactTests G.w

theorem all_tests {a : Input} {G : Geometry a}
    (d : Drawings G s r) (k : Corners a) (b : Polygon a) : Four G :=
  ⟨⟨b.1 _,fun A => ⟨A.grade _,fun _ => A.entries d.x (k.x.rim _) _⟩⟩,
   ⟨b.2.1 _,fun A => ⟨A.grade _,fun _ => A.entries d.y (k.y.rim _) _⟩⟩,
   ⟨b.2.2.1 _,fun A => ⟨A.grade _,fun _ => A.entries d.z (k.z.rim _) _⟩⟩,
   ⟨b.2.2.2 _,fun A => ⟨A.grade _,fun _ => A.entries d.w (k.w.rim _) _⟩⟩⟩

theorem marked_representatives :
    (∃ (t : Frame) (p : cFrame = some t),
      Drawings (c_geometry p) 1 pentagon ∧ Realized (c_geometry p) ∧ Four (c_geometry p) ∧
      ∀ (C : Selection) (H : KR (c_geometry p) C.extend (c_corners p)), First p H) ∧
    (∃ (t u v : Frame) (p : wFrames = some (t,u,v)),
      Notebook.Matches t.input ∧ Drawings (w_geometry p) 1 Notebook.exterior ∧
      Realized (w_geometry p) ∧ Four (w_geometry p) ∧
      ∀ (C : Selection) (H : KR (w_geometry p) C.extend (w_corners p)), Second p H) := by
  obtain ⟨⟨_,p,d,g,b,y⟩,⟨_,_,_,q,n,j,m,k,z⟩⟩ := marked_halves
  exact ⟨⟨_,p,d,g,all_tests d (c_corners p) b,y⟩,⟨_,_,_,q,n,j,m,all_tests j (w_corners q) k,z⟩⟩

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
