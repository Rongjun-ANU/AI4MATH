/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.ShellResult
import JFlat.PLFacets

/-! Each retained surface retains exactly the labels outside one color.
Two different slices together already cover the entire support. -/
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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}

theorem chosen_wire {J : Ink} (h : ∀ i, I i ∨ J i) (B : Sketch) :
    showAt all B ⊆ showAt I B ∪ showAt J B := by
  intro x m
  obtain ⟨e,u,_,v⟩ := shown.mp m
  rcases h e.1 with k|k
  · exact Or.inl (shown.mpr ⟨e,u,k,v⟩)
  · exact Or.inr (shown.mpr ⟨e,u,k,v⟩)

theorem either_domain {J : Ink} (h : ∀ i, I i ∨ J i) (B : Sketch) (L : List Board) :
    Beam.domain (showAt all B) (arrange all L) ⊆ Beam.domain (showAt I B) (arrange I L) ∪
      Beam.domain (showAt J B) (arrange J L) := by
  induction L with
  | nil =>
    intro x m
    change x.1 ∈ showAt all B ∧ x.2 ∈ Icc (0:ℝ) 1 at m
    exact (chosen_wire h B m.1).imp (fun v => ⟨v,m.2⟩) (fun v => ⟨v,m.2⟩)
  | cons Q L ih =>
    simp only [arrange,List.map_cons,Beam.domain,Board.read,Beam.height,List.length_map] at *
    rintro x ((v|⟨m,d⟩)|⟨m,d⟩)
    · exact (ih v).imp (fun t => .inl (.inl t)) (fun t => .inl (.inl t))
    · exact (chosen_wire h _ m).imp (fun t => .inl (.inr ⟨t,d⟩)) (fun t => .inl (.inr ⟨t,d⟩))
    · exact (chosen_wire h _ m).imp (fun t => .inr ⟨t,d⟩) (fun t => .inr ⟨t,d⟩)

def sectionSet (A : Tape) (c : Paint) (k : ℕ) := region A (retain c k)

def tripleSet (A : Tape) (c : Paint) := sectionSet A c 0 ∩ sectionSet A c 1 ∩ sectionSet A c 2

def regular (A : Tape) (c : Paint) := region A all \ tripleSet A c

theorem pair_cover (A : Tape) (c : Paint) (d : j ≠ k) :
    region A all ⊆ sectionSet A c j ∪ sectionSet A c k := by
  have h : ∀ i, retain c j i ∨ retain c k i :=
    fun i => by unfold retain; omega
  rw [sectionSet,sectionSet,region,region,region,← Beam.image,← Beam.image,← Beam.image,
    ← image_union]
  exact image_mono (either_domain h A.base A.cuts)

theorem tripleSet_iff : x ∈ tripleSet A c ↔ ∀ k < 3, x ∈ sectionSet A c k := by
  constructor
  · rintro ⟨⟨i,j⟩,l⟩ k hk
    interval_cases k <;> assumption
  · exact fun h => ⟨⟨h 0 (by decide),h 1 (by decide)⟩,h 2 (by decide)⟩

theorem unique_miss (m : x ∈ regular A c) :
    ∃! k : ℕ, k < 3 ∧ x ∉ sectionSet A c k := by
  have h := mt tripleSet_iff.mpr m.2
  push Not at h
  obtain ⟨k,i,l⟩ := h
  exact ⟨k,⟨i,l⟩,fun j r => Classical.byContradiction fun d => (pair_cover A c d m.1).elim r.2 l⟩

structure Layers (A : Tape) (c : Paint) : Prop where
  body : PL.Polyhedral (region A all)
  piece : ∀ k < 3, PL.Polyhedral (sectionSet A c k)

theorem Run.layers (o : Run R p A) (a : Complete w b₀ p) (t : Tait w (hue c))
    (h : Passes p (hue c)) : Layers A c :=
  ⟨(Beam.Fit.result o.full).1.poly,fun _ hk => (Beam.Fit.result (o.integral a t h hk).1).1.poly⟩

end
end JFlat.Disk.Unbounded.Shell

/-! Recover colors on actual connected components by the omitted
section. The triple intersection is defined from the three subsets.
No assertion about the PL link of a point enters this calculation. -/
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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}

namespace Layers

variable (d : Layers A c)

theorem uniform_miss (d : Layers A c) (C : Components (regular A c)) :
    ∃ k < 3, ∀ x ∈ C.val, x ∉ sectionSet A c k := by
  induction C using components_induction with
  | h x hx =>
    obtain ⟨k,⟨l,v⟩,_⟩ := unique_miss hx
    refine ⟨k,l,?_⟩
    let V := {y | ∀ j < 3, j ≠ k → y ∈ sectionSet A c j}
    have cl (i) (h : i < 3) := (PL.Cone.uniform (d.piece i h) 0).1.isClosed
    have cv : IsClosed V := by
      have e : V = ⋂ j : {i : Fin 3 // i.val ≠ k}, sectionSet A c j.val := by
        ext y
        rw [mem_iInter]
        exact ⟨fun q j => q _ j.val.isLt j.property,fun q j u h => q ⟨⟨j,u⟩,h⟩⟩
      rw [e]
      exact isClosed_iInter fun j => cl _ j.val.isLt
    have cov : regular A c ⊆ sectionSet A c k ∪ V := by
      intro y m
      by_cases i : y ∈ sectionSet A c k
      · exact .inl i
      · exact .inr fun j _ n => (pair_cover A c n m.1).resolve_right i
    have dis : connectedComponentIn (regular A c) x ∩ (sectionSet A c k ∩ V) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨m,i,j⟩
      apply (connectedComponentIn_subset _ _ m).2
      apply tripleSet_iff.mpr
      intro u h
      by_cases hu : u = k
      · rwa [hu]
      · exact j u h hu
    have q := isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
      _ _ (cl k l) cv ((connectedComponentIn_subset _ _).trans cov) dis
    have r := q.resolve_left fun h => v (h (mem_connectedComponentIn hx))
    intro y m i
    exact (show y ∉ (∅ : Set Space) from id) (dis ▸ (show y ∈ connectedComponentIn (regular A c) x ∩
      (sectionSet A c k ∩ V) from ⟨m,i,r m⟩))

def pigment (d : Layers A c) (C : Components (regular A c)) : ℕ :=
  (d.uniform_miss C).choose

theorem bounded (d : Layers A c) (C) : d.pigment C < 3 :=
  (d.uniform_miss C).choose_spec.1

theorem miss (d : Layers A c) (m : x ∈ regular A c) (hk : k < 3) :
    d.pigment (atom m) = k ↔ x ∉ sectionSet A c k := by
  have p := (d.uniform_miss (atom m)).choose_spec
  have q : x ∉ sectionSet A c (d.pigment (atom m)) := p.2 _ (mem_connectedComponentIn m)
  exact ⟨fun h => h ▸ q,fun h => (unique_miss m).unique ⟨p.1,q⟩ ⟨hk,h⟩⟩

theorem near (d : Layers A c) (hk : k < 3) :
    nearColor d.pigment k = closure (region A all \ sectionSet A c k) := by
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨m,i⟩
    exact ⟨m.1,(d.miss m hk).mp i⟩
  · rintro ⟨m,i⟩
    have h : y ∈ regular A c := ⟨m,fun u => i (tripleSet_iff.mp u k hk)⟩
    exact ⟨h,(d.miss h hk).mpr i⟩

end Layers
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
variable {a b c₀ d e f g h n : ℕ} {R : Sketch} {X Y D E F G H : Set Space}
variable {w v : Web} {b₀ : Bool} {p : Path} {L : List Board} {I : Ink} {Q : Board}
open Spherical.Fixed
variable {A : Tape} {j : ℕ}

namespace Layers

theorem bands_inside (d : Layers A c) (hk : k < 3) :
    Spherical.Fixed.band d.pigment (· ≠ k) ⊆ sectionSet A c k := by
  apply iUnion_subset
  rintro ⟨C,h⟩
  apply closure_minimal _ (PL.Cone.uniform (d.piece _ hk) 0).1.isClosed
  intro y i
  obtain ⟨_,x,m,rfl⟩ := C
  have n : y ∈ regular A c := connectedComponentIn_subset _ x i
  have e : atom m = atom n := Subtype.ext (connectedComponentIn_eq i)
  exact Classical.byContradiction (fun u => h ((congrArg d.pigment e).trans ((d.miss n hk).mpr u)))

theorem from_components (d : Layers A c) (hk : k < 3) :
    sectionSet A c k = Spherical.Fixed.band d.pigment (· ≠ k) ∪ tripleSet A c := by
  refine Subset.antisymm ?_
    (union_subset (d.bands_inside hk) (fun _ m => tripleSet_iff.mp m _ hk))
  intro y h
  by_cases i : y ∈ tripleSet A c
  · exact .inr i
  have m : y ∈ regular A c := ⟨region_sub A _ h,i⟩
  exact .inl (mem_iUnion.mpr ⟨⟨atom m,fun u => (d.miss m hk).mp u h⟩,
    subset_closure (mem_connectedComponentIn m)⟩)

theorem band_eq (d : Layers A c) (q : Wires (tripleSet A c))
    (r : ∀ j < 3, tripleSet A c ⊆ closure (region A all \ sectionSet A c j)) (hk : k < 3) :
    Spherical.Fixed.band d.pigment (· ≠ k) = sectionSet A c k := by
  let _ : Finite (Components (regular A c)) := facets (away d.body q)
  rw [d.from_components hk]
  symm
  apply union_eq_left.mpr
  intro x m
  apply singular_in _ k
  intro i hi
  rw [d.near hi]
  exact r i hi m

theorem euler (d : Layers A c) :
    Sweep.euler (sectionSet A c 0) + Sweep.euler (sectionSet A c 1) +
      Sweep.euler (sectionSet A c 2) = 2 * Sweep.euler (region A all) + Sweep.euler (tripleSet A c) := by
  have a := covered (d.piece 0 (by decide))
  have b := covered (d.piece 1 (by decide))
  have i := covered (d.piece 2 (by decide))
  have j : Covered (tripleSet A c) := (a.inter b).inter i
  have u := (covered d.body).count
  rw [two_mul]
  apply ((a.count.add b.count).add i.count).unique
  convert (u.add u).add j.count using 1
  funext x
  by_cases m : x ∈ region A all
  · have l : x ∈ sectionSet A c 0 ∨ x ∈ sectionSet A c 1 := pair_cover A c (by decide) m
    have n : x ∈ sectionSet A c 0 ∨ x ∈ sectionSet A c 2 := pair_cover A c (by decide) m
    have t : x ∈ sectionSet A c 1 ∨ x ∈ sectionSet A c 2 := pair_cover A c (by decide) m
    simp only [char,m,tripleSet,mem_inter_iff,ite_true]
    split_ifs <;> grind
  · have no (k : ℕ) : x ∉ sectionSet A c k := fun h => m (region_sub A _ h)
    simp [char,m,no,tripleSet]

end Layers

theorem Run.degree (o : Run R p A) (a : Complete w b₀ p) (t : Tait w (hue c))
    (h : Passes p (hue c)) (ds : List ℕ) :
    (Word.mk p ds).deg = 2 * (ds.sum : ℤ) - 2 * Sweep.euler (region A all) -
      Sweep.euler (tripleSet A c) := by
  have i := (o.layers a t h).euler
  have q (k : ℕ) (hk : k < 3) : Sweep.euler (sectionSet A c k) = Disk.euler p c k :=
    Sweep.read (o.integral a t h hk).2
  rw [q 0 (by decide),q 1 (by decide),q 2 (by decide)] at i
  rw [← (a.degree t ds).1]
  omega

end
end JFlat.Disk.Unbounded.Shell
