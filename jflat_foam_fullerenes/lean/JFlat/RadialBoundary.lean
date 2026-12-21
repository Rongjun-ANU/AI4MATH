/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.RadialBoundaryPL
import JFlat.CollarEuler

/-! From an arbitrary radial realization to a half in positive height
with an embedded planar boundary and an exact product collar. -/
namespace JFlat.Disk.Unbounded.Shell.Boundary
noncomputable section
open Set Topology
open Spherical.Fixed.Ordinary.Cellular
open Sweep
open PL (Space Plane xy up atLevel)
open PL.Cone (ray)
open PL.BallMap (size)
open scoped Classical
variable {S T U : Set Space} {x y : Space} {r : ℝ}

open Spherical.Fixed.Crush

namespace Camera
variable (C : Camera r)

def diagram (T : Set Space) := xy '' (C.map '' T)

def collared (S : Set Space) := Extension.pad 3 (C.map '' S)

theorem below (s : S ⊆ solid r) : Extension.Below 3 (C.map '' S) := by
  rintro _ ⟨x,h,rfl⟩
  exact (C.bounds (s h)).2

theorem collar_points (s : S ⊆ solid r) :
    C.collared S = C.map '' S ∪ Extension.column 3 (C.map '' S) :=
  Extension.split (C.below s)

theorem positive_height (s : S ⊆ solid r) (h : x ∈ C.collared S) :
    1 ≤ up x ∧ up x ≤ 4 := by
  obtain ⟨u,y,hy,e⟩ := h
  have a := (C.bounds (s hy)).1
  rw [e] at a
  change 1 ≤ min (PL.up x) 3 at a
  exact ⟨a.trans (min_le_left _ _),by linarith⟩

/-- All the data for flattening the carrier, including its entire top slice. -/
structure Fits (S T : Set Space) : Prop where
  flat : PL.Polyhedral S
  rim : Wires T
  inside : S ⊆ solid r
  trace : S ∩ {x | size x = r} = T
  clear : ∀ x ∈ T, 2*C.δ ≤ C.d x

namespace Fits
variable {C : Camera r} (H : C.Fits S T)
include H

theorem sub : T ⊆ S := H.trace ▸ inter_subset_left

theorem iff_top : x ∈ T ↔ x ∈ S ∧ up (C.map x) = 3 := by
  constructor
  · intro h
    have m := H.sub h
    exact ⟨m,(C.top (H.inside m)).mpr ⟨(H.trace.symm.subset h).2,H.clear x h⟩⟩
  · rintro ⟨m,e⟩
    exact H.trace.subset ⟨m,((C.top (H.inside m)).mp e).1⟩

theorem polygonal : PL.Polygonal (C.diagram T) :=
  polygon (C.wires H.rim (H.sub.trans H.inside))

theorem plane_inj : InjOn (fun x => xy (C.map x)) T := by
  intro a ha b hb e
  have l := (H.iff_top.mp ha).2
  have u := (H.iff_top.mp hb).2
  apply C.inj (H.inside (H.sub ha)) (H.inside (H.sub hb))
  exact Prod.ext (congrArg (fun q : Plane => q.1) e)
    (Prod.ext (congrArg (fun q : Plane => q.2) e) (l.trans u.symm))

theorem plane_embedding : IsClosedEmbedding (fun x : T => xy (C.map x.val)) := by
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp (PL.Cone.uniform H.rim.poly 0).1
  have a := (C.cont.mono (H.sub.trans H.inside)).domRestrict
  exact (a.fst.prodMk a.snd.fst).isClosedEmbedding (fun x y e =>
    Subtype.ext (H.plane_inj x.2 y.2 e))

theorem roof {u : Plane} : atLevel u 3 ∈ C.map '' S ↔ u ∈ C.diagram T := by
  constructor
  · rintro ⟨x,m,e⟩
    exact ⟨C.map x,⟨x,H.iff_top.mpr ⟨m,congrArg PL.up e⟩,rfl⟩,congrArg xy e⟩
  · rintro ⟨_,⟨x,m,rfl⟩,rfl⟩
    exact ⟨x,H.sub m,Prod.ext rfl (Prod.ext rfl (H.iff_top.mp m).2)⟩

theorem product {u : Plane} {t : ℝ} (l : 3 ≤ t) (h : t ≤ 4) :
    atLevel u t ∈ C.collared S ↔ u ∈ C.diagram T := by
  rw [← H.roof]
  exact Extension.top l (by linarith)

omit H in
def surface (H : C.Fits S T) : PL.Surface where
  Dom := S
  compact := isCompact_iff_compactSpace.mp (PL.Cone.uniform H.flat 0).1
  pt := fun x => C.map x.val
  cont := (C.cont.mono H.inside).domRestrict
  inj := fun x y e => Subtype.ext (C.inj (H.inside x.2) (H.inside y.2) e)

theorem carrier : range H.surface.pt = C.map '' S := range_domRestrict C.map S

omit H in
def band (H : C.Fits S T) : PL.Band ∅ (C.diagram T) 3 where
  toSurface := H.surface
  positive := by norm_num
  level := by
    intro x
    have m := C.bounds (H.inside x.2)
    exact ⟨zero_le_one.trans m.1,m.2⟩
  bottom := by
    apply eq_empty_of_forall_notMem
    rintro u ⟨x,e⟩
    have a : up (C.map x.val) = 0 := congrArg PL.up e
    linarith [(C.bounds (H.inside x.2)).1]
  roof := by
    ext u
    change atLevel u 3 ∈ range H.surface.pt ↔ _
    rw [H.carrier,H.roof]

theorem straight : range H.band.straighten.pt = C.collared S := by
  let B := H.band
  ext x
  change xy x ∈ B.straighten.toSurface.slice (PL.up x) ↔
    PL.up x ≤ 3 + 1 ∧ Extension.flatten 3 x ∈ C.map '' S
  by_cases u : PL.up x ≤ 3 + 1
  · rw [and_iff_right u,Extension.flatten]
    rcases lt_or_ge (PL.up x) 3 with l|l
    · rw [old_slice B l,min_eq_left l.le,← H.carrier]
      rfl
    · rw [new_slice B l u,min_eq_right l,H.roof]
  · rw [iff_false_intro u,false_and,iff_false]
    rintro ⟨y,e⟩
    have h := (B.straighten.level y).2
    rw [e] at h
    exact u h

theorem poly : PL.Polyhedral (C.collared S) := by
  have p : H.band.toSurface.flat := by
    change PL.Polyhedral (range H.surface.pt)
    rw [H.carrier]
    exact C.poly H.flat H.inside
  rw [← H.straight]
  exact PL.Band.straight_flat p H.polygonal

end Fits
end Camera
def radius (p : Path) := (p.length : ℝ) + 1

def rim (R : Sketch) (p : Path) (I : Ink) := level (showAt I R) (radius p)

variable {R : Sketch} {p : Path} {A : Tape} {w : Web} {b : Bool}
  {I : Ink} {C : Camera (radius p)}

/-- Choose the chart using the boundary alone. The same chart works
for every carrier realizing this data, and for all its colored sections. -/
theorem choose (d : Curves R) (p : Path) :
    ∃ C : Camera (radius p), ∀ x ∈ rim R p all, 2*C.δ ≤ C.d x :=
  avoid (by unfold radius; positivity) (scale_wires (d.part _).1 _)

theorem rim_sub (I : Ink) : rim R p I ⊆ rim R p all :=
  image_mono (Shell.sub I R)

theorem prepare (D : Realization w b p R A)
    (clear : ∀ x ∈ rim R p all, 2*C.δ ≤ C.d x)
    (f : A.Fits I) (e : A.top I = showAt I R) : C.Fits (region A I) (rim R p I) := by
  obtain ⟨_,_,_,_,s,t⟩ := realize f e D.layers.length
  exact ⟨D.marked.flat I,scale_wires (D.wires.part I).1 _,fun x hx => s x hx,t,
    fun x hx => clear x (rim_sub I hx)⟩

theorem transfer (D : Realization w b p R A) :
    ∃ C : Camera (radius p), C.Fits (region A all) (rim R p all) := by
  obtain ⟨C,h⟩ := choose D.wires p
  exact ⟨C,prepare D h D.layers.full D.layers.outer⟩

theorem labels (D : Realization w b p R A) (H : C.Fits (region A all) (rim R p all))
    (i : Label w) :
    PL.Polygonal (C.diagram (rimAt R p i)) ∧
      C.diagram (rimAt R p i) ⊆ C.diagram (rim R p all) ∧
      ∀ x ∈ rimAt R p i, up (C.map x) = 3 := by
  have e : rimAt R p i ⊆ rim R p all := rim_sub (· = i.val)
  exact ⟨polygon (C.wires (scale_wires (D.wires.arc i.val).1 _)
    (e.trans (H.sub.trans H.inside))), image_mono (image_mono e),
    fun _ h => (H.iff_top.mp (e h)).2⟩

/-- The full half and its one-unit collar. The chart is injective even
on the ambient solid. Its top slice on the carrier is precisely the rim. -/
theorem planar_half (D : Realization w b p R A) :
    ∃ C : Camera (radius p),
      IsClosedEmbedding (fun x : solid (radius p) => C.map x.val) ∧
      IsClosedEmbedding (fun x : rim R p all => xy (C.map x.val)) ∧
      PL.Polygonal (C.diagram (rim R p all)) ∧
      PL.Polyhedral (C.map '' region A all) ∧
      (∀ x ∈ region A all, up (C.map x) = 3 ↔ x ∈ rim R p all) ∧
      PL.Polyhedral (C.collared (region A all)) ∧
      (∀ x ∈ C.collared (region A all), 1 ≤ up x ∧ up x ≤ 4) ∧
      (∀ t ∈ Icc (3:ℝ) 4, ∀ u, atLevel u t ∈ C.collared (region A all) ↔
        u ∈ C.diagram (rim R p all)) ∧
      (∃ B : PL.Band ∅ (C.diagram (rim R p all)) 3,
        range B.pt = C.map '' region A all ∧
        range B.straighten.pt = C.collared (region A all)) := by
  obtain ⟨C,H⟩ := transfer D
  exact ⟨C,C.embedding,H.plane_embedding,H.polygonal,C.poly H.flat H.inside,
    fun _ hx => by rw [H.iff_top,and_iff_right hx],
    H.poly, fun _ => C.positive_height H.inside, fun _ h _ => H.product h.1 h.2,
    H.band,H.carrier,H.straight⟩

end
end JFlat.Disk.Unbounded.Shell.Boundary
