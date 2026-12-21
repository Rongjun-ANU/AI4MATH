/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Collar
import JFlat.Supports

/-! A path of local charts gives a compact embedded surface with the
specified outer trace. The input at each step only concerns the
current disk and drawing. It has no reference to the deeper levels. -/
namespace JFlat.PL
noncomputable section
open Topology Set JFlat.Disk JFlat.Disk.Cells

abbrev Rim := {p : Plane // |p.1| + |p.2| = 1}

theorem rim_compact : IsCompact {p : Plane | |p.1| + |p.2| = 1} := by
  have h : IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  apply h.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const)
  intro p e
  change |p.1| + |p.2| = 1 at e
  exact ⟨abs_le.mp (by linarith [abs_nonneg p.2]),abs_le.mp (by linarith [abs_nonneg p.1])⟩

structure Circle (C : Set Plane) where
  draw : Rim → Plane
  cont : Continuous draw
  inj : Function.Injective draw
  image : Set.range draw = C

theorem Circle.compact {C : Set Plane} (c : Circle C) : IsCompact C := by
  let _ : CompactSpace Rim := isCompact_iff_compactSpace.mp rim_compact
  rw [← c.image]
  exact isCompact_range c.cont

structure Move (z : Patch) (U : Set Plane) where
  cell : Cell
  kind : model z = some cell
  chart : Chart cell.tile z.x.length
  upper : chart.trace 1 = U

def Move.lower {z : Patch} {U : Set Plane} (s : Move z U) := s.chart.trace 0

def Move.layer {z : Patch} {U : Set Plane} (s : Move z U) : Band s.lower U 1 :=
  Eq.mp (congrArg (fun V => Band s.lower V 1) s.upper) s.chart.collar

/-- In particular the inner movie sees the drawing obtained by the
current local replacement. There is no fixed drawing for a web. -/
inductive Plan : Web → Path → Set Plane → Type
  | terminal {w : Web} {z : Patch} {U : Set Plane} (last : z.r.length = 2) (h : z.cap ≠ 0)
      (face : Support w z ([],[z.cap])) (m : Move z U)
      (circle : Circle m.lower) : Plan w [z] U
  | extend {w v : Web} {z : Patch} {p : Path} {U : Set Plane} (empty : z.cap = 0) (face : Support w z (v,[]))
      (m : Move z U) (inner : Plan v p m.lower) : Plan w (z::p) U

variable {w : Web} {p : Path} {U : Set Plane}

def Plan.build : {w : Web} → {p : Path} → {U : Set Plane} →
    Plan w p U → Σ h : ℝ, Band ∅ U h
  | _,_,_,.terminal _ _ _ m circle => ⟨_,(Cap.filling m.lower circle.compact).stack m.layer⟩
  | _,_,_,.extend _ _ m inner => ⟨_,inner.build.2.stack m.layer⟩

theorem Plan.height (f : Plan w p U) : f.build.1 = (p.length:ℝ) + 1 := by
  induction f with
  | terminal => simp [build]
  | extend _ _ _ _ ih => simp [build,ih]

theorem Plan.assembly (f : Plan w p U) : Assembly w p := by
  induction f with
  | terminal a b c => exact .terminal a b c
  | extend a b _ _ ih => exact .surround a b ih

theorem Plan.embedding (f : Plan w p U) :
    IsClosedEmbedding f.build.2.pt ∧ f.build.2.toSurface.slice 0 = ∅ ∧
    f.build.2.toSurface.slice ((p.length:ℝ)+1) = U := by
  rw [← f.height]
  exact ⟨f.build.2.toSurface.embedded,f.build.2.bottom,f.build.2.roof⟩

/-- A local drawing lemma for each type of support suffices. In
particular it need not assume an embedded realization of a path. -/
structure Atlas where
  drawn : Web → Set Plane → Prop
  cap : ∀ {w : Web} {z : Patch} {U : Set Plane}, drawn w U → z.r.length = 2 → z.cap ≠ 0 →
    Support w z ([],[z.cap]) → ∃ m : Move z U, Nonempty (Circle m.lower)
  step : ∀ {w v : Web} {z : Patch} {U : Set Plane}, drawn w U → z.cap = 0 → Support w z (v,[]) →
    ∃ m : Move z U, drawn v m.lower

theorem Atlas.realize (A : Atlas) (h : Assembly w p) (u : A.drawn w U) :
    Nonempty (Plan w p U) := by
  induction h generalizing U with
  | terminal a b c =>
    obtain ⟨m,⟨circle⟩⟩ := A.cap u a b c
    exact ⟨.terminal a b c m circle⟩
  | surround a b _ ih =>
    obtain ⟨m,g⟩ := A.step u a b
    obtain ⟨inner⟩ := ih g
    exact ⟨.extend a b m inner⟩

theorem marked_tower (A : Atlas) {b : Bool} (hw : (w,b) ∈ marked)
    (hp : p ∈ paths w b) (u : A.drawn w U) :
    ∃ f : Plan w p U, IsClosedEmbedding f.build.2.pt ∧ f.build.2.toSurface.slice 0 = ∅ ∧
      f.build.2.toSurface.slice ((p.length:ℝ)+1) = U := by
  obtain ⟨f⟩ := A.realize (marked_assembly hw hp) u
  exact ⟨f,f.embedding⟩

end
end JFlat.PL
