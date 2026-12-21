/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Polyhedra
import JFlat.CapDisk

namespace JFlat.PL
noncomputable section
open Set Topology JFlat.Disk

variable {U V W : Set Plane} {a b : ℝ}

def Surface.flat (s : Surface) := Polyhedral (range s.pt)

theorem Surface.join_flat {s t : Surface} {R : s.Dom → t.Dom → Prop} (h : s.touches t R)
    (hs : s.flat) (ht : t.flat) : (Surface.join h).flat := by
  have eq : range (join h).pt = range s.pt ∪ range t.pt := Set.ext (join_point h)
  unfold flat
  rw [eq]
  exact .join hs ht

theorem Surface.slide {s : Surface} (hs : s.flat) (h : ℝ) : (s.translate h).flat := by
  have eq : range (s.translate h).pt = axis h 1 '' range s.pt := by
    rw [← range_comp]
    have f : (s.translate h).pt = axis h 1 ∘ s.pt := by
      funext x
      change atLevel (xy (s.pt x)) (h + up (s.pt x)) = axis h 1 (s.pt x)
      simp [axis]
    rw [f]
    rfl
  unfold flat
  rw [eq]
  exact hs.axis_image h 1

theorem Surface.flip {s : Surface} (hs : s.flat) (h : ℝ) : (s.mirror h).flat := by
  have eq : range (s.mirror h).pt = axis h (-1) '' range s.pt := by
    rw [← range_comp]
    have f : (s.mirror h).pt = axis h (-1) ∘ s.pt := by
      funext x
      change atLevel (xy (s.pt x)) (h - up (s.pt x)) = axis h (-1) (s.pt x)
      simp [axis,sub_eq_add_neg]
    rw [f]
    rfl
  unfold flat
  rw [eq]
  exact hs.axis_image h (-1)

theorem cylinder_flat (hc : IsCompact U) (hu : Polygonal U) : (cylinder U hc).flat := by
  have eq : range (cylinder U hc).pt = liftSet atLevel U := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,z.1.property,_,z.2.property,rfl⟩
    · rintro ⟨p,hp,t,ht,rfl⟩
      exact ⟨(⟨p,hp⟩,⟨t,ht⟩),rfl⟩
  unfold Surface.flat
  rw [eq]
  exact prism hu

theorem Cap.flat (hc : IsCompact U) (hu : Polygonal U) :
    (Cap.filling U hc).toSurface.flat := by
  have eq : range (Cap.filling U hc).pt = liftSet triangle U := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      induction z using Quot.inductionOn with
      | _ y => exact ⟨_,y.1.property,_,y.2.property,rfl⟩
    · rintro ⟨p,hp,t,ht,rfl⟩
      exact ⟨Quot.mk _ (⟨p,hp⟩,⟨t,ht⟩),rfl⟩
  unfold Surface.flat
  rw [eq]
  exact fan hu

theorem Band.stack_flat {s : Band U V a} {t : Band V W b}
    (hs : s.toSurface.flat) (ht : t.toSurface.flat) : (s.stack t).toSurface.flat :=
  Surface.join_flat (s.contact t) hs (Surface.slide ht a)

theorem Band.straight_flat {s : Band U V a} (hs : s.toSurface.flat) (hv : Polygonal V) :
    s.straighten.toSurface.flat :=
  Band.stack_flat hs (cylinder_flat (s.roof ▸ s.toSurface.compact_slice a) hv)

def Move.polygonal {z : Patch} (m : Move z U) :=
  m.chart.core.flat ∧ Polygonal m.chart.outside

theorem Move.flat {z : Patch} {m : Move z U} (h : m.polygonal) :
    m.layer.toSurface.flat := by
  have move {S T : Set Plane} (e : S = T) (s : Band m.lower S 1) (hs : s.toSurface.flat) :
      (Eq.mp (congrArg (fun V => Band m.lower V 1) e) s).toSurface.flat := by
    subst T
    exact hs
  exact move m.upper m.chart.collar (Surface.join_flat m.chart.overlap h.1
    (cylinder_flat _ h.2))

namespace Plan
variable {w w' : Web} {p q : Path}

/-- Finiteness and flatness of faces are needed only on individual
routed templates. The other inputs are polygonal curves. -/
def tiled : {w : Web} → {p : Path} → {U : Set Plane} → Plan w p U → Prop
  | _,_,_,.terminal _ _ _ m _ => m.polygonal ∧ Polygonal m.lower
  | _,_,_,.extend _ _ m inner => m.polygonal ∧ inner.tiled

theorem built_flat (f : Plan w p U) (h : f.tiled) : f.build.2.toSurface.flat := by
  induction f with
  | terminal _ _ _ m c =>
    exact Band.stack_flat (Cap.flat c.compact h.2) (Move.flat h.1)
  | extend _ _ m inner ih =>
    exact Band.stack_flat (ih h.2) (Move.flat h.1)

theorem polyhedral_double (f : Plan w p U) (g : Plan w' q U) (hf : f.tiled) (hg : g.tiled)
    (hu : Polygonal U) : IsClosedEmbedding (f.double g).pt ∧
    Polyhedral (range (f.double g).pt) ∧
    (f.double g).toSurface.slice (f.build.1+1) = U :=
  ⟨(f.closed_double g).1,
    Band.stack_flat (Band.straight_flat (f.built_flat hf) hu)
      (Surface.flip (Band.straight_flat (g.built_flat hg) hu) _),
    (f.closed_double g).2.2.2⟩

end Plan

/-- A local polygonal drawing lemma, with no obligation about the
already constructed part of a movie. -/
structure PolygonAtlas where
  drawn : Web → Set Plane → Prop
  planar : ∀ {w U}, drawn w U → Polygonal U
  cap : ∀ {w : Web} {z : Patch} {U : Set Plane}, drawn w U → z.r.length = 2 → z.cap ≠ 0 →
    Support w z ([],[z.cap]) → ∃ m : Move z U, m.polygonal ∧ Polygonal m.lower ∧
      Nonempty (Circle m.lower)
  step : ∀ {w v : Web} {z : Patch} {U : Set Plane}, drawn w U → z.cap = 0 →
    Support w z (v,[]) → ∃ m : Move z U, m.polygonal ∧ drawn v m.lower

theorem PolygonAtlas.realize (A : PolygonAtlas) {w : Web} {p : Path} (h : Assembly w p)
    (u : A.drawn w U) : ∃ f : Plan w p U, f.tiled := by
  induction h generalizing U with
  | terminal a b c =>
    obtain ⟨m,v,k,⟨circle⟩⟩ := A.cap u a b c
    exact ⟨.terminal a b c m circle,v,k⟩
  | surround a b _ ih =>
    obtain ⟨m,v,d⟩ := A.step u a b
    obtain ⟨inner,hi⟩ := ih d
    exact ⟨.extend a b m inner,v,hi⟩

theorem PolygonAtlas.marked_double (A : PolygonAtlas) {w : Web} {p q : Path} {b : Bool}
    (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) (hq : q ∈ paths w b) (u : A.drawn w U) :
    ∃ (f : Plan w p U) (g : Plan w q U), IsClosedEmbedding (f.double g).pt ∧
      Polyhedral (range (f.double g).pt) ∧
      (f.double g).toSurface.slice (f.build.1+1) = U := by
  obtain ⟨f,hf⟩ := A.realize (marked_assembly hw hp) u
  obtain ⟨g,hg⟩ := A.realize (marked_assembly hw hq) u
  exact ⟨f,g,f.polyhedral_double g hf hg (A.planar u)⟩

end
end JFlat.PL
