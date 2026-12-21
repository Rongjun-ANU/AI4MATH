/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Tower

/-! Straighten a top collar by appending a product band. Glue two
independently constructed representatives along a common planar trace
after reflecting the second in height. -/
namespace JFlat.PL
noncomputable section
open Topology Set

namespace Surface
theorem compact_slice (s : Surface) (z : ℝ) : IsCompact (s.slice z) := by
  have h : IsClosed {u : s.Dom | up (s.pt u) = z} := by
    exact isClosed_eq s.cont.snd.snd continuous_const
  have e : s.slice z = (xy ∘ s.pt) '' {u : s.Dom | up (s.pt u) = z} := by
    ext p
    constructor
    · rintro ⟨x,eq⟩
      exact ⟨x,congrArg up eq,congrArg xy eq⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,by change up (s.pt x) = z at hx; rw [← hx]; rfl⟩
  rw [e]
  exact h.isCompact.image (s.cont.fst.prodMk s.cont.snd.fst)

def mirror (s : Surface) (h : ℝ) : Surface where
  Dom := s.Dom
  pt x := atLevel (xy (s.pt x)) (h - up (s.pt x))
  cont := s.cont.fst.prodMk (s.cont.snd.fst.prodMk (continuous_const.sub s.cont.snd.snd))
  inj := by
    intro x y e
    simp only [atLevel,xy,up,Prod.mk.injEq] at e
    exact s.inj (Prod.ext e.1 (Prod.ext e.2.1 (sub_right_inj.mp e.2.2)))

theorem mirror_slice (s : Surface) (h z : ℝ) :
    (s.mirror h).slice (h - z) = s.slice z := by
  ext u
  change (∃ x : s.Dom, atLevel (xy (s.pt x)) (h-up (s.pt x)) = atLevel u (h-z)) ↔
    ∃ x, s.pt x = atLevel u z
  simp [atLevel,xy,up,Prod.ext_iff]

end Surface

namespace Band

variable {U V : Set Plane} {h : ℝ}
def product (u : IsCompact U) : Band U U 1 where
  toSurface := cylinder U u
  level x := x.2.property
  positive := zero_lt_one
  bottom := cylinder_slice U u ⟨le_rfl,zero_le_one⟩
  roof := cylinder_slice U u ⟨zero_le_one,le_rfl⟩

def reflect (a : Band U V h) : Band V U h where
  toSurface := a.toSurface.mirror h
  positive := a.positive
  level := by
    intro x
    change 0 ≤ h - up (a.pt x) ∧ h - up (a.pt x) ≤ h
    exact ⟨sub_nonneg.mpr (a.level x).2,sub_le_self _ (a.level x).1⟩
  bottom := by simpa only [sub_self] using (a.toSurface.mirror_slice h h).trans a.roof
  roof := by simpa only [sub_zero] using (a.toSurface.mirror_slice h 0).trans a.bottom

def straighten (a : Band U V h) : Band U V (h+1) :=
  a.stack (product (a.roof ▸ a.toSurface.compact_slice h))

/-- Every positive level of the appended collar has exactly the top
trace of the original band, including the new boundary level. -/
theorem product_near_roof (a : Band U V h) {z : ℝ} (hz : 0 < z) (le : z ≤ 1) :
    a.straighten.toSurface.slice (h+z) = V := by
  have hv : IsCompact V := a.roof ▸ a.toSurface.compact_slice h
  refine (Surface.join_slice (a.contact (product hv)) (h+z)).trans ?_
  rw [Surface.translated_slice]
  have p : (product hv).toSurface.slice z = V := cylinder_slice _ hv ⟨hz.le,le⟩
  rw [p]
  apply union_eq_right.mpr
  rintro u ⟨x,e⟩
  have he : up (a.pt x) = h+z := congrArg up e
  exact False.elim (by linarith [(a.level x).2])

end Band

namespace Plan
variable {w w' : Web} {p q : Path} {U : Set Plane}

def double (f : Plan w p U) (g : Plan w' q U) :
    Band ∅ ∅ ((f.build.1+1)+(g.build.1+1)) :=
  f.build.2.straighten.stack g.build.2.straighten.reflect

theorem closed_double (f : Plan w p U) (g : Plan w' q U) :
    IsClosedEmbedding (double f g).pt ∧
    (double f g).toSurface.slice 0 = ∅ ∧
    (double f g).toSurface.slice ((f.build.1+1)+(g.build.1+1)) = ∅ ∧
    (double f g).toSurface.slice (f.build.1+1) = U := by
  refine ⟨(double f g).toSurface.embedded,(double f g).bottom,(double f g).roof,?_⟩
  let a := f.build.2.straighten
  let b := g.build.2.straighten.reflect
  refine (Surface.join_slice (a.contact b) _).trans ?_
  rw [← a.entire_join b,a.roof,union_self]

end Plan
end
end JFlat.PL
