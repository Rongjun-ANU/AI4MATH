/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.RimSeams

/-! Compare the actual colors at every common regular point. For
the reverse implication a single regular point per edge suffices. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Rays Radial Radial.Spatial

variable {w : Web} {p q : Path} {A : Atlas w p} {B : Atlas w q}
  {e : Nat} {z : XYZ} {b : Bool}
namespace Aligned
variable (h : Aligned A) (o : Bool)

theorem on_edge (he : e ∈ edges w) (hz : z ∈ line (endpoints w e))
    (hy : (64:ℝ) • z ∈ h.common.regularAt o) (f : h.Parts o → Nat) :
    f (atom hy) = h.trace o f e := by
  obtain ⟨x,t,_,i,tag,k⟩ := h.common.hit o he hz
  have eq : (h.common.half o).pt x = (64:ℝ) • z := t
  have u : h.common.spatial.surface.pt x ∈ regular (coords A) A.grid := by
    rw [h.common.spatial.complement,← h.common.spatial.image]
    exact ⟨⟨x,rfl⟩,fun g => hy.2 ⟨x,g,eq⟩⟩
  obtain ⟨j,m⟩ := u
  have y : h.common.spatial.surface.pt x ∈ polygon (coords A) i := ⟨x.val,k,rfl⟩
  have same := h.placed.cells.down A.checked.components.physical j i
    (h.common.spatial.overlap m y)
  have point := h.at_point o j x m
  rw [same,eq] at point
  have edge := h.ink_trace o f _ tag
  change h.inks o #[] f (A.grid.owner i.val) = h.trace o f e at edge
  rw [← edge]
  simp only [inks,paint,dite_eq_left (h.placed.cells.owners _ i.property),Function.comp_apply]
  exact congrArg f (Subtype.ext point.symm)

theorem determined_by (c : Paint) {f g : h.Parts o → Nat}
    (a : h.Admissible o c f) (b : h.Admissible o c g) : f = g := by
  have e : f ∘ h.regions o = g ∘ h.regions o :=
    (determined A.checked.components ((h.extends_iff o f).mp a).1).trans
      (determined A.checked.components ((h.extends_iff o g).mp b).1).symm
  exact (h.regions o).surjective.injective_comp_right e

end Aligned

structure Cut (h : Aligned A) (g : Aligned B) : Prop where
  first : Bordered A
  second : Bordered B
  full : Exhaust.Exact w (enumerate w).toList

theorem marked_cut (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) (hq : q ∈ paths w b)
    (h : Aligned A) (g : Aligned B) : Cut h g :=
  ⟨marked_border hw hp A,marked_border hw hq B,Exhaust.all_eight hw⟩

namespace Cut
variable {h : Aligned A} {g : Aligned B} (M : Cut h g)

abbrev Whole (h : Aligned A) (g : Aligned B) := Components (h.common.joinedRegular g.common)
abbrev IsColor (h : Aligned A) (g : Aligned B) := Whole h g → Nat

include M in
theorem cover :
    Cover (h.common.regularAt false) (g.common.regularAt true)
      (h.common.joinedRegular g.common) :=
  h.common.cover g.common M.first M.second

def left (F : IsColor h g) := F ∘ push M.cover.inl
def right (F : IsColor h g) := F ∘ push M.cover.inr

/-- No boundary condition. Only triple-line tests on restrictions. -/
def valid (F : IsColor h g) := h.legal false (M.left F) ∧ g.legal true (M.right F)

abbrev Coloring := {F // M.valid F}
abbrev Labeling (w : Web) := {c // c ∈ (enumerate w).toList}

def fits (F : IsColor h g) (c : Paint) :=
  h.Admissible false c (M.left F) ∧ g.Admissible true c (M.right F)

theorem agree (F : IsColor h g) (he : e ∈ edges w) :
    h.trace false (M.left F) e = g.trace true (M.right F) e := by
  rw [← h.on_edge false he (middle_mem _) (h.common.midpoint false M.first he),
    ← g.on_edge true he (middle_mem _) (g.common.midpoint true M.second he)]
  rw [left,right,Function.comp_apply,Function.comp_apply,push_atom,push_atom]

theorem restriction (F : M.Coloring) : ∃! c : Labeling w, M.fits F.val c.val := by
  obtain ⟨c,hc,t⟩ := M.full.complete _ (h.traced false _ M.first F.property.1)
  have a := (h.legal_iff false _ M.first c).mpr
    ⟨F.property.1,fun _ he => (t _ he).symm⟩
  have r := (g.legal_iff true _ M.second c).mpr
    ⟨F.property.2,fun _ he => (M.agree _ he).symm.trans (t _ he).symm⟩
  refine ⟨⟨c,hc⟩,⟨a,r⟩,fun d hd => Subtype.ext ?_⟩
  apply List.inj_on_of_nodup_map M.full.distinct d.property hc
  exact List.map_congr_left fun i hi =>
    (((h.legal_iff false _ M.first d.val).mp hd.1).2 i hi).symm.trans (t _ hi).symm

theorem paste {c : Paint} {f : h.Parts false → Nat} {k : g.Parts true → Nat}
    (hf : h.Admissible false c f) (hk : g.Admissible true c k) :
    ∃! F : IsColor h g, M.left F = f ∧ M.right F = k := by
  let _ : Finite (h.Parts false) := h.finite_parts false
  let _ : Finite (g.Parts true) := g.finite_parts true
  have l := ((h.legal_iff false _ M.first _).mp hf).2
  have r := ((g.legal_iff true _ M.second _).mp hk).2
  apply M.cover.paste
  intro x hx hy
  have a : x ∈ range (h.common.half false).pt ∩ range (g.common.half true).pt :=
    ⟨hx.1,hy.1⟩
  rw [h.common.intersection] at a
  obtain ⟨z,⟨e,he,u⟩,rfl⟩ := a
  rw [h.on_edge false he u hx f,g.on_edge true he u hy k,l _ he,r _ he]

theorem unique {F G : IsColor h g} {c : Paint} (u : M.fits F c) (v : M.fits G c) :
    F = G :=
  M.cover.same (h.determined_by false c u.1 v.1) (g.determined_by true c u.2 v.2)

def boundary (F : M.Coloring) : Labeling w := (M.restriction F).exists.choose

theorem restricts (F : M.Coloring) : M.fits F.val (M.boundary F).val :=
  (M.restriction F).exists.choose_spec

theorem injective : Function.Injective M.boundary := by
  intro F G eq
  have u := M.restricts F
  rw [eq] at u
  exact Subtype.ext (M.unique u (M.restricts G))

end Cut
end
end JFlat.Disk.Spherical.Fixed
