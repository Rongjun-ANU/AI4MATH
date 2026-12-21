/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Perspective
import JFlat.GlobalPL

/-! Use the same planar drawing for every path at a fixed marked
corner. Only the final boundary reaches the plane. The added collar
is the literal product of that drawing with a unit interval. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays

def View.diagram {w : Web} (V : View w) : Set PL.Plane :=
  (PL.xy ∘ V.project) '' dilate 64 (drawing w)

namespace Common
variable {w : Web} {a : Table} {ts : Web} {d : Radial.Grid} {s : Soup} {n : Nat}
  (H : Common w a ts d s n) (V : View w)

theorem gap_pos (x : (H.half false).Dom) : 0 < V.gap ((H.half false).pt x) :=
  V.positive (H.depth_level false x) (H.depth_side false x)

def belowPlane : PL.Surface where
  Dom := (H.half false).Dom
  pt := V.project ∘ (H.half false).pt
  cont := V.cont (H.half false).cont (H.gap_pos V)
  inj := fun x y h => (H.half false).inj (V.faithful (H.gap_pos V x) (H.gap_pos V y) h)

theorem plane_side (x : (H.half false).Dom) :
    PL.up ((H.belowPlane V).pt x) ≤ 0 := by
  have k := V.low (H.depth_level false x) (H.depth_pos false x).le
  have q : H.depth false x ≤ 64 := H.depth_side false x
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (k.trans q)) (H.gap_pos V x).le

theorem plane_top (x : (H.half false).Dom) :
    PL.up ((H.belowPlane V).pt x) = 0 ↔ (H.half false).pt x ∈ dilate 64 (drawing w) := by
  change (V.floor ((H.half false).pt x) - 64) / V.gap ((H.half false).pt x) = 0 ↔ _
  rw [div_eq_zero_iff,or_iff_left (H.gap_pos V x).ne',sub_eq_zero]
  have k := V.low (H.depth_level false x) (H.depth_pos false x).le
  have q : H.depth false x ≤ 64 := H.depth_side false x
  constructor
  · intro e
    have a : H.depth false x = 64 := le_antisymm q (e ▸ k)
    rw [← H.boundary false]
    exact ⟨⟨x,rfl⟩,a ▸ H.depth_level false x⟩
  · intro t
    refine le_antisymm (k.trans q) ?_
    obtain ⟨z,hz,e⟩ := t
    rw [← e]
    exact V.web hz

theorem plane_slice : (H.belowPlane V).slice 0 = V.diagram := by
  ext u
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(H.plane_top V x).mp (congrArg PL.up hx),congrArg PL.xy hx⟩
  · rintro ⟨z,hz,rfl⟩
    have m := hz
    rw [← H.boundary false] at m
    obtain ⟨x,rfl⟩ := m.1
    have e := (H.plane_top V x).mpr hz
    exact ⟨x,by rw [← e]; rfl⟩

include H in
theorem plane_injective : InjOn (PL.xy ∘ V.project) (dilate 64 (drawing w)) := by
  rintro x hx y hy eq
  have a := hx
  have b := hy
  rw [← H.boundary false] at a b
  obtain ⟨u,rfl⟩ := a.1
  obtain ⟨v,rfl⟩ := b.1
  have a' := congrArg Prod.fst eq
  have b' := congrArg Prod.snd eq
  exact V.faithful (H.gap_pos V u) (H.gap_pos V v) (Prod.ext a'
    (Prod.ext b' (((H.plane_top V u).mpr hx).trans
      ((H.plane_top V v).mpr hy).symm)))

theorem raise :
    ∃ h : ℝ, 0 < h ∧ ∀ x, 0 < h + PL.up ((H.belowPlane V).pt x) := by
  obtain ⟨c,b⟩ := (isCompact_range (H.belowPlane V).cont.snd.snd).bddBelow
  refine ⟨max 1 (1-c),zero_lt_one.trans_le (le_max_left _ _),fun x => ?_⟩
  have k : c ≤ PL.up ((H.belowPlane V).pt x) := b (mem_range_self x)
  linarith [le_max_right (1:ℝ) (1-c)]

def baseHeight := (H.raise V).choose

def slab : PL.Band ∅ V.diagram (H.baseHeight V) where
  toSurface := (H.belowPlane V).translate (H.baseHeight V)
  positive := (H.raise V).choose_spec.1
  level x := ⟨((H.raise V).choose_spec.2 x).le,add_le_of_nonpos_right (H.plane_side V x)⟩
  bottom := by
    apply eq_empty_of_forall_notMem
    rintro u ⟨x,hx⟩
    have e : H.baseHeight V + PL.up ((H.belowPlane V).pt x) = 0 := congrArg PL.up hx
    exact ((H.raise V).choose_spec.2 x).ne' e
  roof := by
    simpa only [add_zero] using
      ((H.belowPlane V).translated_slice (H.baseHeight V) 0).trans (H.plane_slice V)

end Common

variable {w : Web} {b : Bool}

theorem reflected_bands {U : Set PL.Plane} {h k : ℝ}
    (A : PL.Band ∅ U h) (B : PL.Band ∅ U k) :
    let C := A.straighten.stack B.straighten.reflect
    IsClosedEmbedding C.pt ∧ C.toSurface.slice 0 = ∅ ∧
    C.toSurface.slice ((h+1)+(k+1)) = ∅ ∧ C.toSurface.slice (h+1) = U := by
  refine ⟨PL.Surface.embedded _,PL.Band.bottom _,PL.Band.roof _,?_⟩
  let R := B.straighten.reflect
  refine (PL.Surface.join_slice (A.straighten.contact R) _).trans ?_
  rw [← A.straighten.entire_join R,A.straighten.roof,union_self]

theorem marked_planar (hw : (w,b) ∈ marked) :
    ∃ V : View w, ∀ p ∈ paths w b, ∃ (A : Atlas w p) (h : Aligned A),
      InjOn (PL.xy ∘ V.project) (dilate 64 (drawing w)) ∧
      (h.common.belowPlane V).slice 0 = V.diagram ∧
      (∀ z : ℝ, 0 < z → z ≤ 1 →
        (h.common.slab V).straighten.toSurface.slice (h.common.baseHeight V+z) = V.diagram) ∧
      ∀ q ∈ paths w b, ∃ (B : Atlas w q) (g : Aligned B),
        let C := (h.common.slab V).straighten.stack (g.common.slab V).straighten.reflect
        IsClosedEmbedding C.pt ∧ C.toSurface.slice 0 = ∅ ∧
        C.toSurface.slice ((h.common.baseHeight V+1)+(g.common.baseHeight V+1)) = ∅ ∧
        C.toSurface.slice (h.common.baseHeight V+1) = V.diagram := by
  obtain ⟨V⟩ := View.marked_view hw
  refine ⟨V,fun p hp => ?_⟩
  obtain ⟨A,h⟩ := marked_aligned hw hp
  refine ⟨A,h,h.common.plane_injective V,h.common.plane_slice V,
    fun _ z u => (h.common.slab V).product_near_roof z u,fun q hq => ?_⟩
  obtain ⟨B,g⟩ := marked_aligned hw hq
  exact ⟨B,g,reflected_bands _ _⟩

end
end JFlat.Disk.Spherical.Fixed
