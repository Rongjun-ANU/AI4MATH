/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Half

/-! The two halves use independently generated atlases. They share
only the specified web and its labels. -/
namespace JFlat.Disk.Spherical.Fixed
noncomputable section
open Set Topology Rays Radial Radial.Spatial

def seam (w : Web) (S T : PL.Surface) (x : S.Dom) (y : T.Dom) :=
  ∃ e ∈ edges w, ∃ z ∈ line (endpoints w e), S.pt x = (64:ℝ) • z ∧ T.pt y = (64:ℝ) • z

namespace Common
variable {w : Web} {a a' : Table} {ts ts' : Web} {d d' : Grid} {s s' : Soup} {n n' : Nat}
  (H : Common w a ts d s n) (G : Common w a' ts' d' s' n')

theorem intersection :
    range (H.half false).pt ∩ range (G.half true).pt = dilate 64 (drawing w) := by
  ext y
  constructor
  · rintro ⟨l,u⟩
    have v := l
    rw [H.half_range] at v
    rw [G.half_range] at u
    obtain ⟨x,hx,e⟩ := v
    obtain ⟨z,hz,k⟩ := u
    have p := H.elevation false hx
    have q := G.elevation true hz
    rw [e] at p
    rw [k] at q
    have b := p.unique q
    simp only [Fixed.height,Bool.false_eq_true,ite_false,ite_true] at b p
    have t : 64 - (n:ℝ) + radius a x = 64 := by
      linarith [(H.bounds hx).2,(G.bounds hz).2]
    rw [t] at p
    rw [← H.boundary false]
    exact ⟨l,p⟩
  · intro h
    exact ⟨((H.boundary false).symm ▸ h : y ∈
              range (H.half false).pt ∩ {z | Level (planes w) 64 z}).1,
      ((G.boundary true).symm ▸ h : y ∈
              range (G.half true).pt ∩ {z | Level (planes w) 64 z}).1⟩

theorem matched : (H.half false).touches (G.half true) (seam w (H.half false) (G.half true)) := by
  intro x y
  constructor
  · intro e
    have q : (H.half false).pt x ∈ range (H.half false).pt ∩ range (G.half true).pt :=
      ⟨⟨x,rfl⟩,y,e.symm⟩
    rw [H.intersection G] at q
    obtain ⟨z,⟨i,hi,hz⟩,k⟩ := q
    exact ⟨i,hi,z,hz,k.symm,e.symm.trans k.symm⟩
  · rintro ⟨_,_,_,_,u,v⟩; exact u.trans v.symm

def glued := PL.Surface.join (H.matched G)

theorem closed_pair :
    IsClosedEmbedding (H.glued G).pt ∧ (H.glued G).flat ∧
    range (H.glued G).pt = range (H.half false).pt ∪ range (G.half true).pt ∧
    range (H.half false).pt ∩ range (G.half true).pt = dilate 64 (drawing w) :=
  ⟨(H.glued G).embedded,PL.Surface.join_flat (H.matched G) (H.flat false) (G.flat true),
    Set.ext (PL.Surface.join_point (H.matched G)),H.intersection G⟩

end Common

variable {w : Web} {p q : Path} {b : Bool}

/-- Includes arbitrary pairs of different lengths and different
first moves, even if only one starts with a zip. -/
theorem marked_closure (hw : (w,b) ∈ marked) (hp : p ∈ paths w b) (hq : q ∈ paths w b) :
    ∃ (A : Atlas w p) (B : Atlas w q) (h : Aligned A) (g : Aligned B),
      IsClosedEmbedding (h.common.glued g.common).pt ∧
      (h.common.glued g.common).flat ∧
      range (h.common.glued g.common).pt =
        range (h.common.half false).pt ∪ range (g.common.half true).pt ∧
      range (h.common.half false).pt ∩ range (g.common.half true).pt =
        dilate 64 (drawing w) := by
  obtain ⟨A,h⟩ := marked_aligned hw hp
  obtain ⟨B,g⟩ := marked_aligned hw hq
  exact ⟨A,B,h,g,h.common.closed_pair g.common⟩

end
end JFlat.Disk.Spherical.Fixed
