/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Subdivision

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays
open scoped Classical

/-! A piecewise affine ambient change of coordinates suffices.
There is no triangulation of the target among the hypotheses. -/

namespace Chart
open Tri Sewn.Film
variable (L : XYZ ≃ₗ[ℝ] XYZ) (v : XYZ)

def apply (x : XYZ) := L x + v

theorem injective : Function.Injective (apply L v) :=
  fun _ _ e => L.injective (add_right_cancel e)

theorem line (a b : XYZ) (s : ℝ) :
    (1-s) • apply L v a + s • apply L v b = apply L v ((1-s) • a + s • b) := by
  simp only [apply,map_add,map_smul,smul_add]
  rw [add_add_add_comm,← add_smul,sub_add_cancel,one_smul]

theorem triangle (a b c : XYZ) (r s t : ℝ) :
    bary (apply L v a) (apply L v b) (apply L v c) r s t =
      L (bary a b c r s t) + (r+s+t) • v := by
  simp only [apply,bary,map_add,map_smul,smul_add,add_smul]
  rw [add_add_add_comm (r • L a),add_add_add_comm]

theorem independent {a b c : XYZ} (h : Independent a b c) :
    Independent (apply L v a) (apply L v b) (apply L v c) := by
  intro r s t e f
  rw [triangle,e,zero_smul,add_zero] at f
  exact h _ _ _ e (L.injective (by rw [f,map_zero]))

theorem simple {U : Piece} {d : ℤ} (a : Simplex U d) :
    Simplex (apply L v '' U) d := by
  cases a with
  | point x => rw [image_singleton]; exact .point _
  | @edge a b p =>
    have r : apply L v '' Sweep.line a b = Sweep.line (apply L v a) (apply L v b) := by
      ext x
      constructor
      · rintro ⟨_,⟨s,h,k,rfl⟩,rfl⟩
        exact ⟨s,h,k,(line _ _ _ _ _).symm⟩
      · rintro ⟨s,h,k,rfl⟩
        exact ⟨_,⟨s,h,k,rfl⟩,(line _ _ _ _ _).symm⟩
    rw [r]
    exact .edge ((injective L v).ne p)
  | @face a b c p =>
    have g (r s t : ℝ) (e : r+s+t = 1) :
        apply L v (bary a b c r s t) =
        bary (apply L v a) (apply L v b) (apply L v c) r s t := by
      rw [triangle,e,one_smul]; rfl
    have r : apply L v '' Sweep.region a b c =
        Sweep.region (apply L v a) (apply L v b) (apply L v c) := by
      ext x
      constructor
      · rintro ⟨_,⟨r,s,t,h,k,m,e,rfl⟩,rfl⟩
        exact ⟨r,s,t,h,k,m,e,g _ _ _ e⟩
      · rintro ⟨r,s,t,h,k,m,e,rfl⟩
        exact ⟨_,⟨r,s,t,h,k,m,e,rfl⟩,g _ _ _ e⟩
    rw [r]
    exact .face (independent L v p)

end Chart

variable {w : Web} {V : View w} {A B : Drawing V}

/-- The finite pieces are open simplices of a subdivision of the
source. On each, the map agrees with an affine isomorphism of space. -/
structure Piecewise (h : Reembed A B) where
  cells : List Piece
  covers : ∀ x, (cells.map fun U => Sweep.char U x).sum = Sweep.char A.mesh.support x
  finer : ∀ U ∈ cells, ∃ T ∈ A.mesh.pieces, U ⊆ T
  shapes : ∀ U ∈ cells, ∃ d, Simplex U d
  charts : ∀ U ∈ cells, ∃ (L : XYZ ≃ₗ[ℝ] XYZ) (v : XYZ), EqOn h.map (Chart.apply L v) U

def Piecewise.subdivide {h : Reembed A B} (p : Piecewise h) : Subdivision h where
  pieces := p.cells.attach.map fun u => (u.val,(p.shapes u.val u.property).choose)
  covers := by
    ext x
    simp only [multiplicity,List.map_map,Function.comp_def]
    rw [← p.covers]
    exact congrArg List.sum (by
      conv_rhs => rw [← List.attach_map_subtype_val p.cells,List.map_map]
      rfl)
  inside := by
    intro u m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact p.finer v.val v.property
  shape := by
    intro u m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact (p.shapes v.val v.property).choose_spec
  carried := by
    intro u m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨L,b,e⟩ := p.charts v.val v.property
    exact (image_congr e).symm ▸ Chart.simple L b (p.shapes v.val v.property).choose_spec

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
