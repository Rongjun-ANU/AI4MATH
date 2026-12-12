import HomologicalSnark.PolygonEmbedding
import HomologicalSnark.RotationGenus

/-! Six triangular sectors around a cubic vertex, including every open incident edge.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits Set Topology Convexity
open scoped unitInterval Simplicial OnePoint Classical
noncomputable section
namespace HomologicalSnark.Singular.OrientedPolygons.Fan
open Polygon PolygonSectors EmbeddingFaces

variable {V E F : Type} (ends : E → Fin 2 → V) (S : SideLists E F)

def start (s : Side E) := ends s.1 s.2

abbrev rev (s : Side E) := reverseDart E s

@[simp] theorem rev_rev (s : Side E) : rev (rev s) = s := by
  obtain ⟨e,i⟩ := s
  fin_cases i <;> rfl

theorem rim_reverse (s : Side E) (t : I) : rim ends (rev s) (σ t) = rim ends s t := by
  obtain ⟨e,i⟩ := s
  fin_cases i
  · rfl
  · change seg ends e (σ (σ t)) = seg ends e t
    rw [unitInterval.symm_symm]

def NoLoops : Prop := ∀ e, ends e 0 ≠ ends e 1

theorem start_ne (loops : NoLoops ends) (s : Side E) : start ends s ≠ start ends (rev s) := by
  obtain ⟨e,i⟩ := s
  fin_cases i
  · exact loops e
  · exact (loops e).symm

/-- The three outgoing darts in their cyclic order at a vertex. -/
structure Star (v : V) where
  dart : Fin 3 → Side E
  begins : ∀ i, start ends (dart i) = v
  unique : Function.Injective dart
  covers : ∀ s, start ends s = v → ∃ i, dart i = s
  turn : ∀ i, successor S (rev (dart i)) = dart (finRotate 3 i)

namespace Star
variable {ends S} {v : V} (a : Star ends S v)

def plusSlot (i : Fin 3) : Fin 6 := ⟨2 * i.val,by omega⟩
def minusSlot (i : Fin 3) : Fin 6 := ⟨2 * i.val + 1,by omega⟩

theorem rotate_plus (i : Fin 3) : finRotate 6 (plusSlot i) = minusSlot i := by
  fin_cases i <;> rfl

theorem rotate_minus (i : Fin 3) : finRotate 6 (minusSlot i) = plusSlot (finRotate 3 i) := by
  fin_cases i <;> rfl

def plus (i : Fin 3) (d u : I) : surface ends S :=
  sheet ends S (a.dart i) (σ (d * σ u)) (d * u)

def minus (i : Fin 3) (d u : I) : surface ends S :=
  sheet ends S (rev (a.dart i)) (σ (d * u)) (σ (d * σ u))

theorem plus_minus (i : Fin 3) (d : I) : a.plus i d 1 = a.minus i d 0 := by
  simp [plus,minus,sheet_rim,rim_reverse]

theorem minus_plus (i : Fin 3) (d : I) : a.minus i d 1 = a.plus (finRotate 3 i) d 0 := by
  simp [plus,minus,sheet_next,a.turn]

theorem plus_zero (i : Fin 3) (u : I) : a.plus i 0 u = embedGraph ends S (vtx ends v) := by
  have h := a.begins i
  unfold start at h
  simp [plus,sheet_rim,rim_start,h]

theorem minus_zero (i : Fin 3) (u : I) : a.minus i 0 u = embedGraph ends S (vtx ends v) := by
  rw [show a.minus i 0 u = a.minus i 0 0 by simp [minus],← plus_minus,plus_zero]

/-- The six sectors form a continuous closed disk, allowing arbitrary
boundary identifications. On each sector two barycentric coordinates give
the radial distance and angular parameter. -/
theorem starMap :
    ∃ g : C(disk,surface ends S),
      (∀ i d u, g (sector (plusSlot i) d u) = a.plus i d u) ∧
      ∀ i d u, g (sector (minusSlot i) d u) = a.minus i d u := by
  let m : Fin 6 → I → I → surface ends S :=
    ![a.plus 0,a.minus 0,a.plus 1,a.minus 1,a.plus 2,a.minus 2]
  have p (i : Fin 3) : m (plusSlot i) = a.plus i := by fin_cases i <;> rfl
  have q (i : Fin 3) : m (minusSlot i) = a.minus i := by fin_cases i <;> rfl
  have all (j : Fin 6) : (∃ i, plusSlot i = j) ∨ (∃ i, minusSlot i = j) := by
    fin_cases j <;> decide
  have cont (j : Fin 6) : Continuous (fun z : I × I => m j z.1 z.2) := by
    rcases all j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [p]
      have h : Continuous (fun z : I × I => (σ (z.1 * σ z.2),z.1 * z.2)) := by fun_prop
      unfold plus
      have hh := (continuous_sheet ends S (a.dart i)).comp h
      simp only [Function.comp_def] at hh
      exact hh
    · rw [q]
      have h : Continuous (fun z : I × I => (σ (z.1 * z.2),σ (z.1 * σ z.2))) := by fun_prop
      unfold minus
      have hh := (continuous_sheet ends S (rev (a.dart i))).comp h
      simp only [Function.comp_def] at hh
      exact hh
  have center (j : Fin 6) (u : I) : m j 0 u = m j 0 0 := by
    rcases all j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [p,plus_zero,plus_zero]
    · rw [q,minus_zero,minus_zero]
  have seam (j : Fin 6) (d : I) : m j d 1 = m (finRotate 6 j) d 0 := by
    rcases all j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [rotate_plus,p,q,plus_minus]
    · rw [rotate_minus,q,p,minus_plus]
  obtain ⟨g,h⟩ := PolygonSectors.descend (by decide : 0 < 6) m cont center seam
  exact ⟨g,fun i d u => by rw [h,p],fun i d u => by rw [h,q]⟩

/-- Polar coordinates for an individual sector. The two arguments are the
non-central barycentric coordinates. Their sum is the distance from the
center, so continuity there follows from the norm formula. -/
private def polar (j : Fin 6) (x y : ℝ) : ℂ :=
  (x + y) • ((Circle.exp (Real.pi -
    ((j.val : ℝ) + y / (x + y)) / 6 * (2 * Real.pi))) : ℂ)

private theorem norm_polar (j : Fin 6) (x y : ℝ) : ‖polar j x y‖ = |x + y| := by
  rw [polar,norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs]

private theorem polar_cont (j : Fin 6) :
    Continuous (fun p : ℝ × ℝ => polar j p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : p.1 + p.2 = 0
  · have eq : polar j p.1 p.2 = 0 := norm_eq_zero.mp (by rw [norm_polar,h,abs_zero])
    change Filter.Tendsto _ (𝓝 p) (𝓝 (polar j p.1 p.2))
    rw [eq,tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_polar]
    have hc : ContinuousAt (fun z : ℝ × ℝ => |z.1+z.2|) p := by fun_prop
    simpa only [ContinuousAt,h,abs_zero] using hc
  · unfold polar
    fun_prop (disch := assumption)

def coord (j : Fin 6) (x y : I) : OnePoint interiorDisk :=
  collapse interiorDisk (polar j x y)

theorem continuous_coord (j : Fin 6) : Continuous (fun p : I × I => coord j p.1 p.2) := by
  have h : Continuous (fun p : I × I => ((p.1 : ℝ),(p.2 : ℝ))) := by fun_prop
  have k := (continuous_collapse (U := interiorDisk) Metric.isOpen_ball).comp
    ((polar_cont j).comp h)
  simp only [Function.comp_def] at k
  exact k

theorem coord_out (j : Fin 6) (x y : I) (h : 1 ≤ (x : ℝ) + y) : coord j x y = ∞ := by
  apply collapse_outside
  simpa [interiorDisk,Metric.mem_ball,norm_polar,abs_of_nonneg
    (add_nonneg x.property.1 y.property.1)] using h

theorem coord_point (j : Fin 6) (d u : I) :
    coord j (d * σ u) (d * u) = collapse interiorDisk (PolygonSectors.point j d u) := by
  apply congrArg (collapse interiorDisk)
  have sum : (d : ℝ) * (1 - u) + (d : ℝ) * u = d := by ring
  unfold polar
  change ((d : ℝ) * ↑(σ u) + (d : ℝ) * u) •
    ((Circle.exp (Real.pi - ((j.val : ℝ) +
      ((d : ℝ) * u) / ((d : ℝ) * ↑(σ u) + (d : ℝ) * u)) / 6 *
      (2 * Real.pi))) : ℂ) = _
  rw [unitInterval.coe_symm_eq,sum]
  by_cases hd : (d : ℝ) = 0
  · simp [PolygonSectors.point,hd]
  rw [mul_div_cancel_left₀ _ hd]
  change _ = (d : ℝ) • ((Circle.exp (Real.pi -
    ((j.val : ℝ) + u) / (↑(6 : ℕ) : ℝ) * (2 * Real.pi))) : ℂ)
  norm_num

theorem coord_next (j : Fin 6) (d : I) :
    coord j 0 d = coord (finRotate 6 j) d 0 := by
  have h := coord_point j d 1
  have h' := coord_point (finRotate 6 j) d 0
  rw [point_next] at h
  simpa using h.trans h'.symm

theorem coord_zero (j : Fin 6) : coord j 0 0 = collapse interiorDisk 0 := by
  simp [coord,polar]

/-- Recover the two local sector parameters wherever the coordinate is finite. -/
theorem params (j : Fin 6) (x y : I) (finite : coord j x y ≠ ∞) :
    ∃ (d u : I), (d : ℝ) < 1 ∧ d * σ u = x ∧ d * u = y := by
  have lt : (x : ℝ) + y < 1 := lt_of_not_ge fun h => finite (coord_out j x y h)
  let d : I := ⟨(x : ℝ) + y, add_nonneg x.property.1 y.property.1, lt.le⟩
  have eq : (d : ℝ) = x + (y : ℝ) := rfl
  have ex : ∃ u : I, (d : ℝ) * u = y := by
    rcases d.property.1.eq_or_lt with h|h
    · exact ⟨0,by change _ * (0 : ℝ) = _; rw [mul_zero]; linarith [x.property.1,y.property.1]⟩
    · refine ⟨⟨(y : ℝ) / d,div_nonneg y.property.1 h.le,(div_le_one h).mpr
        (by linarith [x.property.1])⟩,?_⟩
      exact mul_div_cancel₀ _ h.ne'
  obtain ⟨u,hu⟩ := ex
  refine ⟨d,u,lt,Subtype.ext ?_,Subtype.ext hu⟩
  change (d : ℝ) * ↑(σ u) = _
  rw [unitInterval.coe_symm_eq]
  linarith

end Star
end HomologicalSnark.Singular.OrientedPolygons.Fan
