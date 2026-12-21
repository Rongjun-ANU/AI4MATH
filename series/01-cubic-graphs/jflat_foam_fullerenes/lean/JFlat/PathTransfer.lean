/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PathEuler
import JFlat.Weights

/-! The unbounded coordinate formula. A choice of inverse square roots is
part of the field data. The three exponents have the missing-pigment order
used by the manuscript and by the executable disk record. -/
namespace JFlat.Disk.Unbounded
noncomputable section
open Exhaust Cells FaceDegree

structure Specialization (K : Type) [Field K] where
  x : ℕ → K
  inv : ℕ → K
  square : ∀ k : ℕ, k < 3 → inv k ^ 2 * (x ((k+1)%3) + x ((k+2)%3)) = 1

variable {w : Web} {b : Bool} {p : Path} {c : Paint} {f : ℕ → ℕ}
  {K : Type} [Field K]

namespace Specialization
variable (s : Specialization K)

theorem nonzero (i : ℕ) (h : i < 3) : s.inv i ≠ 0 := by
  intro bad
  have t := s.square i h
  simp [bad] at t

def surface (n : ℕ → ℤ) : K :=
  s.inv 0 ^ n 0 * s.inv 1 ^ n 1 * s.inv 2 ^ n 2

theorem surface_add (n m : ℕ → ℤ) :
    s.surface (fun i => n i + m i) = s.surface n * s.surface m := by
  simp only [surface,zpow_add₀ (s.nonzero 0 (by decide)),zpow_add₀ (s.nonzero 1 (by decide)),
    zpow_add₀ (s.nonzero 2 (by decide))]
  ac_rfl

def marks (tags ds : List ℕ) := ((tags.zip ds).map fun a => s.x a.1 ^ a.2).prod

theorem marks_append {u v ds : List ℕ} (h : u.length ≤ ds.length) :
    s.marks (u ++ v) ds =
      s.marks u (ds.take u.length) * s.marks v (ds.drop u.length) := by
  have eq : u.length = (ds.take u.length).length := by simp [Nat.min_eq_left h]
  unfold marks
  rw [← List.prod_append,← List.map_append,← List.zip_append eq,List.take_append_drop]

def coordinate (p : Path) (c : Paint) (ds : List ℕ) : K :=
  match sewn p c with
  | none => 0
  | some (χ,tags) => s.surface (fun i => χ[i]!) * s.marks tags.toList ds

def factor (z : Patch) (c : Paint) (ds : List ℕ) : K :=
  s.surface (totalChange z c) * s.marks ((dotLabels z).map (hue c)) ds

def product (c : Paint) : Path → List ℕ → K
  | [],_ => 1
  | z::p,ds => s.factor z c (ds.take (dotLabels z).length) *
      product c p (ds.drop (dotLabels z).length)

theorem product_eq (p : Path) (ds : List ℕ) (length : (p.flatMap dotLabels).length = ds.length) :
    s.product c p ds =
      s.surface (fun i => (p.map fun z => totalChange z c i).sum) *
      s.marks ((p.flatMap dotLabels).map (hue c)) ds := by
  induction p generalizing ds with
  | nil => simp [product,surface,marks]
  | cons z p ih =>
    rw [List.flatMap_cons,List.length_append] at length
    have le : ((dotLabels z).map (hue c)).length ≤ ds.length := by simp [← length]
    have lower : (p.flatMap dotLabels).length = (ds.drop (dotLabels z).length).length := by
      rw [List.length_drop,← length]
      omega
    simp only [product,factor,ih _ lower,List.map_cons,List.sum_cons,surface_add,
      List.flatMap_cons,List.map_append,marks_append s le,List.length_map]
    ac_rfl

theorem success (a : Complete w b p) (t : Tait w (hue c)) (h : Passes p (hue c))
    (ds : List ℕ) (length : (p.flatMap dotLabels).length = ds.length) :
    s.coordinate p c ds = s.product c p ds := by
  rw [s.product_eq p ds length]
  simp only [coordinate,sewn,(a.accepts_iff t).mpr h,↓reduceIte,surface,
    a.euler_sum t h (k:=0) (by decide),a.euler_sum t h (k:=1) (by decide),
    a.euler_sum t h (k:=2) (by decide)]
  rfl

theorem failure (a : Complete w b p) (t : Tait w (hue c)) (h : ¬Passes p (hue c))
    (ds : List ℕ) : s.coordinate p c ds = 0 := by
  rw [coordinate,(a.fails t h).2]

end Specialization

def atCube (r : Roots K) : Specialization K where
  x n := r.w ^ n
  inv n := r.w ^ n
  square := by
    intro k h
    have g : r.w ^ (2 : ℕ) = r.w + 1 := by rw [pow_two,r.square]
    have h₀ := r.inverse_squares
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
    · simpa [g] using h₀.1
    · simpa [g,add_comm] using h₀.2.1
    · simpa [g] using h₀.2.2

theorem cube_coordinate (r : Roots K) (p : Path) (c : Paint) (ds : List ℕ) :
    (atCube r).coordinate p c ds = r.val (Word.mk p ds |>.value c) := by
  rw [r.weight]
  unfold Specialization.coordinate
  cases h : sewn p c with
  | none => rfl
  | some u =>
    obtain ⟨χ,tags⟩ := u
    have g : r.w ^ (2 : ℕ) = r.w + 1 := by rw [pow_two,r.square]
    simp only [atCube,Specialization.surface,Specialization.marks,pow_zero,pow_one,g,
      Roots.fieldValue,Roots.dotsValue,Nat.cast_one]

/-- A single boundary representative works at all field points and for
all dotted words. The local tests use the original (unbounded) assignment.
The facet statement is on the quotient by the continued sheets. -/
theorem completed_coordinate (a : Complete w b p) (t : Tait w f) :
    ∃ c, (∀ e ∈ edges w, hue c e = f e) ∧
      (Passes p f ↔ ∃! g, Agrees w p c g) ∧
      (Passes p f ↔ ∀ z ∈ p, ∃ q, model z = some q ∧ q.fits c = true) ∧
      ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
        2 * (ds.sum : ℤ) - (euler p c 0 + euler p c 1 + euler p c 2) = (Word.mk p ds).deg ∧
        (Passes p f → ∀ s : Specialization K, s.coordinate p c ds = s.product c p ds) ∧
        (¬Passes p f → (¬∃ g, Agrees w p c g) ∧ ∀ s : Specialization K,
          s.coordinate p c ds = 0) := by
  obtain ⟨c,read,tc,pass⟩ := a.paint t
  refine ⟨c,read,pass.trans (a.extension tc),pass.trans (a.cells tc),?_⟩
  intro ds hd
  have len := Spherical.Schedule.exponents hd
  have deg := a.degree tc ds
  exact ⟨deg.1,fun h s => s.success a tc (pass.mp h) ds (deg.2.trans len.symm),
    fun h => ⟨(a.fails tc (mt pass.mpr h)).1,fun s => s.failure a tc (mt pass.mpr h) ds⟩⟩

end
end JFlat.Disk.Unbounded
