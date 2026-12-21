/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.FoamHistory
import JFlat.CollarHomotopy
import JFlat.RetainedStack
import JFlat.RetainedFilm

/-! A derivation of a cellular Euler count records which actual subsets
are joined, where they meet, and which cellulation is used at each leaf.
This records the use of the Euler rules separately from the KR sum. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
noncomputable section
open Set Topology Rays Radial Roots Sewn MarkedInput

structure Retraction (S T : Piece) : Prop where
  subset : T ⊆ S
  deform : ∃ h : ℝ → XYZ → XYZ, Continuous (fun p : ℝ × XYZ => h p.1 p.2) ∧
    (∀ x, h 0 x = x) ∧ (∀ t ∈ Icc (0:ℝ) 1, MapsTo (h t) S S) ∧
    (∀ t, ∀ x ∈ T, h t x = x) ∧ h 1 '' S = T

/-- The core of the selected disk with its original height. -/
def pages {w : Web} {p : Path} {A : Atlas w p} (h : Aligned A) (V : View w)
    (f : ℕ → ℕ) (k : ℕ) :=
  PL.axis (h.common.baseHeight V) 1 '' h.keepPages V f k

theorem core {w : Web} {p : Path} {A : Atlas w p} (h : Aligned A) (V : View w)
    (b : Bordered A) (ds : List ℕ) (a : (h.body V b ds).Collared)
    {c : Paint} (F : (h.body V b ds).Color c) (k : ℕ) :
    Retraction ((h.body V b ds).retained F k) (pages h V F.property.1.choose k) := by
  let D := h.body V b ds
  have e : D.squeeze 1 '' D.retained F k = pages h V F.property.1.choose k := by
    rw [pages,← h.retained_pages V b ds F k,image_image]
    exact image_congr fun x hx => D.end_map (D.contained F k hx)
  rw [← e,D.retract a]
  exact ⟨inter_subset_left,D.squeeze,D.continuous_squeeze,D.squeeze_zero,
    fun _ ht => D.preserves_closed a F k ht,fun t _ m => D.stationary t m.2,D.retract a F k⟩

/-- The count uses the finite subcomplex, the pages of the original
disk, or the triangulated strip. Allow the two rigid vertical motions
and addition along the exact closed web section. -/
inductive Calculation : Piece → ℤ → Prop
  | mesh (M : Mesh) (S : Piece)
      (sub : S = {x | ∃ U ∈ M.pieces, closure U ⊆ S ∧ x ∈ closure U}) :
      Calculation S (M.euler S)
  | disk {w : Web} {p : Path} {A : Atlas w p} (h : Aligned A) (V : View w)
      (f : ℕ → ℕ) (k : ℕ) {S : Piece} (r : Retraction S (pages h V f k)) :
      Calculation S (Retain.pageEuler A.grid f k)
  | strip {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
      {P : Strip a j V W} (B : Film.Triangulated P) (T : Piece)
      (sub : ∃ L : Set Film.Cell, (∀ A ∈ L, A ∈ Film.scene a j) ∧
        T = {x | ∃ A ∈ L, x ∈ Film.Closed A}) : Calculation T (Film.realEuler (Film.scene a j) T)
  | move (e : XYZ ≃ₜ XYZ) (ax : ∃ c s, (s = 1 ∨ s = -1) ∧ ⇑e = PL.axis c s)
      {S : Piece} {n : ℤ} (m : Calculation S n) : Calculation (e '' S) n
  | join {S T : Piece} {n m : ℤ} {w : Web} {b : Bool} {V : View w}
      (D : Body V) (c : Paint) (k : ℕ) (hk : k < 3) (named : (w,b) ∈ Disk.marked)
      (tait : Exhaust.Tait w (hue c))
      (left : Calculation S n) (right : Calculation T m)
      (cut : S ∩ T = closure (D.traceSet c k)) :
      Calculation (S ∪ T) (n + m - webEuler w (hue c) k)

theorem film_count {a : Input} {j : ℕ} {V : View a.web[j]!} {W : View a.web[(j+1)%4]!}
    {P : Strip a j V W} (B : Film.Triangulated P) (F : Components P.regular → ℕ) (k : ℕ) :
    Calculation (band F (· ≠ k)) (Film.euler (Film.scene a j) (F ∘ P.face) k) := by
  rw [B.real_count]
  refine .strip B _ ⟨{A | A ∈ Film.scene a j ∧ F (P.face A.owner) ≠ k},fun _ m => m.1,?_⟩
  rw [B.retained]
  ext x
  simp [and_assoc]

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular
