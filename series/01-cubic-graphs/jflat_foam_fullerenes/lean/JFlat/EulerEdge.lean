/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.EulerSweep

namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
noncomputable section
open Rays Set Filter Topology
open scoped Classical

/-! A generic section of an open segment is a point over the
interior of its projected interval, and empty elsewhere. -/

def char (S : Piece) (x : XYZ) : ℤ := if x ∈ S then 1 else 0
def fiber (S : Piece) (t y : ℝ) : Piece := {x | x ∈ S ∧ height t x = y}

theorem cut (S : Piece) (t y : ℝ) : level (char S) t y = char (fiber S t y) := by
  ext x
  by_cases h : height t x = y <;> simp [char,level,fiber,h]

theorem open_band {S : Piece} (n : ℕ) (z : ℤ)
    (k : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a b : ℝ, a < b ∧
      ∀ y, (a < y ∧ y < b → Measure n (char (fiber S t y)) z) ∧
        ((fiber S t y).Nonempty → a < y ∧ y < b)) :
    Measure (n+1) (char S) (-z) := by
  rw [Measure]
  filter_upwards [k] with t h
  obtain ⟨a,b,r,l⟩ := h
  refine ⟨_,Jump.interval r z,fun y => ?_⟩
  rw [cut]
  split
  · exact (l y).1 ‹_›
  · rename_i d
    have p := not_nonempty_iff_eq_empty.mp (mt (l y).2 d)
    rw [p]
    convert zero n using 1
    ext x
    simp [char]

def line (a b : XYZ) : Piece :=
  {x | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = (1-t) • a + t • b}

theorem reverse (a b : XYZ) : line a b = line b a := by
  ext x
  constructor <;> rintro ⟨t,p,q,rfl⟩ <;>
    exact ⟨1-t,by linarith,by linarith,by rw [sub_sub_cancel,add_comm]⟩

theorem line_cut {a b : XYZ} {t : ℝ} (h : height t a < height t b) (y : ℝ) :
    (height t a < y ∧ y < height t b → ∃ p : XYZ, fiber (line a b) t y = {p}) ∧
    ((fiber (line a b) t y).Nonempty → height t a < y ∧ y < height t b) := by
  have k := sub_pos.mpr h
  constructor
  · rintro ⟨l,r⟩
    let u := (y-height t a)/(height t b-height t a)
    have f : u * (height t b-height t a) = y-height t a := div_mul_cancel₀ _ k.ne'
    refine ⟨(1-u) • a + u • b,?_⟩
    ext x
    constructor
    · rintro ⟨⟨v,_,_,rfl⟩,e⟩
      simp only [map_add,map_smul,smul_eq_mul] at e
      have g : v = u := mul_right_cancel₀ k.ne' (by linarith)
      rw [g]
      rfl
    · rintro rfl
      refine ⟨⟨u,div_pos (sub_pos.mpr l) k,(div_lt_one k).mpr (by linarith),rfl⟩,?_⟩
      simp only [map_add,map_smul,smul_eq_mul]
      linarith
  · rintro ⟨_,⟨v,p,q,rfl⟩,rfl⟩
    simp only [map_add,map_smul,smul_eq_mul]
    constructor
    · linarith [mul_pos p k]
    · linarith [mul_pos (sub_pos.mpr q) k]

theorem vertex (n : ℕ) (a : XYZ) : Measure n (char {a}) 1 := by
  convert point n a using 1
  ext x
  by_cases h : x = a <;> simp [char,h]

theorem edge (n : ℕ) {a b : XYZ} (d : a ≠ b) : Measure (n+1) (char (line a b)) (-1) := by
  apply open_band
  filter_upwards [separates d] with t h
  obtain ⟨a',b',r,e⟩ : ∃ a' b' : XYZ, height t a' < height t b' ∧ line a b = line a' b' := by
    rcases lt_or_gt_of_ne h with k|k
    · exact ⟨a,b,k,rfl⟩
    · exact ⟨b,a,k,reverse _ _⟩
  rw [e]
  refine ⟨_,_,r,fun y => ⟨fun k => ?_,(line_cut r y).2⟩⟩
  obtain ⟨x,m⟩ := (line_cut r y).1 k
  rw [m]
  exact vertex n x

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Sweep
