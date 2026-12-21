/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

/-! Cone on the six edges of a tetrahedron in the affine hyperplane
sum x_i = 1. The apex is the barycenter. Pages are parametrized by
nonnegative weights on at most two of the four corners. -/
namespace JFlat.PL.Tetra
open Finset
abbrev Corner := Fin 4
abbrev Coord (K : Type) := Corner → K

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def valid (p : Coord K) := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ 1
def supported (s : Finset Corner) (p : Coord K) := ∀ i ∉ s, p i = 0
def thin (s : Finset Corner) := ∃ i, i ∉ s
def depth (p : Coord K) := (1 - ∑ i, p i) / 4
def cone (p : Coord K) : Coord K := fun i => depth p + p i
def region (s : Finset Corner) (z : Coord K) :=
  ∃ p, valid p ∧ supported s p ∧ cone p = z

theorem two_thin : ∀ i j : Corner, thin {i,j} := by
  unfold thin
  decide

theorem depth_nonneg {p : Coord K} (h : valid p) : 0 ≤ depth p := by
  unfold depth
  linarith [h.2]

theorem in_tetrahedron {p : Coord K} (h : valid p) :
    (∀ i, 0 ≤ cone p i) ∧ (∑ i, cone p i) = 1 := by
  refine ⟨fun i => add_nonneg (depth_nonneg h) (h.1 i),?_⟩
  simp [cone,Finset.sum_add_distrib,depth,Corner]
  linarith

theorem boundary {s : Finset Corner} {p : Coord K}
    (t : thin s) (v : valid p) (h : supported s p) :
    (∃ i, cone p i = 0) ↔ (∑ i, p i) = 1 := by
  constructor
  · rintro ⟨i,e⟩
    unfold cone depth at e
    linarith [v.2,v.1 i]
  · intro one
    obtain ⟨i,hi⟩ := t
    exact ⟨i,by simp [cone,depth,one,h i hi]⟩

/-- Recover the barycentric weights without choosing a preferred face. -/
theorem unique {s t : Finset Corner} {p q : Coord K}
    (a : thin s) (b : thin t) (v : valid p) (w : valid q)
    (hp : supported s p) (hq : supported t q) (e : cone p = cone q) : p = q := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  have ei := congrFun e i
  have ej := congrFun e j
  unfold cone at ei ej
  rw [hp i hi] at ei
  rw [hq j hj] at ej
  have same : depth p = depth q := by linarith [v.1 j,w.1 i]
  funext k
  have ek := congrFun e k
  unfold cone at ek
  rw [same] at ek
  exact add_left_cancel ek

/-- Two distinct triangular pages intersect along the radial seam of
their shared vertex, or just the central point for opposite edges. -/
theorem intersection {s t : Finset Corner} {z : Coord K}
    (a : thin s) (b : thin t) :
    region s z ∧ region t z ↔ region (s ∩ t) z := by
  constructor
  · rintro ⟨⟨p,v,hp,rfl⟩,q,w,hq,e⟩
    have eq := unique b a w v hq hp e
    subst q
    refine ⟨p,v,?_,rfl⟩
    intro i hi
    by_cases k : i ∈ s
    · exact hq i (fun g => hi (mem_inter.mpr ⟨k,g⟩))
    · exact hp i k
  · rintro ⟨p,v,hp,e⟩
    exact ⟨⟨p,v,fun i k => hp i (fun g => k (mem_inter.mp g).1),e⟩,
      ⟨p,v,fun i k => hp i (fun g => k (mem_inter.mp g).2),e⟩⟩

theorem apex {z : Coord K} :
    region ∅ z ↔ z = cone (fun _ => 0) := by
  constructor
  · rintro ⟨p,_,hp,rfl⟩
    have h : p = fun _ => 0 := funext fun i => hp i (by simp)
    rw [h]
  · rintro rfl
    exact ⟨_,by simp [valid],fun _ _ => rfl,rfl⟩

end JFlat.PL.Tetra
