/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.Placement

/-! Stack a finite sequence of injectively placed pieces. Internal
seams have already been identified in each piece. At an interface the
only permitted identifications are matching top and bottom points. -/
namespace JFlat.PL
open JFlat.Disk.Cells
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem placement_height (t : Tile) (x : Local K t) : unit ((placement t x).2.2) := by
  cases t with
  | disk => exact x.2.property
  | triod =>
    induction x using Quot.inductionOn with
    | _ p => exact (theta_boundary p.1 p.2.1.property p.2.2.property).1.2.2.2.2
  | double =>
    induction x using Quot.inductionOn with
    | _ p => exact (square_boundary p.1 p.2.1.property p.2.2.property).1.2.2.2.2
  | tetra =>
    obtain ⟨lo,eq⟩ := Tetra.in_tetrahedron x.property.1
    refine ⟨lo 2,?_⟩
    change Tetra.cone x.val 2 ≤ 1
    simp [Tetra.Corner,Fin.sum_univ_succ] at eq
    linarith [lo 0,lo 1,lo 3]

theorem consecutive {i j : ℕ} {s t : K} (a : i < j) (u : unit s) (v : unit t)
    (e : (i:K) + s = (j:K) + t) : j = i + 1 ∧ s = 1 ∧ t = 0 := by
  have p : (i:K) + 1 ≤ (j:K) := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr a
  have q : (j:K) = (i:K) + 1 := by linarith [u.2,v.1]
  have r : j = i+1 := Nat.cast_injective (R:=K) (by rw [Nat.cast_succ,q])
  exact ⟨r,by linarith [u.2,v.1],by linarith [u.2,v.1]⟩

namespace Stack
variable {n : ℕ} {D : Fin n → Type} (P : (i : Fin n) → D i ↪ Point K)

def atPoint (x : Σ i, D i) := P x.1 x.2
def shift (x : Σ i, D i) : Point K :=
  ((atPoint P x).1,(atPoint P x).2.1,(x.1.val : K) + (atPoint P x).2.2)

def contact (x y : Σ i, D i) : Prop :=
  (atPoint P x).2.2 = 1 ∧ (atPoint P y).2.2 = 0 ∧
    (atPoint P x).1 = (atPoint P y).1 ∧ (atPoint P x).2.1 = (atPoint P y).2.1

def joint (G : (Σ i, D i) → (Σ i, D i) → Prop) (x y : Σ i, D i) : Prop :=
  x = y ∨ (y.1.val = x.1.val + 1 ∧ G x y) ∨ (x.1.val = y.1.val + 1 ∧ G y x)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem at_joint {x y : Σ i, D i} (h : y.1.val = x.1.val + 1) (c : contact P x y) :
    shift P x = shift P y := by
  simp only [shift,h,Nat.cast_succ,c.1,c.2.1,c.2.2.1,c.2.2.2,add_zero]

variable (H : ∀ i x, unit (P i x).2.2)
    (G : (Σ i, D i) → (Σ i, D i) → Prop)
    (matchAt : ∀ x y, y.1.val = x.1.val + 1 → (G x y ↔ contact P x y))

include H matchAt in
theorem exact_gluing (x y : Σ i, D i) : shift P x = shift P y ↔ joint G x y := by
  constructor
  · intro h
    simp only [shift,Prod.mk.injEq] at h
    rcases lt_trichotomy x.1.val y.1.val with lt|eq|gt
    · obtain ⟨a,b,c⟩ := consecutive lt (H x.1 x.2) (H y.1 y.2) h.2.2
      exact Or.inr (Or.inl ⟨a,(matchAt x y a).mpr ⟨b,c,h.1,h.2.1⟩⟩)
    · left
      obtain ⟨i,u⟩ := x
      obtain ⟨j,v⟩ := y
      have ij : i = j := Fin.ext eq
      subst j
      have e : u = v := (P i).injective (Prod.ext h.1 (Prod.ext h.2.1 (add_left_cancel h.2.2)))
      rw [e]
    · obtain ⟨a,b,c⟩ := consecutive gt (H y.1 y.2) (H x.1 x.2) h.2.2.symm
      exact Or.inr (Or.inr ⟨a,(matchAt y x a).mpr ⟨b,c,h.1.symm,h.2.1.symm⟩⟩)
  · rintro (rfl | ⟨a,b⟩ | ⟨a,b⟩)
    · rfl
    · exact at_joint P a ((matchAt x y a).mp b)
    · exact (at_joint P a ((matchAt y x a).mp b)).symm

include H matchAt in
theorem stack_injective : Nonempty (Quot (joint G) ↪ Point K) :=
  ⟨sew (shift P) (exact_gluing P H G matchAt)⟩

end Stack
end JFlat.PL
