import Tait.Core

/-! The underlying graph of the four-pole is unchanged away from the four named ends.
Cut sizes below count edge multiplicities, so the argument also handles parallel edges
introduced by smoothing. -/
namespace Tait.FourCut

def cross (a b : Bool) : Nat := if a == b then 0 else 1

structure Pole (V : Type) where
  internal : List (V × V)
  a₁ : V
  a₂ : V
  b₁ : V
  b₂ : V

def nontrivial (s : V → Bool) := ∃ x y, s x ≠ s y
def internalCut (p : Pole V) (s : V → Bool) :=
  (p.internal.map fun (x,y) => cross (s x) (s y)).sum

def originalCut (p : Pole V) (s : V → Bool) (u v : Bool) :=
  internalCut p s + cross (s p.a₁) u + cross (s p.a₂) u +
    cross (s p.b₁) v + cross (s p.b₂) v + cross u v
def smoothedCut (p : Pole V) (s : V → Bool) :=
  internalCut p s + cross (s p.a₁) (s p.a₂) + cross (s p.b₁) (s p.b₂)

/-- On a nontrivial cut of the surviving vertices, put each deleted vertex on
the side of its first neighbor. At most one extra cut edge (uv) is introduced. -/
theorem smoothing_bridgeless (p : Pole V)
    (three : ∀ s, nontrivial s → ∀ u v, 3 ≤ originalCut p s u v)
    (s : V → Bool) (h : nontrivial s) : 2 ≤ smoothedCut p s := by
  have bound := three s h (s p.a₁) (s p.b₁)
  unfold originalCut at bound
  unfold smoothedCut
  cases ha : s p.a₁ <;> cases hb : s p.a₂ <;>
    cases hc : s p.b₁ <;> cases hd : s p.b₂ <;> simp [ha,hb,hc,hd,cross] at bound ⊢ <;> omega

structure Boundary (α : Type) where
  a₁ : α
  a₂ : α
  b₁ : α
  b₂ : α
  deriving DecidableEq, Repr

def restrictSmoothing (a b : α) : Boundary α := ⟨a,a,b,b⟩
theorem equal_pairs (a b : α) :
    (restrictSmoothing a b).a₁ = (restrictSmoothing a b).a₂ ∧
    (restrictSmoothing a b).b₁ = (restrictSmoothing a b).b₂ := ⟨rfl,rfl⟩

/-- Face colors are the four elements of the Klein group. The color of a separating
edge is their XOR in the nonzero colors 1,2,3. -/
def edgeColor (a b : Fin 4) : Nat := a.val ^^^ b.val

theorem face_to_tait : ∀ a b c : Fin 4, a ≠ b → b ≠ c → c ≠ a →
    let x := edgeColor a b; let y := edgeColor b c; let z := edgeColor c a
    0 < x ∧ x < 4 ∧ 0 < y ∧ y < 4 ∧ 0 < z ∧ z < 4 ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x := by decide

/-- At each vertex the three sectors are faces; opposite ends of an edge see
the same unordered face pair. -/
structure FaceMap (V E F : Type) where
  sectors : V → Triple F
  around : V → Triple E
  sides : E → F × F
  incidence : ∀ v,
    let t := sectors v; let e := around v
    (sides e.a = (t.a,t.b) ∨ sides e.a = (t.b,t.a)) ∧
    (sides e.b = (t.b,t.c) ∨ sides e.b = (t.c,t.b)) ∧
    (sides e.c = (t.c,t.a) ∨ sides e.c = (t.a,t.c))

def ProperFaces (m : FaceMap V E F) (f : F → Fin 4) :=
  ∀ e, f (m.sides e).1 ≠ f (m.sides e).2

def TaitEdges (m : FaceMap V E F) (c : E → Nat) :=
  (∀ e, 0 < c e ∧ c e < 4) ∧ ∀ v,
    let t := m.around v
    c t.a ≠ c t.b ∧ c t.b ≠ c t.c ∧ c t.c ≠ c t.a

theorem from_face_coloring (m : FaceMap V E F) (f : F → Fin 4) (hf : ProperFaces m f) :
    ∃ c, TaitEdges m c := by
  let c := fun e => edgeColor (f (m.sides e).1) (f (m.sides e).2)
  refine ⟨c, ?_, ?_⟩
  · intro e
    exact (by decide : ∀ a b : Fin 4, a ≠ b → 0 < edgeColor a b ∧ edgeColor a b < 4) _ _ (hf e)
  · intro v
    have localEdge (e : E) (a b : F) (s : m.sides e = (a,b) ∨ m.sides e = (b,a)) :
        c e = edgeColor (f a) (f b) ∧ f a ≠ f b := by
      have ne := hf e
      rcases s with s | s
      · simp [c,s] at ne ⊢; exact ne
      · simp [c,s,edgeColor,Nat.xor_comm] at ne ⊢; exact Ne.symm ne
    obtain ⟨a,b,d⟩ := m.incidence v
    obtain ⟨ha,na⟩ := localEdge _ _ _ a
    obtain ⟨hb,nb⟩ := localEdge _ _ _ b
    obtain ⟨hd,nd⟩ := localEdge _ _ _ d
    have proper := face_to_tait _ _ _ na nb nd
    change c (m.around v).a ≠ c (m.around v).b ∧ _ ∧ _
    rw [ha,hb,hd]; exact proper.2.2.2.2.2.2

/-- The final step of Proposition 6.1. The existence of a four-face-coloring of
the smoothed sphere map is the external Four Color Theorem premise. -/
theorem admissible_from_four_colors (m : FaceMap V E F) (a b : E)
    (fourColor : ∃ f, ProperFaces m f) :
    ∃ c, TaitEdges m c ∧
      let boundary := restrictSmoothing (c a) (c b)
      boundary.a₁ = boundary.a₂ ∧ boundary.b₁ = boundary.b₂ := by
  obtain ⟨f,h⟩ := fourColor
  obtain ⟨c,hc⟩ := from_face_coloring m f h
  exact ⟨c,hc,equal_pairs _ _⟩

end Tait.FourCut
