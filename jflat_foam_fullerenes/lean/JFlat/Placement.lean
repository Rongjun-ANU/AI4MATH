/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.Prism
import JFlat.Tetra
import JFlat.Cells
import Mathlib.Algebra.BigOperators.Fin

/-! Point-set realization of the local templates. Quotient the rectangular
pages by exactly the prescribed seams. In the tetrahedron the four weights
are shared barycentric coordinates on the six triangular domains. -/
namespace JFlat.PL

open JFlat.Disk.Cells

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A map separates two quotient points when every coordinate coincidence
is one of the specified identifications. -/
def sew {U V : Type} {r : U → U → Prop} (f : U → V)
    (exactly : ∀ a b, f a = f b ↔ r a b) : Quot r ↪ V where
  toFun := Quot.lift f (fun a b h => (exactly a b).mpr h)
  inj' := by
    intro x y
    induction x using Quot.inductionOn with
    | _ a =>
      induction y using Quot.inductionOn with
      | _ b => exact fun h => Quot.sound ((exactly a b).mp h)

abbrev Segment (K : Type) [Field K] [LinearOrder K] := {x : K // unit x}
abbrev Rect (K : Type) [Field K] [LinearOrder K] := Segment K × Segment K

def simple : Rect K ↪ Point K where
  toFun p := disk p.1.val p.2.val
  inj' := fun _ _ h => Prod.ext (Subtype.ext (disk_inj.mp h).1) (Subtype.ext (disk_inj.mp h).2)

def atY (x : Arm × Rect K) := theta x.1 x.2.1.val x.2.2.val
def sameY (x y : Arm × Rect K) :=
  x.2.2.val = y.2.2.val ∧ ((x.1 = y.1 ∧ x.2.1.val = y.2.1.val) ∨
    (x.2.1.val = 0 ∧ y.2.1.val = 0))

def atH (x : Sheet × Rect K) := square x.1 x.2.1.val x.2.2.val
def sameH (x y : Sheet × Rect K) :=
  x.2.2.val = y.2.2.val ∧ ((x.1 = y.1 ∧ x.2.1.val = y.2.1.val) ∨
    (left x.1 x.2.1.val ∧ left y.1 y.2.1.val) ∨ (right x.1 x.2.1.val ∧ right y.1 y.2.1.val))

def triodPlacement : Quot (sameY (K:=K)) ↪ Point K :=
  sew atY (fun x y => theta_contact x.1 y.1)
def doublePlacement : Quot (sameH (K:=K)) ↪ Point K :=
  sew atH (fun x y => square_contact x.1 y.1 x.2.1.property y.2.1.property)

namespace Tetra
def Pages (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :=
  {p : Coord K // valid p ∧ ∃ i j : Corner, i ≠ j ∧ supported {i,j} p}

def xyz (p : Coord K) : Point K := (p 0,p 1,p 2)

theorem projection {p q : Coord K} (hp : (∑ i, p i) = 1) (hq : (∑ i, q i) = 1)
    (h : xyz p = xyz q) : p = q := by
  simp only [xyz,Prod.mk.injEq] at h
  simp [Corner,Fin.sum_univ_succ] at hp hq
  funext i
  have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) i
  rcases split with rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · linarith [h.1,h.2.1,h.2.2]

def place : Pages K ↪ Point K where
  toFun p := xyz (cone p.val)
  inj' := by
    intro x y e
    obtain ⟨v,i,j,_,u⟩ := x.property
    obtain ⟨w,k,l,_,t⟩ := y.property
    exact Subtype.ext (unique (two_thin i j) (two_thin k l) v w u t
      (projection (in_tetrahedron v).2 (in_tetrahedron w).2 e))
end Tetra

def Local (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Tile → Type
  | .disk _ => Rect K
  | .triod .. => Quot (sameY (K:=K))
  | .double .. => Quot (sameH (K:=K))
  | .tetra .. => Tetra.Pages K

def placement : (t : Tile) → Local K t ↪ Point K
  | .disk _ => simple
  | .triod .. => triodPlacement
  | .double .. => doublePlacement
  | .tetra .. => Tetra.place

/-- Every patch in every selected movie has a checked cell model and a
specific injective coordinate realization. The exterior collar and its
attachment to adjacent patches are separate from this statement. -/
theorem marked_placement (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {w : Web} {b : Bool} (hw : (w,b) ∈ Disk.marked) {p : Path} (hp : p ∈ paths w b)
    {z : Patch} (hz : z ∈ p) :
    ∃ q, model z = some q ∧ Nonempty (Local K q.tile ↪ Point K) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cells_replay).1 (w,b) hw
  have r : agrees w p = true := List.all_eq_true.mp h p hp
  obtain ⟨q,eq⟩ := Option.isSome_iff_exists.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp r).1 z hz)
  exact ⟨q,eq,⟨placement q.tile⟩⟩

end JFlat.PL
