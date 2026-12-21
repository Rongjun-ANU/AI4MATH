import HomologicalSnark.GraphRealization
import HomologicalSnark.SingularFaces

/-! Gluing triangular fans to the geometric graph in TopCat. The two radial
sides can be interchanged independently for each triangle.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HomologicalSnark.Singular.Polygon
open Presentation BlanusaFaces

noncomputable abbrev simplex (n : Nat) : TopCat.{0} := SimplexCategory.toTop.obj ⦋n⦌
abbrev Side (E : Type) := E × Fin 2
abbrev Piece (E : Type) := Unit ⊕ (Side E ⊕ Side E)
def graph : Piece E := .inl ()
def radial (s : Side E) : Piece E := .inr (.inl s)
def triangular (s : Side E) : Piece E := .inr (.inr s)
noncomputable abbrev piece (X : TopCat.{0}) : Piece E → TopCat.{0} :=
  Sum.elim (fun _ => X) (Sum.elim (fun _ => simplex 1) (fun _ => simplex 2))

noncomputable def fromTriangle (E : Type) (X : TopCat.{0}) :
    (∐ fun _ : Side E × Fin 3 => simplex 1) ⟶ (∐ piece (E := E) X) :=
  Sigma.desc (f := fun _ : Side E × Fin 3 => simplex 1) fun si =>
    SimplexCategory.toTop.map (SimplexCategory.δ si.2) ≫ Sigma.ι (piece X) (triangular si.1)

def radiusIndex (next : Equiv.Perm (Side E)) (flip : Side E → Bool) (s : Side E) (i : Fin 3) :=
  if decide (i = 1) ^^ flip s then s else next s

variable {E : Type} {X : TopCat.{0}} (path : E → (Sing X) _⦋1⦌) (next : Equiv.Perm (E × Fin 2))
  (flip : E × Fin 2 → Bool)

noncomputable def ontoSkeleton : (∐ fun _ : Side E × Fin 3 => simplex 1) ⟶ (∐ piece (E := E) X) :=
  Sigma.desc (f := fun _ : Side E × Fin 3 => simplex 1) fun si =>
    if si.2 = 0 then (path si.1.1).down ≫ Sigma.ι (piece X) graph
    else Sigma.ι (piece X) (radial (radiusIndex next flip si.1 si.2))

/-- Attach one topological triangle per edge side. Its outer side goes to the
original graph. Its two other sides go to successive corner radii. -/
noncomputable def space : TopCat.{0} :=
  coequalizer (fromTriangle E X) (ontoSkeleton path next flip)

noncomputable def inclusion (p : Piece E) : piece X p ⟶ space path next flip :=
  Sigma.ι (piece X) p ≫ coequalizer.π _ _

noncomputable def graphMap : X ⟶ space path next flip := inclusion path next flip graph

/-- A map on the graph extends over the quotient when the triangle maps agree
on their outer edges and on the two adjacent radii. -/
noncomputable def desc {Y : TopCat.{0}} (g : X ⟶ Y)
    (r : Side E → (simplex 1 ⟶ Y)) (t : Side E → (simplex 2 ⟶ Y))
    (glue : ∀ s i, SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ t s =
      if i = 0 then (path s.1).down ≫ g else r (radiusIndex next flip s i)) :
    space path next flip ⟶ Y := by
  let maps : ∀ j : Piece E, piece X j ⟶ Y := fun j => j.rec (fun _ => g) (Sum.rec r t)
  refine coequalizer.desc (Sigma.desc maps) ?_
  apply cell_condition
  rintro ⟨s,i⟩
  let d := SimplexCategory.toTop.map (SimplexCategory.δ i)
  have left : (d ≫ Sigma.ι (piece X) (triangular s)) ≫ Sigma.desc maps = d ≫ t s :=
    (Category.assoc ..).trans <| congrArg (d ≫ ·) (Sigma.ι_comp_desc maps (triangular s))
  apply left.trans
  let target := if i = 0 then (path s.1).down ≫ Sigma.ι (piece X) graph
    else Sigma.ι (piece X) (radial (radiusIndex next flip s i))
  change d ≫ t s = target ≫ Sigma.desc maps
  by_cases hi : i = 0
  · have sk : target = (path s.1).down ≫ Sigma.ι (piece X) graph := ite_eq_left hi
    exact ((glue s i).trans (ite_eq_left hi)).trans <|
      (congrArg ((path s.1).down ≫ ·) (Sigma.ι_comp_desc maps graph)).symm.trans <|
      (Category.assoc ..).symm.trans (congrArg (· ≫ Sigma.desc maps) sk.symm)
  · have sk : target = Sigma.ι (piece X) (radial (radiusIndex next flip s i)) := ite_eq_right hi
    exact ((glue s i).trans (ite_eq_right hi)).trans <|
      (Sigma.ι_comp_desc maps (radial (radiusIndex next flip s i))).symm.trans
        (congrArg (· ≫ Sigma.desc maps) sk.symm)

theorem graphMap_desc {Y : TopCat.{0}} (g : X ⟶ Y)
    (r : Side E → (simplex 1 ⟶ Y)) (t : Side E → (simplex 2 ⟶ Y)) (glue) :
    graphMap path next flip ≫ desc path next flip g r t glue = g := by
  let maps : ∀ j : Piece E, piece X j ⟶ Y := fun j => j.rec (fun _ => g) (Sum.rec r t)
  have fac : coequalizer.π (fromTriangle E X) (ontoSkeleton path next flip) ≫
      desc path next flip g r t glue = Sigma.desc maps := coequalizer.π_desc ..
  exact (Category.assoc ..).trans <|
    (congrArg (Sigma.ι (piece X) graph ≫ ·) fac).trans (Sigma.ι_comp_desc maps graph)

theorem glued (s : Side E) (i : Fin 3) :
    SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ inclusion path next flip (triangular s) =
      if i = 0 then (path s.1).down ≫ graphMap path next flip
      else inclusion path next flip (radial (radiusIndex next flip s i)) := by
  let l (si : Side E × Fin 3) := SimplexCategory.toTop.map (SimplexCategory.δ si.2) ≫
    Sigma.ι (piece X) (triangular si.1)
  let r (si : Side E × Fin 3) : simplex 1 ⟶ ∐ piece (E := E) X :=
    if si.2 = 0 then (path si.1.1).down ≫ Sigma.ι (piece X) graph
    else Sigma.ι (piece X) (radial (radiusIndex next flip si.1 si.2))
  have eq := cell_identification (fun _ : Side E × Fin 3 => simplex 1) l r (s,i)
  let π := coequalizer.π (fromTriangle E X) (ontoSkeleton path next flip)
  change l (s,i) ≫ π = r (s,i) ≫ π at eq
  have leftEq := Category.assoc (SimplexCategory.toTop.map (SimplexCategory.δ i))
    (Sigma.ι (piece X) (triangular s)) π
  by_cases hi : i = 0
  · have hr : r (s,i) = (path s.1).down ≫ Sigma.ι (piece X) graph := ite_eq_left hi
    exact (leftEq.symm.trans (eq.trans ((congrArg (fun g => g ≫ π) hr).trans (Category.assoc ..)))).trans
      (ite_eq_left hi).symm
  · have hr : r (s,i) = Sigma.ι (piece X) (radial (radiusIndex next flip s i)) := ite_eq_right hi
    exact (leftEq.symm.trans (eq.trans (congrArg (fun g => g ≫ π) hr))).trans (ite_eq_right hi).symm

noncomputable def triangles {F : Type} (label : E × Fin 2 → F) (same : ∀ s, label (next s) = label s) :
    TriangleFans (fun e => (TopCat.toSSet.map (graphMap path next flip)).app _ (path e)) label where
  next := next
  sameFace := same
  radius s := ⟨inclusion path next flip (radial s)⟩
  triangle s := ⟨inclusion path next flip (triangular s)⟩
  base s := by
    apply congrArg ULift.up
    exact (glued path next flip s 0).trans (ite_eq_left rfl)
  sides s := by
    have side (i : Fin 3) (hi : i ≠ 0) :
        SimplexCategory.toTop.map (SimplexCategory.δ i) ≫ inclusion path next flip (triangular s) =
          inclusion path next flip (radial (radiusIndex next flip s i)) :=
      (glued path next flip s i).trans (ite_eq_right hi)
    have h₁ := side 1 (by decide)
    have h₂ := side 2 (by decide)
    cases h : flip s
    · left
      exact ⟨congrArg ULift.up (h₁.trans (by unfold radiusIndex; rw [h]; rfl)),
        congrArg ULift.up (h₂.trans (by unfold radiusIndex; rw [h]; rfl))⟩
    · right
      exact ⟨congrArg ULift.up (h₁.trans (by unfold radiusIndex; rw [h]; rfl)),
        congrArg ULift.up (h₂.trans (by unfold radiusIndex; rw [h]; rfl))⟩

/-- Actual singular-homology obstruction for the first Blanusa graph in the
polygonal quotient itself, with arbitrary choices of the side orientations. -/
theorem first_many_faces {n : Nat} (M : FaceMap blanusaOne (Fin n))
    (next : Equiv.Perm (EdgeSide 27)) (flip : EdgeSide 27 → Bool)
    (same : ∀ s, sideFace M (next s) = sideFace M s) (many : 7 ≤ n) :
    let P := (graphDrawing firstIncidence).map (graphMap (graphDrawing firstIncidence).edge next flip)
    ∃ a b c : blanusaOne.Cycle, blanusaOne.Factor a.val ∧ blanusaOne.Factor b.val ∧
      blanusaOne.Factor c.val ∧ factorClass P a + factorClass P b = factorClass P c :=
  FaceTriangles.first_many_faces_singular (M := M) (I := firstIncidence)
    (P := (graphDrawing firstIncidence).map (graphMap (graphDrawing firstIncidence).edge next flip))
    (triangles _ next flip (sideFace M) same) many

end HomologicalSnark.Singular.Polygon
