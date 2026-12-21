/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.CutW4
import JFlat.W4Intrinsic

/-! The divided column would leave column 178 primitive in a unimodular
basis. Its degree forces every possible nonzero test to come from
degree −5. Vanishing on those generators rules out the division. -/
namespace JFlat.Disk.MarkedInput.CutTests.Oblique
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary W4Index Family.ClosedLaw
open Integral Matrix JFlat.Boundary.Restriction
variable {t s e : Frame} {z : WResult}

theorem zero_piece {A : Boundary} {U : Type} {i : U → A.Foam} (h : Full i)
    (g : StateDegree A) (k : ℤ)
    (all : ∀ u, g.wt (i u) = k → A.classOf (A.gen (i u)) = 0) :
    (grading i g).piece k = ⊥ ∧ ∀ a, g.wt a = k → A.classOf (A.gen a) = 0 := by
  have z : (grading i g).piece k = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,m⟩,rfl⟩
    change (A.restrictTo i).classOf ((A.restrictTo i).gen u) = 0
    apply (equiv h).injective
    rw [map_zero,JFlat.Boundary.Restriction.entry h]
    exact all _ m
  refine ⟨z,fun a m => ?_⟩
  have a1 : A.classOf (A.gen a) ∈ g.piece k := Submodule.subset_span ⟨⟨a,m⟩,rfl⟩
  have a2 := homogeneous h a1
  rw [z,Submodule.mem_bot] at a2
  exact (equiv h).symm.injective (by rw [a2,map_zero])

theorem primitive {U : Sq (Fin 180)} (det : U.det = 1) (i : Fin 180) :
    (atZero ∘ U.col i) ≠ 0 := by
  have eq : (U.map atZero).det = atZero U.det := (atZero.map_det U).symm
  have li := Matrix.linearIndependent_cols_of_isUnit
    ((isUnit_iff_isUnit_det (U.map atZero)).mpr (by rw [eq,det,map_one]; exact isUnit_one))
  exact li.ne_zero i

theorem indivisible {U : Sq (Fin 180)} (det : U.det = 1) :
    ¬ ∃ v, U.col first = (Polynomial.X : S) • v := by
  rintro ⟨v,eq⟩
  apply primitive det first
  funext i
  simp [eq,atZero]

theorem index_one {A : Boundary} {Y : Form Scalar64.roots A (size t 0)}
    {R : Rows t 0 180} (B : FreeData Y 180) (Z : Placed Y R)
    (d : Data t z) (gr : Columns (B.tests (RingHom.id F)) t (inclusion B Z))
    (alt : (inclusion B Z).det = 1 ∨
      B.H.det = 1 ∧ ∃ U, Replaced (inclusion B Z) U first)
    (gap : ∀ a, B.deg a = -5 → A.classOf (A.gen a) = 0) :
    (inclusion B Z).det = 1 := by
  rcases alt with det|⟨unit,U,rep⟩
  · exact det
  let D := B.tests (RingHom.id F)
  have z : D.reduce (U.col last) = 0 := by
    apply D.detect unit
    rw [map_zero]
    funext a
    have g := gr last
    rw [d.dq,rep.unchanged (by decide : last ≠ first)] at g
    by_cases e : B.deg a = -5
    · have r : D.reduce (B.vec a) = 0 := by
        apply D.detect unit
        rw [map_zero]
        exact (gen_eq B a).trans (by rw [gap a e,map_zero])
      change dotProduct (D.reduce (B.vec a)) _ = 0
      rw [r,zero_dotProduct]
    · exact D.support g a (by change 5 + B.deg a ≠ 0; omega)
  exact (primitive rep.unit last z).elim

variable {G : Geometry t.input} {T : Testers} {l : Corners t.input} (P : Theory G T l)

set_option maxRecDepth 3500 in
theorem determinant (p : wFrames = some (t,s,e))
    (gap : ∀ a : ((G.sources T).family G.x l.x.marked).Generator, a.val.degree = -5 →
      P.x.law.boundary.classOf (P.x.law.boundary.gen a) = 0) :
    (P.raw (P.x_rank p) (w_rows p).1).det = 1 := by
  obtain ⟨z,result,cert⟩ := w4_certificate
  have d := W4Index.data p result
  let R := (w_rows p).1
  let B := P.x.law.fromRank (P.x_rank p)
  let C := B.free (size_eq R)
  let Z := P.x.law.place R (contains l.x R)
  let family := G.sources T
  let tests := Points.Data.evaluations P.x B (Points.actual p)
    (family.includes G.x l.x.marked) (size_eq R)
  have wt := weights P.x.law B R (contains l.x R) d
  have alt := W4Index.lattice p C Z Points.bits wt tests.twoPoint
  apply index_one C Z d (fun i => C.graded _ _ _ (wt i)) _ gap
  exact alt.imp And.left (fun q => ⟨q.2.1,q.2.2.1⟩)

end
end JFlat.Disk.MarkedInput.CutTests.Oblique
