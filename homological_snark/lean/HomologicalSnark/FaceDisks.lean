import HomologicalSnark.FlowerSingularFaces
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-! Continuous characteristic maps fill facial walks in singular homology.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HomologicalSnark.Singular

/-- Closed unit disk for the characteristic map of a surface face. -/
noncomputable abbrev closedDisk : TopCat.{0} := TopCat.of (Metric.closedBall (0 : ℂ) 1)

instance closedDisk_contractible : ContractibleSpace closedDisk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace (Metric.nonempty_closedBall.mpr zero_le_one)

theorem contractible_H₁ (D : TopCat.{0}) [ContractibleSpace D] : IsZero (H₁ D) := by
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} F₂) 1).obj coeff
  obtain ⟨p,⟨h⟩⟩ := id_nullhomotopic D
  let a : D ⟶ TopCat.of Unit := TopCat.ofHom (ContinuousMap.const D ())
  let b : TopCat.of Unit ⟶ D := TopCat.ofHom (ContinuousMap.const Unit p)
  have hom : TopCat.Homotopy (𝟙 D) (a ≫ b) := h
  have eq : H.map (𝟙 D) = H.map (a ≫ b) :=
    hom.congr_homologyMap_singularChainComplexFunctor coeff 1
  have point := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} F₂) 1 coeff (TopCat.of Unit) (by decide)
  change IsZero (H.obj D)
  rw [IsZero.iff_id_eq_zero,← H.map_id,eq,H.map_comp,point.eq_of_tgt (H.map a) 0,zero_comp]

/-- A facial boundary cycle in its contractible parameter space has a
singular two-chain filling, before the characteristic map is applied. -/
theorem disk_cycle_bounds {D : TopCat.{0}} [ContractibleSpace D] (c : coeff ⟶ (chains D).X 1)
    (h : c ≫ (chains D).d 1 0 = 0) : ∃ z : coeff ⟶ (chains D).X 2, z ≫ (chains D).d 2 1 = c := by
  have exactAt : (chains D).ExactAt 1 :=
    (HomologicalComplex.exactAt_iff_isZero_homology ..).mpr (contractible_H₁ D)
  have ex := ((chains D).exactAt_iff' 2 1 0 (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)).mp exactAt
  exact ⟨ex.liftFromProjective c h,ex.liftFromProjective_comp c h⟩

/-- The characteristic map of each face carries its parametrized sides to
the graph edges. Consecutive sides meet at corners in the parameter domain.
Both traversal directions and repeated graph vertices or edges are allowed. -/
structure FaceDisks {E F : Type} {X : TopCat.{0}} (D : TopCat.{0})
    (path : E → (Sing X) _⦋1⦌) (label : E × Fin 2 → F) where
  characteristic : F → (D ⟶ X)
  next : Equiv.Perm (E × Fin 2)
  sameFace : ∀ s, label (next s) = label s
  side : E × Fin 2 → (Sing D) _⦋1⦌
  corner : E × Fin 2 → (Sing D) _⦋0⦌
  endpoints : ∀ s, ((Sing D).δ 0 (side s) = corner s ∧ (Sing D).δ 1 (side s) = corner (next s)) ∨
    ((Sing D).δ 0 (side s) = corner (next s) ∧ (Sing D).δ 1 (side s) = corner s)
  attached : ∀ s, (TopCat.toSSet.map (characteristic (label s))).app _ (side s) = path s.1

namespace FaceDisks
variable {E F : Type} [Fintype E] [Fintype F] {D X : TopCat.{0}} [ContractibleSpace D]
    {path : E → (Sing X) _⦋1⦌} {label : E × Fin 2 → F}

theorem fills (T : FaceDisks D path label) : FillsFaces path label := by
  classical
  let rim (f : F) : coeff ⟶ (chains D).X 1 :=
    ∑ s, if label s = f then (Sing D).ιChainComplex (T.side s) else 0
  have closed (f : F) : rim f ≫ (chains D).d 1 0 = 0 := by
    let v (s : E × Fin 2) : coeff ⟶ (chains D).X 0 :=
      if label s = f then (Sing D).ιChainComplex (T.corner s) else 0
    have ends (s : E × Fin 2) :
        (if label s = f then (Sing D).ιChainComplex (T.side s) else 0) ≫ (chains D).d 1 0 =
          v s + v (T.next s) := by
      by_cases hf : label s = f
      · simp only [v,T.sameFace,hf,ite_true,SSet.ιChainComplex_d]
        have neg (a : coeff ⟶ (chains D).X 0) : -a = a := neg_eq_of_add_eq_zero_left (add_self_mod_two a)
        rcases T.endpoints s with ⟨l,r⟩ | ⟨l,r⟩ <;> simp [l,r,neg,add_comm]
      · simp [v,T.sameFace,hf]
    rw [show rim f = _ from rfl,Preadditive.sum_comp]
    simp only [ends,Finset.sum_add_distrib,Equiv.sum_comp T.next v,add_self_mod_two]
  have bounded (f : F) := disk_cycle_bounds (rim f) (closed f)
  choose z hz using bounded
  let mapC (f : F) := SSet.chainComplexMap (TopCat.toSSet.map (T.characteristic f)) coeff
  intro u
  refine ⟨∑ f, if u f then z f ≫ (mapC f).f 2 else 0,?_⟩
  let sideTerm (s : E × Fin 2) : coeff ⟶ (chains X).X 1 :=
    if u (label s) then (Sing X).ιChainComplex (path s.1) else 0
  have row (f : F) : (if u f then z f ≫ (mapC f).f 2 else 0) ≫ (chains X).d 2 1 =
      ∑ s, if label s = f then sideTerm s else 0 := by
    cases hu : u f
    · simp only [Bool.false_eq_true,ite_false,zero_comp]
      symm
      apply Finset.sum_eq_zero
      intro s _
      by_cases h : label s = f <;> simp [h,sideTerm,hu]
    · rw [if_pos (show true = true from rfl),Category.assoc,(mapC f).comm 2 1,← Category.assoc,hz f]
      dsimp only [rim]
      rw [Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : label s = f
      · subst f
        simp [mapC,sideTerm,T.attached,hu]
      · simp [h]
  rw [Preadditive.sum_comp]
  simp_rw [row]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.sum_univ_two]
  cases l : u (label (e,0)) <;> cases r : u (label (e,1)) <;>
    simp [sideTerm,l,r,add_self_mod_two]

end FaceDisks

theorem blanusaOne_disk_faces {D X : TopCat.{0}} [ContractibleSpace D] {n : Nat}
    {I : Incidence blanusaOne} {P : Drawing I X} (M : BlanusaFaces.FaceMap blanusaOne (Fin n))
    (T : FaceDisks D P.edge (sideFace M)) (many : 7 ≤ n) :
    ∃ a b c : blanusaOne.Cycle, blanusaOne.Factor a.val ∧ blanusaOne.Factor b.val ∧
      blanusaOne.Factor c.val ∧ factorClass P a + factorClass P b = factorClass P c :=
  FaceTriangles.first_many_faces_of_fills T.fills many

open FlowerSingular FlowerCells FlowerCells.Cellular in
theorem flower_disk_faces {D X : TopCat.{0}} [ContractibleSpace D] {k : Nat} [NeZero k] {F : Type}
    [Fintype F] (g : FlowerSingular.realization k ⟶ X) (M : FlowerCells.Cellular.FaceMap k F)
    (T : FaceDisks D (edgePath g) (faceLabel M)) (large : 5 ≤ k) (odd : k % 2 = 1)
    (p q r : F) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ∃ a b c : Space k, Factor a.val ∧ Factor b.val ∧ Factor c.val ∧
      flowerClass g a + flowerClass g b = flowerClass g c :=
  flower_three_faces_of_fills (k := k) g M T.fills large odd p q r pq pr qr

end HomologicalSnark.Singular
