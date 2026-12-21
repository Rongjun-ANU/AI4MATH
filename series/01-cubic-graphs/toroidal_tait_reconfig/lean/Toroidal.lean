import Toroidal.Asymptotics
import Toroidal.CoverTransfer
import Toroidal.HexagonWalls
import Toroidal.RayDisplacement
import Toroidal.SimplicialParity
import Toroidal.SurfaceSignature
import Toroidal.EmbeddingDiagnostic
import Toroidal.ThetaWinding
import Toroidal.MarkedPeriodIdentity
import Toroidal.HoneycombWinding
import Toroidal.MatchingNeighborhoods
import Toroidal.DiskExtension
import Toroidal.PhysicalPeriodCover
import Toroidal.CellularTait
import Toroidal.Census
import Toroidal.DiskPaths
import Toroidal.RayCover
import Toroidal.Ribbon
import Toroidal.Support
import Toroidal.TwoBranch

/-! Unbounded Branching Complexity of Tait-Coloring Reconfiguration on Toroidal Fullerenes.
Authors: Gemini 4 Neon, GPT 6.2 Astra and Igniz. -/

namespace Toroidal

/-- The winding intersection of the two physical bicolored singular classes
equals the vertex signature for every T(a,b) and every proper coloring. -/
theorem original_honeycomb_signature {a b : ℤ} (ha : b<a) (hb : 0<b) (cop : IsCoprime a b)
    (c : Labels a b) (hc : Proper c) :
    let hn : 0<normSq a b := by have := hb.trans ha; unfold normSq; positivity
    letI : Finite (TorusCell a b) := Nat.finite_of_card_ne_zero (by
      intro h; rw [←cell_order ha hb cop,h] at hn; norm_num at hn)
    letI := Fintype.ofFinite (TorusCell a b)
    HoneycombWinding.invariant c hc hn.ne' =
      (Fintype.card (Bool × TorusCell a b)/2 : ℕ)+
        ∑ v, if Ribbon.reverseBit ((HoneycombParity.paint c hc).frame v) then 1 else 0 := by
  intro hn
  letI : Finite (TorusCell a b) := Nat.finite_of_card_ne_zero (by
    intro h; rw [←cell_order ha hb cop,h] at hn; norm_num at hn)
  letI := Fintype.ofFinite (TorusCell a b)
  exact (HoneycombWinding.physical_signature c hc ha hb cop _).trans (HoneycombParity.paint c hc).formula

/-- The paper's two bounds, in real arithmetic, for the minimum over actual colorings. -/
theorem canonical_escape_bounds {a b : ℕ} (ab : b < a) (hb : 0 < b) (cop : a.Coprime b) :
    (1 / 792 : ℝ) * min ((b : ℝ)^2) ((a : ℝ) / b) ≤ (canonicalBeta a b : ℝ) ∧
    (canonicalBeta a b : ℝ) ≤ 6 * (b : ℝ)^2 := by
  have copZ : IsCoprime (a : ℤ) (b : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using cop)
  obtain ⟨upper, lower⟩ := beta_bounds ab hb copZ
  refine ⟨?_, by exact_mod_cast upper⟩
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hmin : min ((b : ℝ)^2) ((a : ℝ) / b) ≤ 792 * (canonicalBeta a b : ℝ) := by
    rcases lower with h | h
    · apply (min_le_left _ _).trans
      rw [pow_two]
      exact_mod_cast h
    · apply (min_le_right _ _).trans
      apply (div_le_iff₀ hb').2
      have ha : (a : ℝ) ≤ 792 * (b : ℝ) * (canonicalBeta a b : ℝ) := by exact_mod_cast h
      simpa only [mul_right_comm (792 : ℝ)] using ha
  linarith

/-- The disk, face count and six-edge boundary assertions of Lemma 4.1 on
the actual embedded torus, with finiteness derived from the paper's periods. -/
theorem original_hexagonal_faces {a b : ℤ} (ha : b<a) (hb : 0<b) (cop : IsCoprime a b)
    (c : Labels a b) (hc : Proper c) (pos : 0<cost c (global 1)) :
    EmbeddedHoneycomb.DiskComplement c ∧ 2*Nat.card (FaceClosures.Face c)=cost c (global 1) ∧
    ∀ F : FaceClosures.Face c, ∃ (path : Fin 6 → C(unitInterval, EmbeddedHoneycomb.Realization (lattice a b)))
      (color : Fin 6 → Dir), (∀ i, path i 1=path (i+1) 0) ∧
      (∀ i, color (i+1)=Rays.rotate (color i)) ∧
      (∀ i, Set.range (path i) ⊆ EmbeddedHoneycomb.changed c (color i)) ∧
      frontier F.val=⋃ i, Set.range (path i) := by
  classical
  have hnorm : 0<normSq a b := by have := hb.trans ha; unfold normSq; positivity
  let : Finite (TorusCell a b) := Nat.finite_of_card_ne_zero (by
    intro h; rw [←cell_order ha hb cop,h] at hnorm; norm_num at hnorm)
  let := Fintype.ofFinite (TorusCell a b)
  have branches : 0<nBranch c := by rw [←cost_eq_count]; exact_mod_cast pos
  obtain ⟨faces,which,count,disks,period⟩ := FaceClosures.six_sided_disks c hc cop branches
  refine ⟨disks,?_,?_⟩
  · have hc' := (Rays.branch_counts c hc).2.1
    have cost' := cost_eq_count c
    rw [count]; omega
  intro F
  obtain ⟨o,rfl⟩ := faces.surjective F
  induction o using Quot.inductionOn with
  | _ h =>
    let dart (n : ℕ) := (Rays.face c hc)^[n] h
    have wrap (i : Fin 6) : dart (i.val+1)=dart (i+1 : Fin 6).val := by
      fin_cases i <;> first | rfl | exact period h
    have next (i : Fin 6) : dart (i.val+1)=Rays.face c hc (dart i.val) := Function.iterate_succ_apply' _ _ _
    obtain ⟨p,_,cols,bd⟩ := RayTraceCover.six_rays_bound_face c hc cop branches h
    refine ⟨fun i => (p i).toContinuousMap,fun i => (dart i.val).2,?_,?_,cols,?_⟩
    · intro i
      exact (p i).target.trans ((congrArg (fun t => EmbeddedHoneycomb.point (FaceCorners.vertex c t.1)) (wrap i)).trans (p (i+1)).source.symm)
    · intro i; exact congrArg Prod.snd ((wrap i).symm.trans (next i))
    · rw [which]; exact bd

/-- The physical marked theta covering has degree exactly half the branch
cost, under the hypotheses stated in the manuscript. -/
theorem original_theta_cover {a b : ℤ} (ha : b<a) (hb : 0<b) (cop : IsCoprime a b)
    (c : Labels a b) (hc : Proper c) (pos : 0<cost c (global 1)) :
    ∃ f : EmbeddedHoneycomb.Realization (lattice a b) → FlatHexagons.Plane ⧸ TorusCover.integerGrid.range,
      IsCoveringMap f ∧ ∀ y, 2*Nat.card (f ⁻¹' {y})=cost c (global 1) := by
  classical
  have hnorm : 0<normSq a b := by have := hb.trans ha; unfold normSq; positivity
  let : Finite (TorusCell a b) := Nat.finite_of_card_ne_zero (by
    intro h; rw [←cell_order ha hb cop,h] at hnorm; norm_num at hnorm)
  let := Fintype.ofFinite (TorusCell a b)
  have branches : 0<nBranch c := by rw [←cost_eq_count]; exact_mod_cast pos
  obtain ⟨K,_,g,_,cover,fibers⟩ := MarkedSurface.realizes_cover c hc cop branches
  refine ⟨(TorusCover.projection TorusCover.integerGrid K) ∘ g,cover,fun y => ?_⟩
  rw [fibers y]; have count := (Rays.branch_counts c hc).2.1; have cost' := cost_eq_count c; omega

end Toroidal
