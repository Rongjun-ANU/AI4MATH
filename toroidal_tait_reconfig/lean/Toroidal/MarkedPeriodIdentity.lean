import Toroidal.CoveringHomology

/-! The two period matrices in the printed proof are matrices in actual
integral singular homology for the same marked covering of the physical
torus. The source coordinates use exactly the two columns of W(a,b). -/
namespace Toroidal.MarkedPeriodIdentity
open CategoryTheory TorusCover FlatHexagons EmbeddedHoneycomb IntegralRayTransfer
open CoveringHomology TorusSingularBasis CompressedGraph Rays
noncomputable section

def periodCoordinates (a b : ℤ) (nonzero : normSq a b≠0) : H₁Z (original a b) ≃ₗ[ℤ] Grid := by
  let W := PhysicalPeriodCover.W a b
  have det : W.det≠0 := (PhysicalPeriodCover.W_det a b) ▸ nonzero
  have lattice_eq : W.Z.range=lattice a b := congrArg AddMonoidHom.range (PhysicalPeriodCover.W_periods a b)
  let chart := W.quotientChart det _ lattice_eq
  exact (byHomeo (X:=original a b) (Y:=IntegralRayTransfer.base) chart.symm).trans coordinates

def direction : Fin 2 → Dir := ![.up,.left]
variable {a b : ℤ} [Fintype (TorusCell a b)] (c : Labels a b) (hc : Proper c)

def rayClass (k : Dir) : H₁Z (original a b) := cycleClass _ (source_closed c hc k) 1

/-- The ray-preserving cover has index m on integral singular H₁. Its
matrix L and the matrix A of the two physical ray classes in the period
basis W satisfy LA=mI and both determinants have absolute value m. -/
theorem physical_period_identity (cop : IsCoprime a b) (pos : 0<nBranch c) (hn : normSq a b≠0) :
    ∃ f : original a b ⟶ IntegralRayTransfer.base, IsCoveringMap f ∧
      (∀ y, Nat.card (f ⁻¹' {y})=Nat.card (BranchOn c false)) ∧
      (∀ u k t, f (arc c hc (u,k) t)=theta k t) ∧
      let S := periodCoordinates a b hn
      let L := LinearMap.toMatrix B B (coordinates.toLinearMap ∘ₗ (push f).hom ∘ₗ S.symm.toLinearMap)
      let A := B.toMatrix (fun j => S (rayClass c hc (direction j)))
      let m := Nat.card (BranchOn c false)
      L*A=(m:ℤ) • 1 ∧ L.det.natAbs=m ∧ A.det.natAbs=m := by
  classical
  obtain ⟨K,chart,g,cover,count,rays,_⟩ := MarkedSurface.covering c hc cop pos
  let f : original a b ⟶ IntegralRayTransfer.base := TopCat.ofHom ⟨(projection integerGrid K) ∘ g,cover.continuous⟩
  have tracks (u k t) : f (arc c hc (u,k) t)=theta k t := by
    change projection integerGrid K (g (arc c hc (u,k) t))=_
    rw [rays]; exact project_segment K _ _ _
  refine ⟨f,cover,count,tracks,?_⟩
  let m := Nat.card (BranchOn c false)
  have branch := (branch_counts c hc).2.1
  have hm : 0<m := by dsimp [m]; omega
  have idx : K.index=m := Nat.card_congr chart
  let : K.FiniteIndex := ⟨by rw [idx]; omega⟩
  let S := periodCoordinates a b hn
  let l := coordinates.toLinearMap ∘ₗ (push f).hom ∘ₗ S.symm.toLinearMap
  let L := LinearMap.toMatrix B B l
  let col j := S (rayClass c hc (direction j))
  let A := B.toMatrix col
  have detL : L.det.natAbs=m := (determinant K g f (fun _ => rfl) S).trans idx
  have each (j : Fin 2) : l (col j)=(m:ℤ) • B j := by
    have transfer := ConcreteCategory.congr_hom (transfer_of_rays c hc f tracks (direction j)).2 (1:ℤ)
    change push f (rayClass c hc (direction j))=m • thetaClass (direction j) 1 at transfer
    have standard : coordinates (thetaClass (direction j) 1)=B j := by
      fin_cases j
      · simpa [B,Module.Basis.finTwoProd,direction] using theta_basis.1
      · simpa [B,Module.Basis.finTwoProd,direction] using theta_basis.2
    change coordinates (push f (S.symm (S (rayClass c hc (direction j)))))=_
    rw [LinearEquiv.symm_apply_apply,transfer,map_nsmul,standard]; simp
  have mul : L*A=(m:ℤ) • 1 := by
    ext i j
    have entry : (L*A) i j=B.repr (l (col j)) i := congrFun (l.toMatrix_mulVec_repr B B (col j)) i
    rw [entry,each,map_smul]
    by_cases eq : i=j <;> simp [B,Module.Basis.repr_self,eq]
  have degree := congrArg Matrix.det mul
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin] at degree
  have integers := congrArg Int.natAbs degree
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,detL] at integers
  rw [pow_two] at integers
  exact ⟨mul,detL,Nat.eq_of_mul_eq_mul_left hm integers⟩

end
end Toroidal.MarkedPeriodIdentity
