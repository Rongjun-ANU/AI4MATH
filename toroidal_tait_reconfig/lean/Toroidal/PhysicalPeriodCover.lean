import Toroidal.Main
import Toroidal.HexagonCover

namespace Toroidal.PhysicalPeriodCover
open Dir Chains TorusCover
noncomputable section
abbrev Plane := ℝ × ℝ
abbrev Realization (K : AddSubgroup Cell) := Plane ⧸ K.map integerGrid
abbrev Base := Plane ⧸ integerGrid.range

structure Frame where
  p : ℤ
  q : ℤ
  r : ℤ
  t : ℤ

namespace Frame
variable (A : Frame)
def det := A.p*A.t-A.q*A.r
def Z : Cell →+ Cell where
  toFun x := (x.1*A.p+x.2*A.q,x.1*A.r+x.2*A.t)
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp <;> ring

def R : Plane →+ Plane where
  toFun x := (x.1*A.p+x.2*A.q,x.1*A.r+x.2*A.t)
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp <;> ring

theorem cast_Z (x : Cell) : A.R (integerGrid x) = integerGrid (A.Z x) := by
  apply Prod.ext
  · change (x.1:ℝ)*A.p+(x.2:ℝ)*A.q=((x.1*A.p+x.2*A.q:ℤ):ℝ)
    push_cast; rfl
  · change (x.1:ℝ)*A.r+(x.2:ℝ)*A.t=((x.1*A.r+x.2*A.t:ℤ):ℝ)
    push_cast; rfl

def realChart (hd : A.det ≠ 0) : Plane ≃ₜ Plane where
  toFun := A.R
  invFun y := ((y.1*A.t-y.2*A.q)/(A.det:ℝ),(y.2*A.p-y.1*A.r)/(A.det:ℝ))
  left_inv x := by
    have hn : (A.det:ℝ) ≠ 0 := by exact_mod_cast hd
    ext <;> dsimp [R] <;> field_simp <;> unfold det <;> push_cast <;> ring
  right_inv y := by
    have hn : (A.det:ℝ) ≠ 0 := by exact_mod_cast hd
    ext <;> dsimp [R] <;> field_simp <;> unfold det <;> push_cast <;> ring
  continuous_toFun := by dsimp [R]; fun_prop
  continuous_invFun := by fun_prop

def adj : Frame := ⟨A.t,-A.q,-A.r,A.p⟩

theorem adj_det : A.adj.det = A.det := by simp [adj,det]; ring
theorem adj_mul (u : Cell) : A.adj.Z (A.Z u) = A.det • u := by
  ext <;> simp [adj,Z,det] <;> ring

/-- The integer index is computed in the specified, ordered coordinate basis. -/
theorem index (hd : A.det≠0) : A.Z.range.index = A.det.natAbs := by
  let l := A.Z.toIntLinearMap
  have inj : Function.Injective l := by
    intro u v h
    apply grid_embedding.injective
    apply (A.realChart hd).injective
    change A.R (integerGrid u)=A.R (integerGrid v)
    rw [A.cast_Z,A.cast_Z]; exact congrArg integerGrid h
  let e := LinearEquiv.ofInjective l inj
  have eq := Submodule.natAbs_det_equiv l.range e
  change (LinearMap.det l).natAbs = Nat.card (Cell ⧸ A.Z.range) at eq
  let B := Module.Basis.finTwoProd ℤ
  have mat : LinearMap.toMatrix B B l = !![A.p,A.q; A.r,A.t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B,l,Z,LinearMap.toMatrix_apply,Module.Basis.finTwoProd]
  rw [← LinearMap.det_toMatrix B,mat,Matrix.det_fin_two_of] at eq
  exact eq.symm

/-- The linear change of universal-plane coordinates descends to a homeomorphism
for the indicated integer periods. -/
def quotientChart (hd : A.det≠0) (S : AddSubgroup Cell) (periods : A.Z.range=S) : Base ≃ₜ Realization S := by
  let q := QuotientAddGroup.mk' (S.map integerGrid)
  let orig := QuotientAddGroup.mk' integerGrid.range
  let f : Base →+ Realization S := QuotientAddGroup.lift _ (q.comp A.R) (by
    rintro _ ⟨u,rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).2
    exact ⟨A.Z u,periods ▸ ⟨u,rfl⟩,(A.cast_Z u).symm⟩)
  have formula (p : Plane) : f (orig p)=q (A.R p) := rfl
  have cont : Continuous f := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientAddGroup.continuous_mk.comp (A.realChart hd).continuous)
  have inj : Function.Injective f := by
    rintro x y eq
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    have mem : A.R (u-v) ∈ S.map integerGrid := (QuotientAddGroup.eq_zero_iff _).1 (by
      change q (A.R (u-v))=0; rw [map_sub,map_sub,← formula,← formula,eq,sub_self])
    obtain ⟨z,hz,he⟩ := mem
    obtain ⟨k,rfl⟩ := (periods.symm ▸ hz : z ∈ A.Z.range)
    have equal : integerGrid k=u-v := (A.realChart hd).injective ((A.cast_Z k).trans he)
    apply sub_eq_zero.mp
    change orig u-orig v=0
    rw [← map_sub]; exact (QuotientAddGroup.eq_zero_iff _).2 ⟨k,equal⟩
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨p,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    obtain ⟨v,hv⟩ := (A.realChart hd).surjective p
    exact ⟨orig v,(formula v).trans (congrArg q hv)⟩
  have op : IsOpenMap f := by
    intro U hU
    have seteq : f '' U = (q ∘ A.R) '' (orig ⁻¹' U) := by
      rw [show q ∘ A.R = f ∘ orig from rfl,Set.image_comp,Set.image_preimage_eq _ (QuotientAddGroup.mk'_surjective _)]
    rw [seteq]
    exact (QuotientAddGroup.isOpenMap_coe.comp (A.realChart hd).isOpenMap) _
      (hU.preimage QuotientAddGroup.continuous_mk)
  exact (Equiv.ofBijective f ⟨inj,sur⟩).toHomeomorphOfContinuousOpen cont op

theorem quotientChart_mk (hd : A.det≠0) (S) (h : A.Z.range=S) (p : Plane) :
    A.quotientChart hd S h (QuotientAddGroup.mk' _ p) = QuotientAddGroup.mk' _ (A.R p) := rfl

end Frame

def W (a b : ℤ) : Frame := ⟨a,b,-b,a+b⟩
theorem W_periods (a b : ℤ) : (W a b).Z = periodMap a b := by
  ext x <;> simp [W,Frame.Z,periodMap]
theorem W_det (a b : ℤ) : (W a b).det = normSq a b := by simp [W,Frame.det,normSq]; ring

variable {a b : ℤ} [Fintype (TorusCell a b)]

def total (c : Labels a b) (j : Dir → Dir → ℤ) : Cell :=
  (-(∑ x, j left (c x left)),∑ x, j up (c x up))

/-- The actual signed transfer displacements in the paper's W basis, with their orientation. -/
theorem actual_columns (ha : b<a) (hb : 0<b) (cop : IsCoprime a b) (c : Labels a b) (hc : Proper c) :
    ∃ A : Frame, (W a b).Z (A.Z (1,0))=total c F ∧ (W a b).Z (A.Z (0,1))=total c G ∧
      2*A.det = nBranch c := by
  obtain ⟨p,r,hf⟩ := period_column c hc F cycleF
  obtain ⟨q,t,hg⟩ := period_column c hc G cycleG
  refine ⟨⟨p,q,r,t⟩,?_,?_,?_⟩
  · rw [W_periods]; simpa [Frame.Z,total] using hf.symm
  · rw [W_periods]; simpa [Frame.Z,total] using hg.symm
  · have area := branch_area c hc
    have e₁ := congrArg Prod.fst hf
    have e₂ := congrArg Prod.snd hf
    have e₃ := congrArg Prod.fst hg
    have e₄ := congrArg Prod.snd hg
    dsimp only [periodMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk] at e₁ e₂ e₃ e₄
    rw [← Nat.card_eq_fintype_card,cell_order ha hb cop,e₂,e₄,neg_eq_iff_eq_neg.mp e₁,neg_eq_iff_eq_neg.mp e₃] at area
    have pos : 0<normSq a b := by have := hb.trans ha; unfold normSq; positivity
    apply mul_left_cancel₀ pos.ne'
    unfold Frame.det normSq at *; linarith only [area]

/-- An actual cover on the original real torus, with a specified universal lift.
The lift sends each of the two original signed transfer periods to its prescribed base period. -/
theorem original_period_cover (ha : b<a) (hb : 0<b) (cop : IsCoprime a b)
    (c : Labels a b) (hc : Proper c) (pos : 0<nBranch c) :
    ∃ (A : Frame) (f : Realization (lattice a b) → Base),
      (W a b).Z (A.Z (1,0))=total c F ∧ (W a b).Z (A.Z (0,1))=total c G ∧
      2*A.det=nBranch c ∧ (∀ z, A.adj.Z (A.Z z)=A.det • z) ∧
      IsCoveringMap f ∧ (∀ y, Nat.card (f ⁻¹' {y})=A.det.natAbs) ∧
      ∀ p : Plane, f (QuotientAddGroup.mk' _ ((W a b).R p)) = QuotientAddGroup.mk' _ (A.adj.R p) := by
  obtain ⟨A,hF,hG,hn⟩ := actual_columns ha hb cop c hc
  have hd : A.adj.det ≠ 0 := by rw [A.adj_det]; omega
  have hw : (W a b).det ≠ 0 := by rw [W_det]; have := hb.trans ha; unfold normSq; positivity
  let S := A.adj.Z.range
  have idx : S.index=A.det.natAbs := (A.adj.index hd).trans (congrArg Int.natAbs A.adj_det)
  have : Finite (Cell ⧸ S) := Nat.finite_of_card_ne_zero (by
    change S.index ≠ 0; rw [idx,Int.natAbs_ne_zero]; omega)
  let w := (W a b).quotientChart hw (lattice a b) (by rw [W_periods]; rfl)
  let l := A.adj.quotientChart hd S rfl
  let g := w.symm.trans l
  let f := (projection integerGrid S) ∘ g
  refine ⟨A,f,hF,hG,hn,A.adj_mul,(real_torus_cover S).1.comp_homeomorph g,fun y => ?_,fun p => ?_⟩
  · let e : ↥(f ⁻¹' {y}) ≃ ↥((projection integerGrid S) ⁻¹' {y}) :=
      { toFun := fun x => ⟨g x,x.property⟩
        invFun := fun v => ⟨g.symm v,by change projection integerGrid S (g (g.symm v.val)) ∈ ({y} : Set Base); rw [g.apply_symm_apply]; exact v.property⟩
        left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
        right_inv := fun v => Subtype.ext (g.apply_symm_apply v.val) }
    exact (Nat.card_congr e).trans (((real_torus_cover S).2 y).trans idx)
  · change projection integerGrid S (l (w.symm (w (QuotientAddGroup.mk' _ p)))) = _
    rw [w.symm_apply_apply]; rfl

end
end Toroidal.PhysicalPeriodCover
