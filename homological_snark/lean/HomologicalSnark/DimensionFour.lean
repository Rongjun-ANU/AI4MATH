import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

/-! Lemma 2.2 in dimension four. Normalise as many members as possible to
coordinate vectors. A change of one column then detects every coordinate
used by the set. Counting the ordered bases above a given set gives 5!.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.DimensionFour
open Module
abbrev K := ZMod 2
abbrev V := Fin 4 → K
abbrev Aut4 := V ≃ₗ[K] V

def SumFree (S : Set V) := ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S

def HasPlane (S : Set V) := ∃ L : V →ₗ[K] K, L ≠ 0 ∧ ∀ x ∈ S, L x = 1

def Exceptional (S : Set V) := SumFree S ∧ ¬ HasPlane S

def unit (i : Fin 4) : V := Pi.single i 1
def topVector : V := fun _ => 1
def frame : Fin 5 → V := Fin.cons topVector unit
def S₅ := Set.range frame

private theorem vectorCases (P : V → Prop)
    (h : ∀ a b c d : K, P ![a,b,c,d]) (x : V) : P x := by
  have e : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  apply h

set_option maxHeartbeats 1500000

private theorem frame_distinct : Function.Injective frame := by
  intro a b
  exact (show ∀ i j, frame i = frame j → i = j by decide +kernel) a b

private theorem frame_sum : ∑ i, frame i = 0 := by
  rw [Fin.sum_univ_succ]
  exact (by decide +kernel)

private theorem pairs : ∀ x : V, x ∈ S₅ ∨ ∃ i j, x = frame i + frame j := by
  apply vectorCases
  change ∀ a b c d : K, (∃ i, frame i = ![a,b,c,d]) ∨
    ∃ i j, ![a,b,c,d] = frame i + frame j
  decide +kernel

private theorem frame_free : SumFree S₅ := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ⟨k,hk⟩
  exact (show ∀ i j k, frame k ≠ frame i + frame j by decide +kernel) i j k hk

private theorem top_sum : ∑ i, unit i = topVector := by
  funext j
  simp [Finset.sum_apply, unit, Pi.single_apply, topVector]

private theorem even_cases :
    ∀ x : V, ∑ i, x i = 0 → x = 0 ∨ x = topVector ∨
    ∃ i j, x i = 1 ∧ x j = 1 ∧ x = unit i + unit j := by
  apply vectorCases
  decide +kernel

private theorem double (x : V) : x + x = 0 :=
  funext fun i => (show ∀ a : K, a+a = 0 by decide) (x i)

private theorem val (x : K) : x = 0 ∨ x = 1 := by revert x; decide

private theorem no_plane : ¬ HasPlane S₅ := by
  rintro ⟨L,_,h⟩
  have eq (i) : L (frame i) = 1 := h _ ⟨i,rfl⟩
  have zero : ∑ i, L (frame i) = 0 := by rw [← map_sum,frame_sum,map_zero]
  simp only [eq] at zero
  exact (show (∑ _ : Fin 5, (1 : K)) ≠ 0 by decide +kernel) zero

/-- Replacing column i by x is an involution if the pivot coordinate is one. -/
private def replaceColumn (x : V) (i : Fin 4) (hi : x i = 1) : Aut4 := by
  let f : V → V := fun y => y + y i • (x + unit i)
  have piv : (x + unit i) i = 0 := by
    simp only [Pi.add_apply,unit,Pi.single_eq_same,hi]
    decide
  have inv : Function.Involutive f := by
    intro y
    have coeff : f y i = y i := by
      change y i + y i • ((x + unit i) i) = y i
      rw [piv,smul_zero,add_zero]
    change f y + f y i • (x + unit i) = y
    rw [coeff]
    simp only [f,add_assoc,double,add_zero]
  exact { toFun := f, invFun := f, left_inv := inv, right_inv := inv
          map_add' := fun a b => by simp only [f,Pi.add_apply,add_smul]; abel
          map_smul' := fun k y => by simp [f,smul_add,mul_smul] }

private theorem pivot_self (x : V) (i : Fin 4) (hi : x i = 1) :
    replaceColumn x i hi (unit i) = x := by
  change unit i + unit i i • (x + unit i) = x
  rw [show unit i i = 1 by simp [unit],one_smul,add_comm x,← add_assoc,double,zero_add]

private theorem pivot_other (x : V) (i : Fin 4) (hi : x i = 1) (j : Fin 4) (hne : j ≠ i) :
    replaceColumn x i hi (unit j) = unit j := by
  change unit j + unit j i • (x + unit i) = unit j
  simp [unit,hne.symm]

noncomputable section
open scoped Classical

private instance : Fintype Aut4 :=
  Fintype.ofInjective (fun A : Aut4 => (A : V → V)) DFunLike.coe_injective

private theorem normalize (S : Set V) :
    ∃ A : Aut4, ∀ x : V, A x ∈ S → ∀ i, x i = 1 → A (unit i) ∈ S := by
  let directions (A : Aut4) := Finset.univ.filter fun i => A (unit i) ∈ S
  obtain ⟨A,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset Aut4)
    (fun A => (directions A).card) ⟨LinearEquiv.refl K V,Finset.mem_univ _⟩
  refine ⟨A,fun x hx i hi => ?_⟩
  by_contra miss
  let B := (replaceColumn x i hi).trans A
  have sub : directions A ⊂ directions B := by
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i,?_,?_⟩
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2
      have ne : j ≠ i := by rintro rfl; exact miss h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [B,pivot_other _ _ _ j ne] using h⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change A (replaceColumn x i hi (unit i)) ∈ S
      rwa [pivot_self]
    · simp [directions,miss]
  exact (Nat.not_lt.mpr (best B (Finset.mem_univ _))) (Finset.card_lt_card sub)

private def parity : V →ₗ[K] K := ∑ i : Fin 4, LinearMap.proj i

private theorem parity_apply (x : V) : parity x = ∑ i, x i := by
  simp [parity,LinearMap.sum_apply]

private theorem pullback_top {S : Set V} (ex : Exceptional S) {A : Aut4}
    (h : ∀ x : V, A x ∈ S → ∀ i, x i = 1 → A (unit i) ∈ S) :
    A topVector ∈ S := by
  have even : ∃ x : V, A x ∈ S ∧ ∑ i, x i = 0 := by
    by_contra! no
    let f := parity.comp A.symm.toLinearMap
    apply ex.2
    refine ⟨f,?_,fun x hx => ?_⟩
    · intro eq
      have hz := DFunLike.congr_fun eq (A (unit 0))
      simp [f,parity_apply,unit,Pi.single_apply] at hz
    · change parity (A.symm x) = 1
      rw [parity_apply]
      exact (val _).resolve_left (no _ (by simpa using hx))
  obtain ⟨x,hx,ev⟩ := even
  rcases even_cases x ev with rfl|rfl|⟨i,j,hi,hj,e⟩
  · have hz : (0:V) ∈ S := by simpa using hx
    exact False.elim (ex.1 _ hz _ hz (by simpa using hz))
  · exact hx
  · exact False.elim (ex.1 _ (h x hx i hi) _ (h x hx j hj) (by rwa [← map_add,← e]))

/-- The exceptional sum-free sets are precisely the orbit of the four
coordinate vectors and their sum. -/
theorem classification (S : Set V) : Exceptional S ↔ ∃ A : Aut4, S = A '' S₅ := by
  constructor
  · intro ex
    obtain ⟨A,h⟩ := normalize S
    have top := pullback_top ex h
    have incl (i : Fin 5) : A (frame i) ∈ S := by
      cases i using Fin.cases with
      | zero => exact top
      | succ j => exact h topVector top j rfl
    refine ⟨A,Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨x,rfl⟩ := A.surjective y
      rcases pairs x with h|⟨i,j,rfl⟩
      · exact ⟨x,h,rfl⟩
      · exact False.elim (ex.1 _ (incl i) _ (incl j) (by rwa [← map_add]))
    · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact incl i
  · rintro ⟨A,rfl⟩
    constructor
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ⟨c,hc,eq⟩
      rw [← map_add] at eq
      exact frame_free a ha b hb ((A.injective eq) ▸ hc)
    · rintro ⟨L,_,plane⟩
      have p (x) (hx : x ∈ S₅) : (L.comp A.toLinearMap) x = 1 := plane _ ⟨x,hx,rfl⟩
      exact no_plane ⟨_,fun e => one_ne_zero ((p _ ⟨0,rfl⟩).symm.trans
        (DFunLike.congr_fun e _)),p⟩

private theorem auto_ext {A B : Aut4} (h : ∀ i, A (unit i) = B (unit i)) : A = B := by
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun K (Fin 4)).ext
  intro i
  rw [Pi.basisFun_apply]
  exact h i

/-- Every permutation of the five points extends uniquely to an automorphism. -/
theorem permute (p : Equiv.Perm (Fin 5)) :
    ∃! A : Aut4, ∀ i, A (frame i) = frame (p i) := by
  let b := Pi.basisFun K (Fin 4)
  let F := b.constr K (fun i : Fin 4 => frame (p i.succ))
  have onUnit (i : Fin 4) : F (unit i) = frame (p i.succ) := by
    rw [show unit i = b i from (Pi.basisFun_apply ..).symm]
    exact b.constr_basis K _ i
  have onFrame (i : Fin 5) : F (frame i) = frame (p i) := by
    cases i using Fin.cases with
    | succ j => exact onUnit j
    | zero =>
      change F topVector = frame (p 0)
      rw [← top_sum,map_sum]
      simp_rw [onUnit]
      have eq := (Equiv.sum_comp p frame).trans frame_sum
      rw [Fin.sum_univ_succ] at eq
      exact add_left_cancel (eq.trans (double (frame (p 0))).symm)
  have surj : Function.Surjective F := by
    intro x
    have pre (j : Fin 5) : F (frame (p.symm j)) = frame j := by simp [onFrame]
    rcases pairs x with ⟨i,rfl⟩|⟨i,j,rfl⟩
    · exact ⟨_,pre i⟩
    · exact ⟨_,(map_add F _ _).trans (congrArg₂ (· + ·) (pre i) (pre j))⟩
  let A := LinearEquiv.ofBijective F ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩
  refine ⟨A,onFrame,fun B h => auto_ext (fun i => ?_)⟩
  exact (h i.succ).trans (onFrame i.succ).symm

private def columns (A : Aut4) : {s : Fin 4 → V // LinearIndependent K s} :=
  ⟨A ∘ (Pi.basisFun K (Fin 4)), (Pi.basisFun K (Fin 4)).linearIndependent.map'
    A.toLinearMap (LinearMap.ker_eq_bot.mpr A.injective)⟩

theorem group_order : Nat.card Aut4 = 20160 := by
  have dim : finrank K V = 4 := by simp [V]
  have bij : Function.Bijective columns := by
    constructor
    · intro A B h
      apply auto_ext
      intro i
      have eq := congrFun (congrArg Subtype.val h) i
      simpa [columns,Pi.basisFun_apply,unit] using eq
    · rintro ⟨s,hs⟩
      have size : Fintype.card (Fin 4) = finrank K V := by simp [dim]
      let b := basisOfLinearIndependentOfCardEqFinrank hs size
      refine ⟨(Pi.basisFun K (Fin 4)).equiv b (Equiv.refl _),Subtype.ext ?_⟩
      change (⇑((Pi.basisFun K (Fin 4)).equiv b (Equiv.refl _)) ∘ ⇑(Pi.basisFun K (Fin 4))) = s
      funext i
      rw [Function.comp_apply,Basis.equiv_apply,Equiv.refl_apply]
      exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hs size) i
  rw [Nat.card_congr (Equiv.ofBijective columns bij),card_linearIndependent dim.ge,dim]
  simp only [K,ZMod.card]
  decide +kernel

private abbrev Family := { S : Set V // Exceptional S }

private def orbit (A : Aut4) : Family :=
  ⟨A '' S₅,(classification _).mpr ⟨A,rfl⟩⟩

theorem size_of_exceptional {S : Set V} (h : Exceptional S) : Nat.card S = 5 := by
  obtain ⟨A,rfl⟩ := (classification _).mp h
  rw [S₅,← Set.range_comp,Nat.card_congr
    (Equiv.ofInjective (A ∘ frame) (A.injective.comp frame_distinct)).symm]
  simp

private def reorder (p : Equiv.Perm (Fin 5)) : Aut4 := (permute p).choose

private theorem reorder_frame (p : Equiv.Perm (Fin 5)) (i) :
    reorder p (frame i) = frame (p i) := (permute p).choose_spec.1 i

private theorem same_orbit (A : Aut4) (p : Equiv.Perm (Fin 5)) :
    orbit ((reorder p).trans A) = orbit A := by
  apply Subtype.ext
  change (reorder p).trans A '' Set.range frame = A '' Set.range frame
  rw [← Set.range_comp,← Set.range_comp]
  exact (congrArg Set.range (show (⇑((reorder p).trans A) ∘ frame) = (A ∘ frame) ∘ p from
    funext fun i => congrArg A (reorder_frame p i))).trans (p.surjective.range_comp _)

private theorem same_frames {A B : Aut4} (eq : orbit A = orbit B) :
    ∃ p : Equiv.Perm (Fin 5), A = (reorder p).trans B := by
  have hp (i : Fin 5) : ∃ j, A (frame i) = B (frame j) := by
    have h : A (frame i) ∈ (orbit B).val := eq ▸
      (show A (frame i) ∈ (orbit A).val from ⟨_,⟨i,rfl⟩,rfl⟩)
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := h
    exact ⟨j,hj.symm⟩
  choose f hf using hp
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j e => frame_distinct (A.injective ((hf i).trans
      ((congrArg (fun k => B (frame k)) e).trans (hf j).symm))),rfl⟩
  let p := Equiv.ofBijective f bij
  refine ⟨p,auto_ext (fun i => ?_)⟩
  exact (hf i.succ).trans (congrArg B (reorder_frame p i.succ).symm)

/-- The cardinalities are computed in the kernel from ordered bases
and their five-point orderings. -/
theorem exceptional_count : Nat.card {S : Set V // Exceptional S} = 168 := by
  have chooseRep (S : Family) : ∃ A : Aut4, orbit A = S := by
    obtain ⟨A,h⟩ := (classification _).mp S.property
    exact ⟨A,Subtype.ext h.symm⟩
  choose rep rep_eq using chooseRep
  let F : Family × Equiv.Perm (Fin 5) → Aut4 := fun z => (reorder z.2).trans (rep z.1)
  have over (s : Family) (p) : orbit (F (s,p)) = s := (same_orbit _ _).trans (rep_eq s)
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨s,p⟩ ⟨t,q⟩ h
      have st := (over s p).symm.trans ((congrArg orbit h).trans (over t q))
      subst t
      have pq : p = q := by
        apply Equiv.ext
        intro i
        have e := (rep s).injective (show rep s (reorder p (frame i)) =
          rep s (reorder q (frame i)) from DFunLike.congr_fun h (frame i))
        rw [reorder_frame,reorder_frame] at e
        exact frame_distinct e
      rw [pq]
    · intro A
      obtain ⟨p,h⟩ := same_frames (rep_eq (orbit A)).symm
      exact ⟨(orbit A,p),h.symm⟩
  have eq := (Nat.card_congr (Equiv.ofBijective F bij)).trans group_order
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 5)),Fintype.card_perm,
    Fintype.card_fin] at eq
  change Nat.card Family * 120 = 20160 at eq
  change Nat.card Family = 168
  omega

end
end HomologicalSnark.DimensionFour
