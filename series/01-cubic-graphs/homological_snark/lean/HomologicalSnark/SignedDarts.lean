import HomologicalSnark.RotationMasks
import HomologicalSnark.RotationCensus
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! Normalized permutations and their simultaneous face-colouring equations.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.RotationMasks
open Rotations RotationCensus TruthMasks CutElimination

def Regular (v : Origin) (t : Order) := ∀ s : Point,
  v (t s) = v s ∧ t s ≠ s ∧ t (t s) ≠ s ∧ t (t (t s)) = s

private instance (v t) : Decidable (Regular v t) := by unfold Regular; infer_instance

theorem one_regular : Regular originOne firstNext := by decide +kernel
theorem two_regular : Regular originTwo secondNext := by decide +kernel

variable {v : Origin} {t : Order} (ok : Regular v t)

def spin {v : Origin} {t : Order} (ok : Regular v t) (i : Bits) : Equiv.Perm Point where
  toFun s := if reversed i (v s).val then t (t s) else t s
  invFun s := if reversed i (v s).val then t s else t (t s)
  left_inv := by
    intro s
    have h := (ok s).1
    have k := (ok (t s)).1
    have z := (ok s).2.2.2
    by_cases b : reversed i (v s).val = true <;> simp [h,k,b,z]
  right_inv := by
    intro s
    have h := (ok s).1
    have k := (ok (t s)).1
    have z := (ok s).2.2.2
    by_cases b : reversed i (v s).val = true <;> simp [h,k,b,z]

theorem spin_apply (i : Bits) (s : Point) : spin ok i s =
    if reversed i (v s).val then t (t s) else t s := rfl

theorem spin_valid (i : Bits) : (∀ s, v (spin ok i s) = v s) ∧ ∀ s, spin ok i s ≠ s := by
  constructor
  · intro s
    rw [spin_apply]
    split
    · exact ((ok (t s)).1).trans (ok s).1
    exact (ok s).1
  intro s
  rw [spin_apply]
  split
  · exact (ok s).2.2.1
  exact (ok s).2.1

theorem spin_choice (i : Bits) (s) :
    spin ok i s = spin ok 0 s ↔ reversed i (v s).val = false := by
  have ne := (ok (t s)).2.1
  have zero : reversed 0 (v s).val = false := by simp [reversed]
  rw [spin_apply,spin_apply,zero]
  cases reversed i (v s).val <;> simp [ne]

theorem sign_bit (i : Bits) (j : Nat) :
    (sign j).testBit i.toNat = reversed i j := by
  unfold sign reversed
  split
  · simp
  rw [column_bit,decide_eq_true i.isLt]
  simp [BitVec.getLsbD]

def Valid (u : Point → Bool) (p : Equiv.Perm Point) (x : X) :=
  (∀ e : Fin 27, (u (e,0) ^^ u (e,1)) = x.getLsbD e.val) ∧
    ∀ s, (u s ^^ u (p s)) = x.getLsbD s.1.val

theorem corner_eq (u : Nat → Bool) (i : Bits) (x : X) (s : Point) :
    Holds i.toNat x u (corner v t s) ↔
      (u (address s) ^^ u (address (t s))) =
      if reversed i (v s).val then x.getLsbD (t s).1.val else x.getLsbD s.1.val := by
  simp [Holds,corner,term,evalRow,sign_bit]

theorem solve_iff (i : Bits) (x : X) :
    Solves i.toNat x (system v t) ↔ ∃ u, Valid u (spin ok i) x := by
  have localEq (u : Nat → Bool) :
      (∀ r ∈ system v t, Holds i.toNat x u r) ↔
      Valid (fun s => u (address s)) (spin ok i) x := by
    simp only [system,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
      List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
      List.mem_finRange,forall_const]
    have edge (e) : Holds i.toNat x u (across e) ↔
        (u (address (e,0)) ^^ u (address (e,1))) = x.getLsbD e.val := by
      simp [across,Holds,term,evalRow]
    simp only [edge,corner_eq]
    constructor
    · rintro ⟨all,h⟩
      refine ⟨h,fun s => ?_⟩
      have get (q : Point) : (u (address q) ^^ u (address (t q))) =
          if reversed i (v q).val then x.getLsbD (t q).1.val else x.getLsbD q.1.val := by
        rcases q with ⟨e,j⟩
        fin_cases j
        · exact (all e).1
        · exact (all e).2
      rw [spin_apply]
      split
      next h =>
        have g := get (t (t s))
        rw [(ok s).2.2.2,(ok (t s)).1,(ok s).1,ite_eq_left h,Bool.xor_comm] at g
        exact g
      next h => simpa only [ite_eq_right h] using get s
    · rintro ⟨across,all⟩
      have get (s) : (u (address s) ^^ u (address (t s))) =
          if reversed i (v s).val then x.getLsbD (t s).1.val else x.getLsbD s.1.val := by
        split
        next h =>
          have g := all (t s)
          rw [spin_apply,(ok s).1,ite_eq_left h,(ok s).2.2.2,Bool.xor_comm] at g
          exact g
        next h =>
          have g := all s
          rw [spin_apply,ite_eq_right h] at g
          exact g
      exact ⟨fun e => ⟨get (e,0),get (e,1)⟩,across⟩
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,(localEq u).mp hu⟩
  · rintro ⟨u,hu⟩
    refine ⟨fun d => u (pointAt d),(localEq _).mpr ?_⟩
    simpa only [point_address] using hu

open Presentation BlanusaCensus BinarySubspaces

def codewords (c : Chart) (z : X) :=
  (vectors 9).map c.embed ++ (vectors 9).map fun u => z ^^^ c.embed u

def test (v : Origin) (t : Order) (i : Bits) (x : X) :=
  (allowed (rows (forms v t) x)).testBit i.toNat

theorem test_eq (i : Bits) (x : X) :
    test v t i x = true ↔ ∃ u, Valid u (spin ok i) x :=
  (allowed_bit x _ (system v t) i.isLt).trans (solve_iff ok i x)

theorem count_eq (v t) (c : Chart) (z : X) (i : Bits) :
    counts (hits (forms v t) c z) i.toNat = (codewords c z).countP (test v t i) := by
  simp only [counts,hits,codewords,List.countP_append,List.countP_map,Function.comp_def,
    test,inner,combine_eq,Chart.embed,join_rows]

theorem supported_bit (v t) (c : Chart) (z : X) (g) (i : Bits) :
    (supported (forms v t) c z g).testBit i.toNat = true ↔
      (codewords c z).countP (test v t i) = 2^(10-2*g) := by
  unfold supported
  rw [select_bit _ _ i.isLt,read_digits,count_eq]

theorem bad_bit {G : Presentation 27} (v t) {c : Chart} (hc : Coordinates c G) (i : Bits) :
    (misses (forms v t) c).testBit i.toNat = true ↔
      ∃ x, G.Forbidden x ∧ test v t i x = true := by
  rw [misses,any_bit]
  constructor
  · rintro ⟨a,m,hit⟩
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    have bad := (List.mem_filter.mp mu).2
    have f : G.Forbidden (c.embed u) := by
      by_contra no
      have contra (b : Bool) : b = true → (!b) = true → False := by cases b <;> decide
      exact contra _ ((hc.allowed u).mpr no) bad
    refine ⟨_,f,?_⟩
    simpa only [inner,combine_eq,test,Chart.embed] using hit
  · rintro ⟨x,fx,hit⟩
    have sp : FactorSpan G x := by
      obtain ⟨a,b,d,ha,hb,hd,e⟩ := fx
      have : FactorSpan G (a ^^^ b ^^^ d) := .add (.add (.factor ha) (.factor hb)) (.factor hd)
      exact e ▸ this
    obtain ⟨u,rfl⟩ := (hc.span_eq _).mp sp
    have ne : has c.pool u ≠ true := fun h => (hc.allowed u).mp h fx
    have mem : u ∈ (vectors 9).filter fun w => !has c.pool w :=
      List.mem_filter.mpr ⟨mem_vectors _,by simp [ne]⟩
    refine ⟨_,List.mem_map_of_mem mem,?_⟩
    simpa only [test,Chart.embed,inner,combine_eq] using hit

theorem successful_bit {G : Presentation 27} (v t) {c : Chart} (hc : Coordinates c G)
    (z : X) (g : Nat) (i : Bits) :
    (successful (forms v t) c z g).testBit i.toNat = true ↔
      (codewords c z).countP (test v t i) = 2^(10-2*g) ∧
        ¬ ∃ x, G.Forbidden x ∧ test v t i x = true := by
  have fullbit : full.testBit i.toNat = true := (ones_bit _ _).trans (decide_eq_true i.isLt)
  have inv (b : Bool) : (true ^^ b) = true ↔ ¬ b = true := by cases b <;> decide
  rw [successful,Nat.testBit_and,Bool.and_eq_true,supported_bit,Nat.testBit_xor,
    fullbit,inv,bad_bit _ _ hc]

end HomologicalSnark.RotationMasks
