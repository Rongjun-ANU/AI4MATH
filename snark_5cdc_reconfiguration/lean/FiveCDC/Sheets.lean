-- Gemini 4 Neon, GPT 6.3 Astra and Igniz
import FiveCDC.Columns
namespace FiveCDC.Parallel
open Graph
variable {n m w : Nat} {L : Stars (Fin n) (Fin m)} {C : Matrix (Fin m)}
def slot (C : Matrix (Fin m)) (i : Col) := (List.finRange m).map (fun e => C e i)
def concatSlots (C : Matrix (Fin m)) (l : List Col) := l.flatMap (slot C)

def Checked (L : Stars (Fin n) (Fin m)) (C : Matrix (Fin m)) (w : Nat) :=
  (∀ v i, C (L v 0) i ^^^ C (L v 1) i ^^^ C (L v 2) i = 0) ∧
  (∀ e, allOn w (atleast w 2 (C e)) ∧ atleast w 3 (C e) = 0) ∧
  (∀ i j : Col, i ≤ j → allOn w (compareCols (ones w) (slot C i) (slot C j) (ones w))) ∧
  rising w (concatSlots C (List.finRange 5))
instance (L : Stars (Fin n) (Fin m)) (C : Matrix (Fin m)) (w : Nat) :
    Decidable (Checked L C w) := by unfold Checked; infer_instance

theorem Checked.valid (a : Checked L C w) (r : Fin w) :
    Valid (code L) (read C r.val) := by
  constructor
  · intro i v
    have z := congrArg (fun d : Nat => d.testBit r.val) (a.1 v i)
    simp only [Nat.testBit_xor,Nat.zero_testBit] at z
    exact z
  · intro e
    have lo := (atleast_spec r.isLt 2 (C e)).mp ((a.2.1 e).1.bit r.isLt)
    have hi : ¬ 3 ≤ addAll (fun i => ((C e i).testBit r.val).toNat) := by
      intro h
      have z := (atleast_spec r.isLt 3 (C e)).mpr h
      rw [(a.2.1 e).2,Nat.zero_testBit] at z
      contradiction
    rw [sum_eq] at lo hi
    exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)) lo

def Checked.atRow (a : Checked L C w) (r : Fin w) : State (code L) :=
  state ⟨_,a.valid r⟩

theorem Checked.inj (a : Checked L C w) : Function.Injective a.atRow := by
  intro r s e
  have inc (u : Fin w) : Monotone fun i => value u.val (slot C i) := by
    intro i j p
    have q := (a.2.2.1 i j p).bit u.isLt
    have d := (compare_spec u.isLt _ _ (by simp [slot]) _).mp q
    exact d.elim (·.le) (fun t => t.1.le)
  obtain ⟨σ,h⟩ := state_eq.mp e
  have o := ordered_perm (inc r) (inc s) σ (by
    intro i; rw [slot,slot,serial_map,serial_map]
    exact congrArg (serial (List.finRange m)) (h i))
  have g (i : Col) : read C r.val i = read C s.val i := by
    have z : value r.val (slot C i) = value s.val (slot C i) := congrFun o i
    rw [slot,serial_map,serial_map] at z
    exact funext fun e => serial_inj z e (List.mem_finRange e)
  apply a.2.2.2.mono.injective
  apply value_congr
  unfold concatSlots
  rw [List.map_flatMap,List.map_flatMap]
  congr 1
  funext i
  simp only [slot,List.map_map]
  exact congrArg (fun f => (List.finRange m).map f) (g i)

theorem Checked.total_eq (a : Checked L C w) (b : total (code L) ≤ w) :
    total (code L) = w := by
  have z := Fintype.card_le_of_injective _ a.inj
  rw [Fintype.card_fin] at z
  exact le_antisymm b z

noncomputable def Checked.equiv (a : Checked L C w) (b : total (code L) ≤ w) :
    Fin w ≃ State (code L) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨a.inj,(Fintype.card_fin w).trans (a.total_eq b).symm⟩)
end FiveCDC.Parallel
