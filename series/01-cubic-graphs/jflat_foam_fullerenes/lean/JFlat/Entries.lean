/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.DirectPairs

/-! Matrix entries obtained from closed coloring lists. The constant
coefficient statement quantifies over all compatible homogeneous
polynomials. It does not assert the existence of a particular lift. -/
namespace JFlat.Disk.Roots
noncomputable section
open Parity

variable {K : Type} [Field K] (r : Roots K) {t : Frame} {j m n : ℕ} {s : Square}
    {a : Bits} {lift : Bool}

def Filtered (k : ℕ) (x y : Fibers) (d : ℤ) (b : Bool) : Prop :=
  let z := ((cut k x y).map r.closedTerm).sum
  (∀ v ∈ cut k x y, v.even) ∧
  (if d = 0 then z else 0) = (if b then 1 else 0) ∧
  ∀ q : ℕ →₀ F, Homogeneous q d → z = (if unitValue q = 0 then 0 else 1) →
    q 0 = if b then 1 else 0

theorem filter_sum {k : ℕ} {x y : Fibers} {v w : Column} {b : Bool}
    (h : r.ActualSum k v w x y) (bit : agreesBit v w b = true) :
    r.Filtered k x y (v.degree + w.degree) b := by
  simp only [agreesBit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at bit
  have small : pairing v w = 0 ∨ pairing v w = 1 := by omega
  refine ⟨h.1,?_,?_⟩
  · rw [h.2,← bit.2]
    rcases small with u|u <;> simp [u,val]
  · intro q deg eq
    have z := r.recover_bit _ (show pairing v w < 4 by omega) (unitValue q) (h.2.symm.trans eq)
    rw [constant_term deg,z,← bit.2]
    rcases small with u|u <;> simp [u,digit]

theorem at_index (h : t.prepared j n lift = true) (i : Fin n) :
    t.original j i.val ∈ t.words[j]!.toList ∧
    t.v j i.val = t.observe j (t.original j i.val) ∧
    t.u j i.val = t.saddle j (t.v j i.val) := by
  have g := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 i (List.mem_finRange i)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at g
  refine ⟨?_,g.1.2,g.2⟩
  have size := eq_of_beq (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  have hi : i.val < t.words[j]!.size := by rw [size]; exact i.isLt
  unfold Frame.original
  rw [getElem!_pos t.words[j]! i.val hi]
  exact Array.getElem_mem_toList hi

theorem block_bit {v w : Array Column} (ok : compareBlock m n v w a = true)
    (i : Fin m) (k : Fin n) :
    agreesBit v[k.val]! w[i.val]! ((bitsAt a k.val).testBit i.val) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k
    (List.mem_finRange k)) i (List.mem_finRange i)

def lists (t : Frame) (j i : ℕ) := book t.input j (t.original j i)

def GramSum (t : Frame) (j n : ℕ) (a : Bits) : Prop :=
  ∀ (i k : Fin n), r.Filtered t.input.colors[j]!.size (lists t j k.val) (lists t j i.val)
    ((t.v j k.val).degree + (t.v j i.val).degree) ((bitsAt a k.val).testBit i.val)

def ImageSum (t : Frame) (j m n : ℕ) (a : Bits) : Prop :=
  let d := (j+1)%4
  ∀ (i : Fin m) (k : Fin n), r.Filtered t.input.colors[d]!.size
    (across t.input j (lists t j k.val)) (lists t d i.val)
    ((t.u j k.val).degree + (t.v d i.val).degree) ((bitsAt a k.val).testBit i.val)

theorem gram_sum (dir : r.Direct t) (hj : j < 4) (p : t.prepared j n lift = true)
    (ok : compareBlock n n t.values[j]! t.values[j]! a = true) : r.GramSum t j n a := by
  intro i k
  obtain ⟨hi,vi,_⟩ := at_index p i
  obtain ⟨hk,vk,_⟩ := at_index p k
  have h := (dir j hj _ hk).1 _ hi
  rw [← vk,← vi] at h
  exact r.filter_sum h (block_bit ok i k)

theorem image_sum {other : Bool} (dir : r.Direct t) (hj : j < 4)
    (p : t.prepared j n lift = true) (q : t.prepared ((j+1)%4) m other = true)
    (ok : compareBlock m n t.images[j]! t.values[(j+1)%4]! a = true) :
    r.ImageSum t j m n a := by
  intro i k
  obtain ⟨hi,vi,_⟩ := at_index q i
  obtain ⟨hk,vk,uk⟩ := at_index p k
  have h := (dir j hj _ hk).2 _ hi
  rw [← vk,← uk,← vi] at h
  exact r.filter_sum h (block_bit ok i k)

end
end JFlat.Disk.Roots
