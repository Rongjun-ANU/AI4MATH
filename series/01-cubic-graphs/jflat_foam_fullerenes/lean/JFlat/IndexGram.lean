/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.GradedDet
import JFlat.IndexCheck
import JFlat.IntegralIndex
import JFlat.SelectedDescent

/-! The marked raw polynomials are recovered before passing to any
ordinary quotient. The same entries are forced on every placement by
the cut law, at every power of E. -/
namespace JFlat.Disk.W4Index
noncomputable section
open Polynomial Spherical.Fixed Spherical.Fixed.Ordinary Roots

variable {t small enlarged : Frame} {j n : ℕ} {s : ℤ} {g : Bits} {z : WResult}

def d (t : Frame) (j n : Nat) := fun i : Fin n => degree t j i

def mon (w : ℤ) (b : Bool) : Integral.S :=
  if b then X ^ (w / 6).toNat else 0

theorem read_mon {w : ℤ} {b : Bool} (h : (b == false || allowed w) = true) (k : ℕ) :
    (mon w b).coeff k = if w = 6 * (k : ℤ) ∧ b = true then 1 else 0 := by
  cases b with
  | false => simp [mon]
  | true =>
    simp [allowed] at h
    simp only [mon,ite_true,coeff_X_pow,and_true]
    split <;> split <;> first | rfl | omega

def gram (t : Frame) (j n : Nat) (g : Bits) : Integral.Sq (Fin n) :=
  Matrix.of fun i k =>
    mon (degree t j i + degree t j k) ((bitsAt g k.val).testBit i.val)

theorem entry (h : unitCheck t j n s g = true) (i k : Fin n) :
    (t.original j k.val).divide = false ∧
    pairing (t.v j k.val) (t.v j i.val) =
      (if (bitsAt g k.val).testBit i.val then 1 else 0) ∧
    (((bitsAt g k.val).testBit i.val == false) ||
      allowed (degree t j i + degree t j k)) = true := by
  have c := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 k (List.mem_finRange k)
  have u := List.all_eq_true.mp (Bool.and_eq_true_iff.mp c).2 i (List.mem_finRange i)
  exact ⟨Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp c).1,
    eq_of_beq (Bool.and_eq_true_iff.mp u).1,(Bool.and_eq_true_iff.mp u).2⟩

theorem coeff (h : unitCheck t j n s g = true) (i k : Fin n) (a : ℕ) :
    ((gram t j n g) i k).coeff a =
      if degree t j i + degree t j k = 6 * (a : ℤ) ∧
        (bitsAt g k.val).testBit i.val = true then 1 else 0 :=
  read_mon (entry h i k).2.2 a

theorem block (h : unitCheck t j n s g = true) :
    GradedDet.Block (gram t j n g) (d t j n) s g := by
  refine ⟨?_,?_,?_⟩
  · intro i k a ne
    rw [coeff h] at ne
    split at ne
    · exact ‹_ ∧ _›.1
    · contradiction
  · have v := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    rw [← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange] at v
    exact v
  · ext i k
    cases e : (bitsAt g k.val).testBit i.val <;>
      simp [gram,decode,mon,digit,e]

structure Data (t : Frame) (z : WResult) : Prop where
  a : unitCheck t 0 180 6 z.unit.g[0]! = true
  b : unitCheck t 1 168 0 z.unit.g[1]! = true
  c : unitCheck t 2 72 0 z.unit.g[2]! = true
  l : unitCheck t 3 84 0 z.unit.g[3]! = true
  p : nullColumn t z.unit.g[0]! first = true
  q : nullColumn t z.unit.g[0]! last = true
  dp : degree t 0 first = 1
  dq : degree t 0 last = 5
  count : (minusOne t).length = 19

theorem of_check (h : check t z = true) : Data t z := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,l⟩,p⟩,q⟩,u⟩,v⟩,w⟩ := h
  exact ⟨a,b,c,l,p,q,u,v,w⟩

theorem data (trace : wFrames = some (t,small,enlarged)) (result : w4FromRotation = some z) :
    Data t z := by
  have h := checked
  rw [trace,result] at h
  exact of_check (Bool.and_eq_true_iff.mp h).1

abbrev rawGram (t : Frame) (z : WResult) := gram t 0 180 z.unit.g[0]!

theorem determinants (h : Data t z) (cert : W4Certificate z) :
    (rawGram t z).det = X^2 ∧ (gram t 1 168 z.unit.g[1]!).det = 1 ∧
    (gram t 2 72 z.unit.g[2]!).det = 1 ∧ (gram t 3 84 z.unit.g[3]!).det = 1 :=
  GradedDet.w4 cert (block h.a) (block h.b) (block h.c) (block h.l)

theorem null (h : Data t z) {k : Fin 180} (ok : nullColumn t z.unit.g[0]! k = true)
    (i : Fin 180) : Integral.atZero (rawGram t z i k) = 0 := by
  change (rawGram t z i k).eval 0 = 0
  rw [← coeff_zero_eq_eval_zero,rawGram,coeff h.a]
  have o := List.all_eq_true.mp ok i (List.mem_finRange i)
  simp only [Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at o
  split
  · rename_i u
    simp only [Nat.cast_zero,mul_zero] at u
    exact False.elim (o.elim (fun f => Bool.noConfusion (f.symm.trans u.2)) (fun f => f u.1))
  · rfl

theorem actual :
    ∃ t small enlarged z, wFrames = some (t,small,enlarged) ∧ w4FromRotation = some z ∧
      (rawGram t z).det = X^2 ∧ (gram t 1 168 z.unit.g[1]!).det = 1 ∧
      (gram t 2 72 z.unit.g[2]!).det = 1 ∧ (gram t 3 84 z.unit.g[3]!).det = 1 ∧
      (∀ v, ((rawGram t z).map Integral.atZero).mulVec v = 0 ↔
        ∀ i, i ≠ first → i ≠ last → v i = 0) ∧
      (∀ v, ∃ w, (rawGram t z).mulVec w = (X : Integral.S) • v) := by
  obtain ⟨t,a,b,e⟩ := actual_frames.2
  obtain ⟨z,f,c⟩ := w4_certificate
  have h := data e f
  obtain ⟨m,o,p,q⟩ := determinants h c
  exact ⟨t,a,b,z,e,f,m,o,p,q,Integral.radical (by decide : first ≠ last) m (null h h.p) (null h h.q),
    Integral.dual_killed (by decide : first ≠ last) m (null h h.p) (null h h.q)⟩

variable {K : Type} [Field K] {r : Roots K} {A : Boundary}
  {Y : Form r A (size t j)} {U : Rows t j n}

/-- No arbitrary tester, saddle or lift is needed to read a raw entry.
The columns here are binary sums of placed incoming generators. -/
theorem placement (h : unitCheck t j n s g = true) (dir : r.Direct t)
    (hj : j < 4) (P : Placed Y U) (i k : Fin n) (a : ℕ) :
    Y.Q a (Form.sum A (P.pieces k)) (Form.sum A (P.pieces i)) = (gram t j n g i k).coeff a := by
  have len := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).1
  have mem (v : Fin n) : t.original j v.val ∈ t.words[j]!.toList := by
    have lt : v.val < t.words[j]!.size := by rw [len]; exact v.isLt
    rw [Frame.original,getElem!_pos t.words[j]! v.val lt]
    exact Array.getElem_mem_toList lt
  have pair := (dir j hj _ (mem k)).1 _ (mem i)
  rw [← U.observe k,← U.observe i] at pair
  have w (b : Term) (m : b ∈ U.records i k) :
      b.weight = degree t j i + degree t j k + 6 * ((0:ℕ) : ℤ) := by
    rw [U.gram_weight i k m,offset,offset,(entry h i k).1,(entry h k i).1]
    simp [degree,add_comm]
  have e := U.permutation i k
  have ev := r.at_weight (fun b m => pair.1 b (e.mem_iff.mp m)) w (3*(a : ℤ))
  rw [(e.map r.closedTerm).sum_eq] at ev
  unfold lists at ev
  rw [pair.2,(entry h i k).2.1] at ev
  apply binary_injective (K:=K)
  rw [Y.combine,perm r (reorder (P.inventory k) (P.inventory i)),← perm r e,ev,coeff h]
  rw [show 2 * (3 * (a : ℤ)) = 6 * (a : ℤ) by omega]
  cases f : (bitsAt g k.val).testBit i.val <;> simp [Roots.val,binary]

end
end JFlat.Disk.W4Index
