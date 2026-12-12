import HomologicalSnark.TransferCertificate
import HomologicalSnark.FlowerWalks

/-! The all-length Flower transfer certificate. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/
namespace HomologicalSnark.FlowerTransfer

structure ProductState where
  matrix : Matrix
  nonzero : Bool
  phase : Nat

private def same (a b : ProductState) : Bool :=
  a.phase == b.phase && a.nonzero == b.nonzero && a.matrix == b.matrix

private theorem same_sound {a b : ProductState} (h : same a b = true) : a = b := by
  cases a; cases b
  simp only [same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  rfl

def phase (n : Nat) : Nat := if n < 5 then n else 5 + (n-5)%2

private theorem phase_succ (n : Nat) : phase (n+1) = if phase n = 6 then 5 else phase n + 1 := by
  unfold phase
  split <;> split <;> split <;> omega

def after (p : ProductState) (u : Letter) : ProductState :=
  ⟨step p.matrix u, p.nonzero || u != 0, if p.phase = 6 then 5 else p.phase + 1⟩

def productState (w : List Letter) : ProductState := ⟨run w, w.any (· != 0), phase w.length⟩

theorem product_append_one (w : List Letter) (u : Letter) :
    productState (w ++ [u]) = after (productState w) u := by
  simp [productState, run, after, List.foldl_append, phase_succ] <;> rfl

private def row (i : Nat) := ((certificateBlocks[i/32]?.getD #[])[i%32]?).getD (0, #[])

private def columnOffsets : Array Nat := Array.ofFn fun b : State =>
  27 * ((List.finRange 27).filter fun c => c.val < b.val && label c == label b).length

private def represented (i : Nat) : ProductState :=
  let code := (row i).1
  let tag := (code / 16) % 8
  let M := if tag = 4 then initial else Array.ofFn fun b : State =>
    if (label b).toNat = tag then BitVec.ofNat 27 ((code / 128) >>> (columnOffsets[b.val]?.getD 0))
    else 0
  ⟨M, code.testBit 3, code % 8⟩

private def successor (i : Nat) (u : Letter) : Nat := (row i).2[u.toNat]?.getD rowCount
private def letters : List Letter := [0,1,2,3]
private theorem mem_letters : ∀ u : Letter, u ∈ letters := by decide

private def good (p : ProductState) : Bool := p.phase != 5 || trace p.matrix == p.nonzero

private def checkRow (i : Nat) : Bool :=
  good (represented i) && letters.all fun u =>
    let j := successor i u
    decide (j < rowCount) && same (after (represented i) u) (represented j)

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private def checkBlock (b : Nat) : Bool :=
  (List.range (min 16 (rowCount - 16*b))).all fun j => checkRow (16*b+j)

/- Each block is a separate kernel reduction so the checker can discard its working memory. -/
set_option Elab.async false

private theorem block0 : checkBlock 0 = true := by decide +kernel
private theorem block1 : checkBlock 1 = true := by decide +kernel
private theorem block2 : checkBlock 2 = true := by decide +kernel
private theorem block3 : checkBlock 3 = true := by decide +kernel
private theorem block4 : checkBlock 4 = true := by decide +kernel
private theorem block5 : checkBlock 5 = true := by decide +kernel
private theorem block6 : checkBlock 6 = true := by decide +kernel
private theorem block7 : checkBlock 7 = true := by decide +kernel
private theorem block8 : checkBlock 8 = true := by decide +kernel
private theorem block9 : checkBlock 9 = true := by decide +kernel
private theorem block10 : checkBlock 10 = true := by decide +kernel
private theorem block11 : checkBlock 11 = true := by decide +kernel
private theorem block12 : checkBlock 12 = true := by decide +kernel
private theorem block13 : checkBlock 13 = true := by decide +kernel
private theorem block14 : checkBlock 14 = true := by decide +kernel
private theorem block15 : checkBlock 15 = true := by decide +kernel
private theorem block16 : checkBlock 16 = true := by decide +kernel
private theorem block17 : checkBlock 17 = true := by decide +kernel
private theorem block18 : checkBlock 18 = true := by decide +kernel
private theorem block19 : checkBlock 19 = true := by decide +kernel
private theorem block20 : checkBlock 20 = true := by decide +kernel
private theorem block21 : checkBlock 21 = true := by decide +kernel
private theorem block22 : checkBlock 22 = true := by decide +kernel
private theorem block23 : checkBlock 23 = true := by decide +kernel
private theorem block24 : checkBlock 24 = true := by decide +kernel
private theorem block25 : checkBlock 25 = true := by decide +kernel
private theorem block26 : checkBlock 26 = true := by decide +kernel
private theorem block27 : checkBlock 27 = true := by decide +kernel
private theorem block28 : checkBlock 28 = true := by decide +kernel
private theorem block29 : checkBlock 29 = true := by decide +kernel
private theorem block30 : checkBlock 30 = true := by decide +kernel
private theorem block31 : checkBlock 31 = true := by decide +kernel
private theorem block32 : checkBlock 32 = true := by decide +kernel
private theorem block33 : checkBlock 33 = true := by decide +kernel
private theorem block34 : checkBlock 34 = true := by decide +kernel
private theorem block35 : checkBlock 35 = true := by decide +kernel
private theorem block36 : checkBlock 36 = true := by decide +kernel
private theorem block37 : checkBlock 37 = true := by decide +kernel
private theorem block38 : checkBlock 38 = true := by decide +kernel
private theorem block39 : checkBlock 39 = true := by decide +kernel
private theorem block40 : checkBlock 40 = true := by decide +kernel
private theorem block41 : checkBlock 41 = true := by decide +kernel
private theorem block42 : checkBlock 42 = true := by decide +kernel
private theorem block43 : checkBlock 43 = true := by decide +kernel
private theorem block44 : checkBlock 44 = true := by decide +kernel
private theorem block45 : checkBlock 45 = true := by decide +kernel
private theorem block46 : checkBlock 46 = true := by decide +kernel
private theorem block47 : checkBlock 47 = true := by decide +kernel
private theorem block48 : checkBlock 48 = true := by decide +kernel
private theorem block49 : checkBlock 49 = true := by decide +kernel
private theorem block50 : checkBlock 50 = true := by decide +kernel
private theorem block51 : checkBlock 51 = true := by decide +kernel

private theorem checkedBlock (b : Nat) (h : b < 52) : checkBlock b = true := by
  match b with
  | 0 => exact block0
  | 1 => exact block1
  | 2 => exact block2
  | 3 => exact block3
  | 4 => exact block4
  | 5 => exact block5
  | 6 => exact block6
  | 7 => exact block7
  | 8 => exact block8
  | 9 => exact block9
  | 10 => exact block10
  | 11 => exact block11
  | 12 => exact block12
  | 13 => exact block13
  | 14 => exact block14
  | 15 => exact block15
  | 16 => exact block16
  | 17 => exact block17
  | 18 => exact block18
  | 19 => exact block19
  | 20 => exact block20
  | 21 => exact block21
  | 22 => exact block22
  | 23 => exact block23
  | 24 => exact block24
  | 25 => exact block25
  | 26 => exact block26
  | 27 => exact block27
  | 28 => exact block28
  | 29 => exact block29
  | 30 => exact block30
  | 31 => exact block31
  | 32 => exact block32
  | 33 => exact block33
  | 34 => exact block34
  | 35 => exact block35
  | 36 => exact block36
  | 37 => exact block37
  | 38 => exact block38
  | 39 => exact block39
  | 40 => exact block40
  | 41 => exact block41
  | 42 => exact block42
  | 43 => exact block43
  | 44 => exact block44
  | 45 => exact block45
  | 46 => exact block46
  | 47 => exact block47
  | 48 => exact block48
  | 49 => exact block49
  | 50 => exact block50
  | 51 => exact block51
  | n + 52 => omega

private theorem checkedAt (i : Nat) (hi : i < rowCount) : checkRow i = true := by
  have bound : i < 817 := hi
  have ok := checkedBlock (i/16) (by omega)
  have off : i%16 < min 16 (rowCount - 16*(i/16)) := by unfold rowCount; omega
  have h := List.all_eq_true.mp ok (i%16) (List.mem_range.mpr off)
  have eq : 16*(i/16)+i%16 = i := by omega
  simpa only [eq] using h

private theorem represented_all (w : List Letter) :
    ∃ i, i < rowCount ∧ productState w = represented i := by
  induction w using snocInduction with
  | nil => exact ⟨0, by decide, same_sound (by decide +kernel)⟩
  | snoc w u ih =>
    obtain ⟨i,hi,eq⟩ := ih
    have rowOK := checkedAt i hi
    simp only [checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at rowOK
    obtain ⟨bound, valid⟩ := rowOK.2 u (mem_letters u)
    exact ⟨successor i u, bound, by rw [product_append_one, eq]; exact same_sound valid⟩

/-- The transfer computation in Theorem 4.1, quantified over all odd lengths. -/
theorem odd_twisted_trace (w : List Letter) (large : 5 ≤ w.length) (odd : w.length % 2 = 1) :
    (∃ a, Path a w (twistState a)) ↔ ∃ u ∈ w, u ≠ 0 := by
  obtain ⟨i,hi,eq⟩ := represented_all w
  have rowOK := checkedAt i hi
  simp only [checkRow, Bool.and_eq_true] at rowOK
  have passed := rowOK.1
  rw [← eq] at passed
  have five : phase w.length = 5 := by unfold phase; split <;> omega
  simp only [good, productState, five, bne_self_eq_false, Bool.false_or, beq_iff_eq] at passed
  rw [← trace_iff_path, passed, List.any_eq_true]
  simp only [bne_iff_ne]

end HomologicalSnark.FlowerTransfer
