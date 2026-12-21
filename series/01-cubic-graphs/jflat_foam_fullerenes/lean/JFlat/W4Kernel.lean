/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Slice
import JFlat.KernelRadical

/-! The original W4 disk frame in degree one. The maps at E = 1 and
at E = 0 have different kernels. Both see the same four incoming
columns, which are independent after dividing out the radical. -/
namespace JFlat.Disk.W4Index.Slice
noncomputable section
open Matrix Module Submodule

abbrev Space := Fin 20 → F
def extendOne := decode 180 20 includeOne
def out (z : WResult) := decode 168 20 (pick slot z.unit.d[0]!)
def reduced (z : WResult) := decode 168 20 (pick slot z.raw[0]!)
def tests (z : WResult) := decode 180 20 (pick slot z.base[0]!)
def cols (z : WResult) := decode 20 4 (incoming z)
def rOne : Space := Pi.single 19 1
def cycles (z : WResult) := LinearMap.ker (out z).mulVecLin
def fiberCycles (z : WResult) := LinearMap.ker (reduced z).mulVecLin
def rad (z : WResult) := LinearMap.ker (tests z).mulVecLin

variable {t small enlarged : Frame} {z : WResult}

theorem picked {m n p : ℕ} (f : Fin m → Fin n) (a : Bits) (j : Fin m) :
    (decode p m (pick f a)).col j = (decode p n a).col (f j) := by
  funext i
  simp [col_apply,decode,bitsAt,pick,Array.getD,j.isLt]

theorem included (j : Fin 20) : extendOne.col j = Pi.single (slot j) 1 := by
  funext i
  simp [extendOne,includeOne,decode,bitsAt,Array.getD,j.isLt,digit,unitBit,
    Nat.testBit_two_pow,Pi.single_apply,Fin.ext_iff,eq_comm]

theorem restrict (p : ℕ) (a : Bits) :
    decode p 180 a * extendOne = decode p 20 (pick slot a) := by
  ext i j
  exact congrFun (show (decode p 180 a * extendOne).col j =
      (decode p 20 (pick slot a)).col j by
    rw [col_mul_eq_mulVec_col,included,mulVec_single_one,picked]) i

theorem include_rOne : extendOne.mulVec rOne = Pi.single first 1 := by
  rw [rOne,mulVec_single_one,included]
  rfl

theorem nonzero : rOne ≠ 0 := by
  intro h
  have := congrFun h 19
  simp [rOne] at this

/-- Each entry refers to the original disk coordinates, with the same
injection into the 180 coordinates before and after specialization. -/
structure Facts (t : Frame) (z : WResult) : Prop where
  grades : weights t = true
  rank : (out z).rank = 16
  rank_zero : (reduced z).rank = 15
  rank_tests : (tests z).rank = 19
  null : rOne ∈ rad z
  killed : rOne ∈ fiberCycles z
  before : extendOne * cols z = decode 180 4 (pick src4 z.unit.d[3]!)
  after : extendOne * cols z = decode 180 4 (pick src4 z.raw[3]!)
  compose : out z * cols z = 0
  compose_zero : reduced z * cols z = 0
  detected : (tests z * cols z).rank = 4

theorem of_check (h : check t z = true) : Facts t z := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d,a⟩,b⟩,g⟩,r⟩,s⟩,u⟩,v⟩,x⟩,y⟩,e⟩,p⟩ := h
  refine ⟨d,rank_sound a,rank_sound b,rank_sound g,?_,?_,product_matrix u 180,
    product_matrix v 180,zero_sound x 168,zero_sound y 168,?_⟩
  · change (tests z).mulVec rOne = 0
    rw [rOne,mulVec_single_one]
    funext i
    simp [tests,decode,eq_of_beq r,digit]
  · change (reduced z).mulVec rOne = 0
    rw [rOne,mulVec_single_one]
    funext i
    simp [reduced,decode,eq_of_beq s,digit]
  · unfold tests cols
    rw [product_matrix e 180]
    exact rank_sound p

theorem facts (trace : wFrames = some (t,small,enlarged)) (result : w4FromRotation = some z) :
    Facts t z := by
  have h := checked
  rw [trace,result] at h
  exact of_check (Bool.and_eq_true_iff.mp h).1

theorem grading (h : weights t = true) (i : Fin 180) :
    ((0 ≤ 1 - degree t 0 i ∧ (1 - degree t 0 i) % 6 = 0) ↔ degree t 0 i = 1) ∧
    (degree t 0 i = 1 ↔ 108 ≤ i.val ∧ i.val < 128) := by
  have step := List.all_eq_true.mp h i (List.mem_finRange i)
  have iff : ∀ x y : Bool, (x == y) = true ↔ (x = true ↔ y = true) := by decide
  rw [Bool.and_eq_true,iff,iff] at step
  simpa only [allowed,decide_eq_true_eq,beq_iff_eq] using step

theorem skip (h : weights t = true) (i : Fin 180) : degree t 0 i ≠ -5 := by
  have := (grading h i).1
  omega

theorem degree_one (h : weights t = true) (i : Fin 180) :
    degree t 0 i = 1 ↔ ∃ j, slot j = i := by
  rw [(grading h i).2]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨i.val - 108,by omega⟩,Fin.ext (by simp only [slot]; omega)⟩
  · rintro ⟨j,rfl⟩
    simp only [slot]
    omega

theorem nullity {m : ℕ} (A : Mat m 20) :
    A.rank + finrank F (LinearMap.ker A.mulVecLin) = 20 := by
  simpa only [Matrix.rank,finrank_pi,Fintype.card_fin] using A.mulVecLin.finrank_range_add_finrank_ker

theorem dims (h : Facts t z) :
    finrank F (cycles z) = 4 ∧ finrank F (fiberCycles z) = 5 ∧ finrank F (rad z) = 1 := by
  have a := nullity (out z)
  have b := nullity (reduced z)
  have g := nullity (tests z)
  rw [h.rank] at a
  rw [h.rank_zero] at b
  rw [h.rank_tests] at g
  unfold cycles fiberCycles rad
  omega

theorem independent (h : Facts t z) :
    LinearIndependent F (fun i => (rad z).mkQ ((cols z).col i)) := by
  apply independent_mod_radical (tests z).mulVecLin (R := rad z) le_rfl
  change LinearIndependent F (tests z * cols z).col
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,← range_mulVecLin,Fintype.card_fin]
  exact h.detected.symm

theorem vanishes {m : ℕ} {B : Mat m 20} (h : B * cols z = 0) (j : Fin 4) :
    (cols z).col j ∈ LinearMap.ker B.mulVecLin := by
  change (B * cols z).col j = 0
  rw [h]
  rfl

/-- The extra cycle in the special fiber is precisely the radical line.
The four integral cycles are already detected by the reduced pairing. -/
theorem split_kernel (h : Facts t z) :
    span F (Set.range (cols z).col) = cycles z ∧ Disjoint (cycles z) (rad z) ∧
    rad z = F ∙ rOne ∧ rOne ∉ cycles z ∧ fiberCycles z = cycles z ⊔ rad z := by
  obtain ⟨dk,df,dr⟩ := dims h
  obtain ⟨eq,sep⟩ := incoming_spans dk (vanishes h.compose) (independent h)
  have line : rad z = F ∙ rOne :=
    (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem rOne _).mpr h.null)
      (by rw [finrank_span_singleton nonzero,dr])).symm
  refine ⟨eq,sep,line,fun m => nonzero (Submodule.disjoint_def.mp sep _ m h.null),?_⟩
  have inc : cycles z ⊔ rad z ≤ fiberCycles z := by
    rw [← eq,line,sup_le_iff,span_le,span_singleton_le_iff_mem]
    refine ⟨?_,h.killed⟩
    rintro _ ⟨i,rfl⟩
    exact vanishes h.compose_zero i
  symm
  apply Submodule.eq_of_le_of_finrank_eq inc
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (cycles z) (rad z)
  rw [sep.eq_bot,finrank_bot] at sum
  omega

/-- Only the smaller space and its two ranks and faithfulness are supplied
by the notebook interpretation. All larger-list data come from the frame. -/
theorem compare (h : Facts t z) (N : Submodule F Space)
    (size : finrank F N = 19) (saved : finrank F ↥(cycles z ⊓ N) = 3)
    (faithful : Disjoint N (rad z)) :
    KernelComparison (cycles z) N (rad z) rOne (cols z).col :=
  kernel_radical (by rw [finrank_pi,Fintype.card_fin]) size (dims h).1 saved
    faithful h.null nonzero (vanishes h.compose) (independent h)

end
end JFlat.Disk.W4Index.Slice
