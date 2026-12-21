/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Kernel
import JFlat.PortLift
import JFlat.IntegralIndex

/-! The polynomial degree-one slice of the original disk lattice. No
specialization loses a vector on the source. On the target, evaluating
at one retains both allowed powers, whereas evaluating at zero forgets
the degree minus four rows. -/
namespace JFlat.Disk.W4Index.Slice
noncomputable section
open Integral Matrix Polynomial
variable {t small enlarged : Frame} {z : WResult}

def Piece (t : Frame) (d : ℤ) (v : Fin 180 → S) : Prop :=
  ∀ i, Homogeneous (v i).coeff (d - degree t 0 i)

theorem empty_piece (h : weights t = true) {v : Fin 180 → S} (g : Piece t (-5) v) :
    v = 0 := by
  funext i
  by_contra nz
  obtain ⟨k,hk,_⟩ := GradedDet.entry (g i) nz
  have := (grading h i).1
  omega

theorem slot_injective : Function.Injective slot := by
  intro i j e
  have := congrArg Fin.val e
  simp only [slot] at this
  exact Fin.ext (by omega)

theorem read_slot (x : Space) (j : Fin 20) : extendOne.mulVec x (slot j) = x j := by
  have row : extendOne (slot j) = Pi.single j 1 := by
    funext k
    change extendOne.col k (slot j) = _
    rw [included]
    simp [Pi.single_apply,slot_injective.eq_iff,eq_comm]
  rw [mulVec,row,single_dotProduct,one_mul]

theorem extend_injective : Function.Injective extendOne.mulVec := by
  intro x y h
  funext j
  rw [← read_slot x j,← read_slot y j,h]

theorem off_slot (x : Space) (i : Fin 180) (no : ¬∃ j, slot j = i) :
    extendOne.mulVec x i = 0 := by
  rw [mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  change extendOne.col j i * x j = 0
  have ne : i ≠ slot j := fun e => no ⟨j,e.symm⟩
  rw [included]
  simp [ne]

/-- All degree-one vectors have unique constant coordinates on the
twenty slots. This also identifies reduction on that piece. -/
theorem coordinates (h : weights t = true) (v : Fin 180 → S) :
    Piece t 1 v ↔ ∃! x : Space, v = C ∘ extendOne.mulVec x := by
  constructor
  · intro g
    let x : Space := fun j => (v (slot j)).eval 1
    have eq : v = C ∘ extendOne.mulVec x := by
      funext i
      by_cases yes : ∃ j, slot j = i
      · obtain ⟨j,rfl⟩ := yes
        rw [Function.comp_apply,read_slot]
        have d := (degree_one h (slot j)).mpr ⟨j,rfl⟩
        change v (slot j) = C ((v (slot j)).eval 1)
        by_cases nz : v (slot j) = 0
        · simp [nz]
        obtain ⟨k,hk,e⟩ := GradedDet.entry (g (slot j)) nz
        rw [show k = 0 by omega,pow_zero,mul_one] at e
        exact e
      · rw [Function.comp_apply,off_slot x i yes,map_zero]
        by_contra nz
        obtain ⟨k,hk,_⟩ := GradedDet.entry (g i) nz
        have := (grading h i).1
        exact yes ((degree_one h i).mp (by omega))
    refine ⟨x,eq,?_⟩
    intro y hy
    apply extend_injective
    funext i
    exact C_injective (congrFun (hy.symm.trans eq) i)
  · rintro ⟨x,rfl,_⟩ i k nz
    have yes : ∃ j, slot j = i := by
      by_contra no
      simp [off_slot x i no] at nz
    rw [(degree_one h i).mpr yes]
    by_cases a : k = 0
    · simp [a]
    simp [coeff_C,a] at nz

def polyOut (t : Frame) (z : WResult) :=
  Transfer.polynomial (fun _ => 1) (degree t 1) 1 (out z)

theorem row (x : Space) (i : Fin 168) :
    (polyOut t z).mulVec (C ∘ x) i =
      C ((out z).mulVec x i) * X ^ Transfer.exponent 2 (degree t 1 i) := by
  simp only [polyOut,Transfer.polynomial,mulVec,dotProduct,Function.comp_apply,
    map_sum,map_mul,Finset.sum_mul,show (1 : ℤ) + 1 = 2 by decide]
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

theorem integral_kernel (x : Space) :
    (polyOut t z).mulVec (C ∘ x) = 0 ↔ x ∈ cycles z := by
  change _ ↔ (out z).mulVec x = 0
  constructor
  · intro h
    funext i
    have e := congrFun h i
    rw [row,Pi.zero_apply] at e
    exact C_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero _ X_ne_zero))
  · intro h
    funext i
    rw [row,h,Pi.zero_apply,map_zero,zero_mul,Pi.zero_apply]

theorem shift_checked (trace : wFrames = some (t,small,enlarged))
    (result : w4FromRotation = some z) : shifts t z = true := by
  have h := checked
  rw [trace,result] at h
  exact (Bool.and_eq_true_iff.mp h).2

theorem shift_entry (h : shifts t z = true) (i : Fin 168) (j : Fin 20) :
    (out z i j ≠ 0 → degree t 1 i = 2 ∨ degree t 1 i = -4) ∧
    reduced z i j = if degree t 1 i = 2 then out z i j else 0 := by
  have q := List.all_eq_true.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp h).2 j (List.mem_finRange j)) i (List.mem_finRange i)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp q
  simp only [Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at a
  unfold out reduced decode digit
  rw [eq_of_beq b]
  cases e : (bitsAt (pick slot z.unit.d[0]!) j.val).testBit i.val <;>
    simp [e] at a ⊢
  exact a

/-- The polynomial matrix is uniquely determined by the disk degrees
and the matrix at one. Its specialization at zero is the raw reduction. -/
theorem recover (h : shifts t z = true) :
    (∀ j, degree t 3 (src4 j) = 0) ∧
    (polyOut t z).map (eval 1) = out z ∧ (polyOut t z).map (eval 0) = reduced z ∧
    ∀ A : Matrix (Fin 168) (Fin 20) S,
      (∀ i j, Homogeneous (A i j).coeff (2 - degree t 1 i)) →
      A.map (eval 1) = out z → A = polyOut t z := by
  have gr : Transfer.Graded (fun _ => 1) (degree t 1) 1 (out z) := by
    intro i j nz
    rcases (shift_entry h i j).1 nz with e|e
    · exact ⟨0,by change 2 - degree t 1 i = _; rw [e]; decide⟩
    · exact ⟨1,by change 2 - degree t 1 i = _; rw [e]; decide⟩
  refine ⟨fun j => eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 j
    (List.mem_finRange j)),Transfer.at_one _ _ _ _,?_,?_⟩
  · rw [polyOut,gr.at_zero]
    ext i j
    simpa [Transfer.specialize,eq_comm] using (shift_entry h i j).2.symm
  · intro A w e
    have p := (Transfer.reconstruct (a := fun _ => 1) (b := degree t 1) (s := 1) A w).2
    rw [e] at p
    exact p.symm

end
end JFlat.Disk.W4Index.Slice
