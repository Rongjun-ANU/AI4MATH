import HomologicalSnark.NamedExamples
import HomologicalSnark.BlanusaCoordinates

/-! Uniqueness of the four-bit kernel on the factor span of the House of Graphs witness.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples.HoG
open Presentation

abbrev Mask := BitVec 30
abbrev Color := BitVec 4
abbrev Coloring := hog20.CycleMap 4

def palette : List Color := [1,2,4,8,15]

/-- The linear section given by the first four factors in the displayed
five-term relation. The fifth factor is their sum. -/
def liftCode (i : Color) : Mask :=
  ([0x0,0x1f59ee75,0x1f5ab775,0x35900,
    0x1f69daaf,0x3034da,0x336dda,0x1f6a83af,
    0x2d9dedda,0x32c403af,0x32c75aaf,0x2d9eb4da,
    0x32f43775,0x2dadd900,0x2dae8000,0x32f76e75] : List Mask)[i.toNat]!

theorem lift_add (i j : Color) :
    liftCode (i ^^^ j) = liftCode i ^^^ liftCode j := by
  have test : ((vectors 4).all fun i => (vectors 4).all fun j =>
      liftCode (i ^^^ j) == liftCode i ^^^ liftCode j) = true := by decide +kernel
  simp only [List.all_eq_true,beq_iff_eq] at test
  exact test i (mem_vectors _) j (mem_vectors _)

theorem lift_cycle (i : Color) : hog20.IsCycle (liftCode i) := by
  have test : (vectors 4).all (fun j => hog20.stars.all (fun s =>
      (0 :: s.pairs).contains (liftCode j &&& s.mask))) = true := by decide +kernel
  simp only [List.all_eq_true,List.contains_iff_mem] at test
  exact test i (mem_vectors _)

private theorem lift_factor {i : Color} (hi : i ∈ palette) : hog20.Factor (liftCode i) := by
  have test : (palette.all fun j => hog20Factors.contains (liftCode j)) = true := by decide +kernel
  simp only [List.all_eq_true,List.contains_iff_mem] at test
  exact (hog20_exact.1 _).mp (test _ hi)

private theorem lift_forbidden {i : Color} (hi : i ≠ 0) : hog20.Forbidden (liftCode i) := by
  let fs := palette.map liftCode
  have test : ((vectors 4).all fun j => j == 0 || fs.any fun x => fs.any fun y =>
      fs.contains (liftCode j ^^^ x ^^^ y)) = true := by decide +kernel
  simp only [List.all_eq_true,List.any_eq_true,List.contains_iff_mem,Bool.or_eq_true,
    beq_iff_eq] at test
  apply tripleFrom_forbidden (fs := fs) _ ((test i (mem_vectors _)).resolve_left hi)
  rintro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact lift_factor hj

def frame (L : Coloring) (i : Color) : Color := L.read (liftCode i)

theorem frame_add (L : Coloring) (i j : Color) :
    frame L (i ^^^ j) = frame L i ^^^ frame L j := by
  unfold frame
  rw [lift_add,L.read_xor (lift_cycle _) (lift_cycle _)]

theorem frame_zero (L : Coloring) : frame L 0 = 0 := by
  rw [frame,show liftCode 0 = 0 by decide +kernel,L.read_zero]

theorem frame_injective {L : Coloring} (sf : L.SumFreeImage) :
    ∀ {i j}, frame L i = frame L j → i = j := by
  intro i j h
  apply Classical.byContradiction
  intro ne
  have hn : i ^^^ j ≠ 0 := fun e => ne (BitVec.xor_eq_zero_iff.mp e)
  have q : frame L (i ^^^ j) ≠ 0 := (sumFree_iff_kernel_avoids L).mp sf _ (lift_forbidden hn)
  exact q (by rw [frame_add,h,BitVec.xor_self]; rfl)

theorem frame_onto {L : Coloring} (sf : L.SumFreeImage) (z : Color) :
    ∃ i, frame L i = z := by
  have nd : ((vectors 4).map (frame L)).Nodup := by
    apply List.pairwise_map.mpr
    exact (show (vectors 4).Nodup by decide +kernel).imp
      (fun h eq => h (frame_injective sf eq))
  by_cases h : z ∈ (vectors 4).map (frame L)
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact ⟨i,hi⟩
  have impossible := (List.nodup_cons.mpr ⟨h,nd⟩).length_le_of_subset
    (show z :: (vectors 4).map (frame L) ⊆ vectors 4 from fun _ _ => mem_vectors _)
  simp only [List.length_cons,List.length_map] at impossible
  omega

/-- Every other color is the sum of two palette elements. -/
private theorem in_palette {L : Coloring} (sf : L.SumFreeImage)
    (x : Mask) (hx : hog20.Factor x) : ∃ i ∈ palette, L.read x = frame L i := by
  have test : ((vectors 4).all fun z => palette.contains z ||
      palette.any fun i => palette.any fun j => i ^^^ j == z) = true := by decide +kernel
  simp only [List.all_eq_true,List.any_eq_true,List.contains_iff_mem,Bool.or_eq_true,
    beq_iff_eq] at test
  obtain ⟨i,hi⟩ := frame_onto sf (L.read x)
  rcases test i (mem_vectors _) with h | ⟨b,hb,c,hc,rfl⟩
  · exact ⟨i,h,hi.symm⟩
  exact (sf _ _ _ (lift_factor hb) (lift_factor hc) hx
    (BitVec.xor_eq_zero_iff.mpr ((frame_add L b c).symm.trans hi))).elim

private abbrev Entry := Mask × List (Mask × Nat)

/-- For each alternative color, the certificate gives an already colored
factor with that color. Its difference from the new factor is forbidden.
The pair of factor indices in a witness is packed in base 32. -/
private def witness (x y : Mask) (w : Nat) :=
  match hog20Factors[w/32]?, hog20Factors[w%32]? with
  | some b, some c => hog20Factors.contains (x ^^^ y ^^^ b ^^^ c)
  | _, _ => false

private theorem witness_sound {x y : Mask} {w : Nat} (h : witness x y w = true) :
    hog20.Forbidden (x ^^^ y) := by
  apply tripleFrom_forbidden (fun z hz => (hog20_exact.1 z).mp hz)
  unfold witness at h
  split at h
  · rename_i b c hb hc
    exact ⟨b,List.mem_of_getElem? hb,c,List.mem_of_getElem? hc,List.contains_iff_mem.mp h⟩
  · contradiction

private def check (known : List Mask) (row : Entry) :=
  hog20Factors.contains row.1 && palette.all fun i =>
    i == code row.1 || row.2.any fun p =>
      known.contains p.1 && code p.1 == i && witness row.1 p.1 p.2

private def Correct (L : Coloring) (xs : List Mask) :=
  ∀ x ∈ xs, hog20.Factor x ∧ L.read x = frame L (code x)

private theorem propagate {L : Coloring} (sf : L.SumFreeImage) {xs : List Mask}
    (known : Correct L xs) (batch : List Entry) (test : batch.all (check xs) = true) :
    Correct L (xs ++ batch.map Prod.fst) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact known _ h
  obtain ⟨⟨x,ws⟩,hm,rfl⟩ := List.mem_map.mp h
  have row := List.all_eq_true.mp test _ hm
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    List.contains_iff_mem,beq_iff_eq] at row
  have factor := (hog20_exact.1 x).mp row.1
  refine ⟨factor,?_⟩
  obtain ⟨i,hi,hx⟩ := in_palette sf x factor
  rcases row.2 i hi with h | ⟨⟨y,w⟩,_,⟨hy,hc⟩,hw⟩
  · exact hx.trans (congrArg (frame L) h)
  obtain ⟨fy,ey⟩ := known y hy
  have eq : L.read x = L.read y := hx.trans ((congrArg (frame L) hc.symm).trans ey.symm)
  have bad := (sumFree_iff_kernel_avoids L).mp sf _ (witness_sound hw)
  exact (bad ((L.read_xor factor.isCycle fy.isCycle).trans (BitVec.xor_eq_zero_iff.mpr eq))).elim

private def anchors := palette.map liftCode

private def batch1 : List Entry := [
  (0x1f5ab96f,[(0x1f59ee75,204),(0x1f5ab775,204),(0x1f69daaf,268),(0x32f76e75,199)]),
  (0x1f69d7d6,[(0x1f59ee75,79),(0x1f5ab775,268),(0x2d9dedda,597),(0x32f76e75,331)]),
  (0x1f976e75,[(0x1f59ee75,76),(0x1f5ab775,270),(0x2d9dedda,432),(0x32f76e75,373)]),
  (0x1fa75aaf,[(0x1f5ab775,206),(0x1f69daaf,76),(0x2d9dedda,38),(0x32f76e75,38)]),
  (0x2cf9d7d6,[(0x1f59ee75,70),(0x1f5ab775,135),(0x1f69daaf,367),(0x2d9dedda,177)]),
  (0x2cf9daaf,[(0x1f59ee75,38),(0x1f5ab775,136),(0x1f69daaf,367),(0x2d9dedda,208)]),
  (0x2d9deeb9,[(0x1f59ee75,67),(0x1f69daaf,628),(0x2d9dedda,205),(0x32f76e75,148)]),
  (0x2d9eb7b9,[(0x1f5ab775,67),(0x1f69daaf,628),(0x2d9dedda,205),(0x32f76e75,148)]),
  (0x336dedda,[(0x1f59ee75,38),(0x1f5ab775,136),(0x1f69daaf,531),(0x32f76e75,202)]),
  (0x336deeb9,[(0x1f59ee75,70),(0x1f69daaf,531),(0x2d9dedda,205),(0x32f76e75,203)]),
  (0x336eb7b9,[(0x1f5ab775,70),(0x1f69daaf,499),(0x2d9dedda,205),(0x32f76e75,143)])]

private def batch2 : List Entry := [
  (0x1f96f97a,[(0x1fa75aaf,46),(0x1f5ab775,270),(0x2d9dedda,401),(0x2cf9d7d6,661)]),
  (0x1fa757d6,[(0x1f5ab775,140),(0x1f69daaf,77),(0x1f5ab96f,207),(0x32f76e75,70)]),
  (0x2afdd97a,[(0x2d9deeb9,107),(0x1f69daaf,334),(0x2d9dedda,138),(0x2cf9d7d6,171)]),
  (0x2aff1775,[(0x2d9eb7b9,107),(0x1f69daaf,430),(0x2d9dedda,141),(0x32f76e75,212)]),
  (0x2aff196f,[(0x2d9eb7b9,106),(0x2d9deeb9,141),(0x1f69daaf,431),(0x32f76e75,213)]),
  (0x2d9f2dcf,[(0x1f5ab775,68),(0x1f69daaf,331),(0x2d9dedda,172),(0x2cf9d7d6,175)]),
  (0x32f6f97a,[(0x1fa75aaf,37),(0x1f5ab775,168),(0x1f69daaf,331),(0x2d9dedda,137)]),
  (0x336f2dcf,[(0x1f5ab775,69),(0x1f69d7d6,498),(0x2d9dedda,172),(0x2cf9d7d6,180)]),
  (0x34f2f7d6,[(0x2d9deeb9,139),(0x1f69daaf,365),(0x2d9dedda,138),(0x32f76e75,203)]),
  (0x34f2faaf,[(0x2d9deeb9,139),(0x1f69daaf,364),(0x2d9dedda,138),(0x32f76e75,202)])]

private def stage := anchors ++ batch1.map Prod.fst

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

theorem factor_code {L : Coloring} (sf : L.SumFreeImage) (x : Mask) (hx : hog20.Factor x) :
    L.read x = frame L (code x) := by
  have initial : Correct L anchors := by
    have test : (palette.all fun i => code (liftCode i) == i) = true := by decide +kernel
    simp only [List.all_eq_true,beq_iff_eq] at test
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact ⟨lift_factor hi,by rw [test _ hi]; rfl⟩
  have h : Correct L stage := propagate sf initial batch1 (by decide +kernel)
  have k := propagate sf h batch2 (by decide +kernel)
  have all : (hog20Factors.all fun f => (stage ++ batch2.map Prod.fst).contains f) = true :=
    by decide +kernel
  simp only [List.all_eq_true,List.contains_iff_mem] at all
  exact (k x (all _ ((hog20_exact.1 _).mpr hx))).2

theorem code_add (x y : Mask) : code (x ^^^ y) = code x ^^^ code y := by
  simp only [code,hogForms,linearForms,BitVec.cons_xor_cons,parity_xor,BitVec.xor_self]
  rfl

theorem span_cycle {x : Mask} (h : FactorSpan hog20 x) : hog20.IsCycle x := by
  induction h with
  | zero => exact hog20.zero_isCycle
  | factor hf => exact hf.isCycle
  | add _ _ ih ik => exact xor_isCycle ih ik

theorem span_code {L : Coloring} (sf : L.SumFreeImage) {x : Mask} (h : FactorSpan hog20 x) :
    L.read x = frame L (code x) := by
  induction h with
  | zero => rw [L.read_zero,show code 0 = 0 by decide +kernel,frame_zero]
  | factor hf => exact factor_code sf _ hf
  | add hx hy ih ik =>
    rw [L.read_xor (span_cycle hx) (span_cycle hy),ih,ik,code_add,frame_add]

/-- Every admissible four-dimensional map restricts to the same kernel. -/
theorem kernel_unique {L : Coloring} (sf : L.SumFreeImage) {x : Mask} (h : FactorSpan hog20 x) :
    L.read x = 0 ↔ code x = 0 := by
  rw [span_code sf h]
  exact ⟨fun e => frame_injective sf (e.trans (frame_zero L).symm),
    fun e => (congrArg (frame L) e).trans (frame_zero L)⟩

theorem common_kernel :
    (∃ L : Coloring, L.SumFreeImage) ∧
    ∀ L K : Coloring, L.SumFreeImage → K.SumFreeImage →
      ∀ x, FactorSpan hog20 x → (L.read x = 0 ↔ K.read x = 0) :=
  ⟨hog20_rank.2.1,fun _ _ sf sg _ h => (kernel_unique sf h).trans (kernel_unique sg h).symm⟩

end HomologicalSnark.NamedExamples.HoG
