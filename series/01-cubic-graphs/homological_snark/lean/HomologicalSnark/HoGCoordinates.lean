import HomologicalSnark.HoGKernel
import HomologicalSnark.BoundarySpan

/-! The sixteen extensions of the House of Graphs factor kernel.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.NamedExamples.HoG
open Presentation BinarySubspaces

/-- One odd cycle whose four parity masks all vanish. -/
def oddCycle : Mask := 0xd03

def oddBit (x : Mask) := parity (List.finRange 30) x

def oddPart (b : Bool) : Mask := if b then oddCycle else 0

theorem odd_cycle : hog20.IsCycle oddCycle := by decide +kernel

theorem odd_data : oddBit oddCycle = true ∧ code oddCycle = 0 := by decide +kernel

theorem even_factors {x : Mask} (hx : hog20.Factor x) : oddBit x = false := by
  have test : (hog20Factors.all fun y => !(oddBit y)) = true := by decide +kernel
  simp only [List.all_eq_true,Bool.not_eq_true'] at test
  exact test x ((hog20_exact.1 x).mpr hx)

theorem even_of_span {x : Mask} (hx : FactorSpan hog20 x) : oddBit x = false := by
  induction hx with
  | zero => decide +kernel
  | factor h => exact even_factors h
  | add _ _ ih ik =>
    unfold oddBit at *
    rw [parity_xor,ih,ik]; rfl

private theorem span_sums {xs : List Mask} (h : ∀ x ∈ xs, FactorSpan hog20 x)
    {x : Mask} (hx : x ∈ sums xs) : FactorSpan hog20 x := by
  induction xs generalizing x with
  | nil =>
    have he : x = 0 := List.mem_singleton.mp hx
    exact he.symm ▸ FactorSpan.zero
  | cons a xs ih =>
    have tail := fun y hy => h y (List.mem_cons_of_mem a (show y ∈ xs from hy))
    rcases List.mem_append.mp hx with hh | hh
    · exact ih tail hh
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hh
    exact .add (h _ List.mem_cons_self) (ih tail hy)

theorem lift_span (i : Color) : FactorSpan hog20 (liftCode i) := by
  have test : ((palette.map liftCode).all fun x => hog20Factors.contains x) = true ∧
      ((vectors 4).all fun j => (sums (palette.map liftCode)).contains (liftCode j)) = true :=
    by decide +kernel
  simp only [List.all_eq_true,List.contains_iff_mem] at test
  exact span_sums (fun x hx => .factor ((hog20_exact.1 x).mp (test.1 x hx)))
    (test.2 _ (mem_vectors _))

theorem lift_right (i : Color) : code (liftCode i) = i := by
  have test : ((vectors 4).all fun j => code (liftCode j) == j) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp test _ (mem_vectors i))

def freeRows : List Mask :=
  [0x32c754b5,0xd79,0xff23d5,0xfeb4da,0x35a4370f,0x1e0eb9a3]

def base := sums freeRows

theorem base_data {x : Mask} (h : x ∈ base) : FactorSpan hog20 x ∧ code x = 0 := by
  let seeds : List Mask := [0x1f5ab96f,0x1f69d7d6,0x1f96f97a,0x1f976e75,0x2afdd97a,0x2cf9d7d6]
  have cert : (seeds.all fun y => hog20Factors.contains y) = true ∧
      freeRows = seeds.map fun y => y ^^^ liftCode (code y) := by decide +kernel
  have gen : ∀ y ∈ freeRows, FactorSpan hog20 y := by
    rw [cert.2]
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact .add (.factor ((hog20_exact.1 _).mp
      (List.contains_iff_mem.mp (List.all_eq_true.mp cert.1 _ hy)))) (lift_span _)
  have test : (base.all fun y => code y == 0) = true := by decide +kernel
  exact ⟨span_sums gen h,beq_iff_eq.mp (List.all_eq_true.mp test _ h)⟩

def Generated (x : Mask) :=
  ∃ (b : Bool) (i : Color) (y : Mask), y ∈ base ∧ x = oddPart b ^^^ (liftCode i ^^^ y)

private theorem generated_zero : Generated 0 := by
  exact ⟨false,0,0,zero_sum_mem _,by decide +kernel⟩

private theorem generated_add {x y : Mask} (hx : Generated x) (hy : Generated y) :
    Generated (x ^^^ y) := by
  obtain ⟨b,i,u,hu,rfl⟩ := hx
  obtain ⟨c,j,v,hv,rfl⟩ := hy
  have e : oddPart (b ^^ c) = oddPart b ^^^ oddPart c := by cases b <;> cases c <;> decide +kernel
  exact ⟨b ^^ c,i ^^^ j,u ^^^ v,span_closed freeRows hu hv,by rw [e,lift_add]; ac_rfl⟩

private theorem generated_cycle {x : Mask} (h : Generated x) : hog20.IsCycle x := by
  obtain ⟨b,i,u,hu,rfl⟩ := h
  have odd : hog20.IsCycle (oddPart b) := by
    unfold oddPart; split
    · exact odd_cycle
    · exact hog20.zero_isCycle
  exact xor_isCycle odd (xor_isCycle (lift_cycle i) (span_cycle (base_data hu).1))

private def inBase (x : Mask) :=
  base.contains (x ^^^ oddPart (oddBit x) ^^^ liftCode (code x))

private theorem inBase_sound {x : Mask} (h : inBase x = true) : Generated x := by
  refine ⟨oddBit x,code x,_,List.contains_iff_mem.mp h,?_⟩
  rw [BitVec.xor_comm (liftCode _),← BitVec.xor_assoc _ _ (liftCode _)]
  simp only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  rw [BitVec.xor_comm x,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

private def stars : List (Star 30) :=
  [(0,8,14),(2,15,18),(1,5,10),(0,1,4),(2,3,4),
    (5,6,7),(13,21,27),(18,22,26),(20,21,24),(22,23,24),
    (3,6,9),(7,20,25),(8,9,11),(10,11,12),(12,13,16),
    (15,16,17),(25,26,29),(27,28,29),(14,17,19),(19,23,28)]

/-- Each row has a fresh pivot edge. After clearing those eleven pivots,
the even incidence equation at each remaining star clears every other edge. -/
private def rows : List (Fin 30 × Mask) :=
  [(0,0x32c754b5),(2,0x32c759cc),(5,0x32387760),(1,0xfeb4da),
    (13,0x35a5a000),(20,0x1ef00000),(6,0x6cb1ac0),(8,0x35900),
    (15,0xce8000),(21,0x2d600000),(22,0x34c00000)]

private def clear : List (Star 30) → Mask → Bool
  | [], active => active == BitVec.allOnes 30
  | s :: ss, active =>
    (s.pairs.all fun y => y &&& active != 0) && clear ss (active ||| s.mask)

private def triangular : List (Fin 30 × Mask) → Mask → Bool
  | [], active => clear stars active
  | (e,x) :: rs, active => inBase x && x.getLsbD e.val && (x &&& active == 0) &&
    triangular rs (active ||| Star.bit e)

private theorem clear_sound (ss : List (Star 30)) (sub : ss ⊆ hog20.stars)
    {a : Mask} (test : clear ss a = true) {x : Mask} (hx : hog20.IsCycle x)
    (zero : x &&& a = 0) : x = 0 := by
  induction ss generalizing a with
  | nil =>
    have eq : a = BitVec.allOnes 30 := beq_iff_eq.mp test
    simpa only [eq,BitVec.and_allOnes] using zero
  | cons s ss ih =>
    simp only [clear,Bool.and_eq_true,List.all_eq_true,bne_iff_ne] at test
    have hs := hx s (sub List.mem_cons_self)
    have here : x &&& s.mask = 0 := by
      rcases List.mem_cons.mp hs with h|h
      · exact h
      apply False.elim (test.1 _ h _)
      rw [BitVec.and_assoc,BitVec.and_comm s.mask,← BitVec.and_assoc,zero]
      simp
    exact ih (fun _ h => sub (List.mem_cons_of_mem s h)) test.2
      (by rw [BitVec.and_or_distrib_left,zero,here]; rfl)

private theorem mark (x : Mask) (e : Fin 30) (h : x.getLsbD e.val = false) :
    x &&& Star.bit e = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have be : (Star.bit e).getLsbD i = decide (e.val = i) := bitAt e ⟨i,hi⟩
  rw [BitVec.getLsbD_and,be]
  by_cases eq : e.val = i
  · subst i; rw [h]; simp
  simp [eq]

private theorem triangular_sound (rs : List (Fin 30 × Mask)) {a : Mask}
    (test : triangular rs a = true) {x : Mask} (hx : hog20.IsCycle x)
    (zero : x &&& a = 0) : Generated x := by
  induction rs generalizing x a with
  | nil =>
    have p : stars.Perm hog20.stars := by decide +kernel
    rw [clear_sound stars p.subset test hx zero]
    exact generated_zero
  | cons r rs ih =>
    obtain ⟨e,y⟩ := r
    simp only [triangular,Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨⟨mem,bit⟩,van⟩,tail⟩ := test
    cases h : x.getLsbD e.val with
    | false =>
      exact ih tail hx (by rw [BitVec.and_or_distrib_left,zero,mark x e h]; rfl)
    | true =>
      have gy := inBase_sound mem
      have z : (x ^^^ y) &&& a = 0 := by
        have eq : (x ^^^ y) &&& a = (x &&& a) ^^^ (y &&& a) := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor]
          cases x.getLsbD i <;> cases y.getLsbD i <;> cases a.getLsbD i <;> rfl
        rw [eq,zero,van]; rfl
      have hz : (x ^^^ y).getLsbD e.val = false := by rw [BitVec.getLsbD_xor,h,bit]; rfl
      have comb := ih tail (xor_isCycle hx (generated_cycle gy))
        (by rw [BitVec.and_or_distrib_left,z,mark _ _ hz]; rfl)
      simpa only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] using generated_add comb gy

theorem generated_iff (x : Mask) : Generated x ↔ hog20.IsCycle x := by
  exact ⟨generated_cycle,fun h =>
    triangular_sound rows (a := 0) (by decide +kernel) h (by simp)⟩

theorem span_iff_even {x : Mask} (hx : hog20.IsCycle x) : FactorSpan hog20 x ↔ oddBit x = false := by
  refine ⟨even_of_span,?_⟩
  obtain ⟨b,i,y,hy,rfl⟩ := (generated_iff x).mpr hx
  have he : FactorSpan hog20 (liftCode i ^^^ y) := .add (lift_span i) (base_data hy).1
  have even := even_of_span he
  cases b
  · intro _
    simpa [oddPart] using he
  · have ho := odd_data.1
    unfold oddBit at *
    simp [oddPart,parity_xor,ho,even]

def kernelList (k : Color) : List Mask := base ++ base.map (fun y => oddCycle ^^^ (liftCode k ^^^ y))

theorem normalized {L : Coloring} (sf : L.SumFreeImage) {k : Color}
    (norm : L.read oddCycle = frame L k) {x : Mask} (hx : hog20.IsCycle x) :
    L.read x = 0 ↔ x ∈ kernelList k := by
  have eval (i : Color) (y : Mask) (hy : y ∈ base) : L.read (liftCode i ^^^ y) = frame L i := by
    rw [L.read_xor (lift_cycle i) (span_cycle (base_data hy).1),
      span_code sf (lift_span i),lift_right,(kernel_unique sf (base_data hy).1).mpr (base_data hy).2]
    simp
  constructor
  · obtain ⟨b,i,y,hy,rfl⟩ := (generated_iff x).mpr hx
    cases b
    · simp [oddPart,eval i y hy]
      intro h
      have hi := frame_injective sf (h.trans (frame_zero L).symm)
      simp only [hi,show liftCode 0 = 0 by decide +kernel]
      simp
      exact List.mem_append_left _ hy
    · simp only [oddPart,ite_true,L.read_xor odd_cycle
        (xor_isCycle (lift_cycle i) (span_cycle (base_data hy).1)),norm,eval i y hy]
      intro h
      have hk := frame_injective sf (BitVec.xor_eq_zero_iff.mp h)
      subst i
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hy,rfl⟩)
  · intro mem
    rcases List.mem_append.mp mem with h|h
    · exact (kernel_unique sf (base_data h).1).mpr (base_data h).2
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [L.read_xor odd_cycle (xor_isCycle (lift_cycle k) (span_cycle (base_data hy).1)),
      norm,eval k y hy,BitVec.xor_self]
    rfl

def extension (k : Color) : Coloring where
  eval x := code x.val ^^^ (if oddBit x.val then k else 0)
  add x y := by
    simp only [cycleSum,code_add,oddBit,parity_xor]
    have e (b c : Bool) : (if b ^^ c then k else 0) =
        (if b then k else 0) ^^^ (if c then k else 0) := by
      cases b <;> cases c <;> simp
    rw [e]; ac_rfl

theorem extension_value (k : Color) {x : Mask} (hx : hog20.IsCycle x) :
    (extension k).read x = code x ^^^ (if oddBit x then k else 0) := by
  simp only [CycleMap.read,dite_eq_left hx,extension]

theorem extension_sum_free (k : Color) : (extension k).SumFreeImage := by
  intro a b c ha hb hc bad
  rw [extension_value k ha.isCycle,extension_value k hb.isCycle,extension_value k hc.isCycle,
    even_factors ha,even_factors hb,even_factors hc] at bad
  simp at bad
  obtain ⟨L,sf⟩ := hog20_rank.2.1
  apply sf a b c ha hb hc
  rw [factor_code sf _ ha,factor_code sf _ hb,factor_code sf _ hc,
    ← frame_add,← frame_add,bad]
  simp
  exact frame_zero L

theorem extension_kernel (k : Color) {x : Mask} (hx : hog20.IsCycle x) :
    (extension k).read x = 0 ↔ x ∈ kernelList k := by
  apply normalized (extension_sum_free k) _ hx
  rw [extension_value k odd_cycle,frame,extension_value k (lift_cycle _),odd_data.1,odd_data.2,
    even_of_span (lift_span _),lift_right]
  simp

theorem kernel_cycle (k : Color) {x : Mask} (h : x ∈ kernelList k) : hog20.IsCycle x := by
  rcases List.mem_append.mp h with h|h
  · exact span_cycle (base_data h).1
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact xor_isCycle odd_cycle (xor_isCycle (lift_cycle k) (span_cycle (base_data hy).1))

theorem kernel_index {L : Coloring} (sf : L.SumFreeImage) :
    ∃ k : Color, ∀ x, hog20.IsCycle x → (L.read x = 0 ↔ x ∈ kernelList k) := by
  obtain ⟨k,hk⟩ := frame_onto sf (L.read oddCycle)
  exact ⟨k,fun x hx => normalized sf hk.symm hx⟩

private theorem detects (k j : Color) :
    oddCycle ^^^ liftCode k ∈ kernelList j ↔ k = j := by
  rw [← extension_kernel j (xor_isCycle odd_cycle (lift_cycle _)),
    CycleMap.read_xor _ odd_cycle (lift_cycle _),extension_value j odd_cycle,
    extension_value j (lift_cycle _),odd_data.1,odd_data.2,even_of_span (lift_span _),lift_right]
  simp
  exact eq_comm

/-- The sixteen kernels are all attained and pairwise distinct. -/
theorem distinct_kernels {i j : Color} (h : ∀ x, x ∈ kernelList i ↔ x ∈ kernelList j) : i = j :=
  (detects i j).mp ((h _).mp ((detects i i).mpr rfl))

theorem kernel_size (k : Color) : (kernelList k).Nodup ∧ (kernelList k).length = 128 := by
  have base_test : base.Nodup ∧ base.length = 64 := by decide +kernel
  constructor
  · let f := fun y => oddCycle ^^^ (liftCode k ^^^ y)
    have nd : (base.map f).Nodup := List.pairwise_map.mpr
      (base_test.1.imp fun ne h => ne ((BitVec.xor_right_inj _).mp
        ((BitVec.xor_right_inj _).mp h)))
    refine List.nodup_append.mpr ⟨base_test.1,nd,?_⟩
    intro x hx z hm eq
    subst x
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    have e := even_of_span (base_data hx).1
    have g := even_of_span (FactorSpan.add (lift_span k) (base_data hy).1)
    have o := odd_data.1
    unfold oddBit at *
    rw [parity_xor,o,g] at e
    contradiction
  · simp [kernelList,base_test.2]

end HomologicalSnark.NamedExamples.HoG
