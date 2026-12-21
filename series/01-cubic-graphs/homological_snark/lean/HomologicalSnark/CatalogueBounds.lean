import HomologicalSnark.CatalogueFrame

/-! The cycle-space decomposition and the support budget for the two
larger catalogue witnesses. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Catalogue
open Presentation NamedExamples BinarySubspaces
variable {m : Nat}

namespace Data

def Generated (d : Data m) (x : BitVec m) :=
  ∃ (b : Bool) (i : Color) (y : BitVec m), y ∈ d.base ∧ x = d.oddPart b ^^^ (d.lift i ^^^ y)

variable {d : Data m} (h : d.Valid)
include h

theorem base_zero {L : d.G.CycleMap 4} (sf : L.SumFreeImage) {x : BitVec m} (hx : x ∈ d.base) :
    d.G.IsCycle x ∧ L.read x = 0 := by
  have good (y) (hy : y ∈ d.freeRows) : d.G.IsCycle y ∧ L.read y = 0 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    have f := (h.exactFactors _).mp (List.contains_iff_mem.mp (List.all_eq_true.mp h.seedFactors _ ha))
    refine ⟨xor_isCycle f.isCycle (lift_cycle h _),?_⟩
    rw [L.read_xor f.isCycle (lift_cycle h _),factor_code h sf _ f,frame,BitVec.xor_self]
    rfl
  unfold base at hx
  generalize d.freeRows = ys at hx good
  induction ys generalizing x with
  | nil =>
    have he : x = 0 := List.mem_singleton.mp hx
    exact he.symm ▸ And.intro d.G.zero_isCycle L.read_zero
  | cons a ys ih =>
    have tail := fun y hy => good y (List.mem_cons_of_mem a (show y ∈ ys from hy))
    rcases List.mem_append.mp hx with hm|hm
    · exact ih hm tail
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    obtain ⟨fy,zy⟩ := ih hy tail
    obtain ⟨fa,za⟩ := good a List.mem_cons_self
    exact ⟨xor_isCycle fa fy,by rw [L.read_xor fa fy,za,zy]; rfl⟩

private theorem generated_zero : d.Generated 0 := by
  exact ⟨false,0,0,zero_sum_mem _,by rw [h.zero]; simp [oddPart]⟩

private theorem generated_add {x y : BitVec m} (hx : d.Generated x) (hy : d.Generated y) :
    d.Generated (x ^^^ y) := by
  obtain ⟨b,i,u,hu,rfl⟩ := hx
  obtain ⟨c,j,v,hv,rfl⟩ := hy
  have e : d.oddPart (b ^^ c) = d.oddPart b ^^^ d.oddPart c := by
    cases b <;> cases c <;> simp [oddPart]
  exact ⟨b ^^ c,i ^^^ j,u ^^^ v,span_closed d.freeRows hu hv,by rw [e,lift_add h]; ac_rfl⟩

omit h in
private theorem inBase_sound {x : BitVec m} (hx : d.inBase x = true) : d.Generated x := by
  refine ⟨parity (List.finRange m) x,d.code x,_,List.contains_iff_mem.mp hx,?_⟩
  rw [BitVec.xor_comm (d.lift _),← BitVec.xor_assoc _ _ (d.lift _)]
  simp only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  rw [BitVec.xor_comm x,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

omit h in
private theorem clear_sound (ss : List (Star m)) (sub : ss ⊆ d.G.stars)
    {a : BitVec m} (test : clear ss a = true) {x : BitVec m} (hx : d.G.IsCycle x)
    (zero : x &&& a = 0) : x = 0 := by
  induction ss generalizing a with
  | nil =>
    have eq : a = BitVec.allOnes m := beq_iff_eq.mp test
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
      (by rw [BitVec.and_or_distrib_left,zero,here]; simp)

omit h in
private theorem mark (x : BitVec m) (e : Fin m) (h : x.getLsbD e.val = false) :
    x &&& Star.bit e = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have be : (Star.bit e).getLsbD i = decide (e.val = i) := bitAt e ⟨i,hi⟩
  rw [BitVec.getLsbD_and,be]
  by_cases eq : e.val = i
  · subst i; rw [h]; simp
  simp [eq]

private theorem triangular_sound (valid : ∀ x, d.Generated x → d.G.IsCycle x) (rs : List (Fin m × BitVec m)) {a : BitVec m}
    (test : d.triangular rs a = true) {x : BitVec m} (hx : d.G.IsCycle x)
    (zero : x &&& a = 0) : d.Generated x := by
  induction rs generalizing x a with
  | nil =>
    have p := h.perm
    rw [clear_sound d.stars p.subset test hx zero]
    exact generated_zero h
  | cons r rs ih =>
    obtain ⟨e,y⟩ := r
    simp only [triangular,Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨⟨mem,bit⟩,van⟩,tail⟩ := test
    cases he : x.getLsbD e.val with
    | false =>
      exact ih tail hx (by rw [BitVec.and_or_distrib_left,zero,mark x e he]; simp)
    | true =>
      have gy := inBase_sound mem
      have z : (x ^^^ y) &&& a = 0 := by
        have eq : (x ^^^ y) &&& a = (x &&& a) ^^^ (y &&& a) := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor]
          cases x.getLsbD i <;> cases y.getLsbD i <;> cases a.getLsbD i <;> rfl
        rw [eq,zero,van]; simp
      have hz : (x ^^^ y).getLsbD e.val = false := by rw [BitVec.getLsbD_xor,he,bit]; rfl
      have comb := ih tail (xor_isCycle hx (valid _ gy))
        (by rw [BitVec.and_or_distrib_left,z,mark _ _ hz]; simp)
      simpa only [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] using generated_add h comb gy

theorem in_kernel {L : d.G.CycleMap 4} (sf : L.SumFreeImage) {k : Color}
    (norm : L.read d.odd = d.frame L k) {x : BitVec m} (hx : d.G.IsCycle x) (null : L.read x = 0) :
    x ∈ d.kernelList k := by
  have valid (a : BitVec m) (ha : d.Generated a) : d.G.IsCycle a := by
    obtain ⟨b,i,u,hu,rfl⟩ := ha
    have odd : d.G.IsCycle (d.oddPart b) := by
      unfold oddPart
      split
      · exact h.oddCycle
      · exact d.G.zero_isCycle
    exact xor_isCycle odd (xor_isCycle (lift_cycle h i) (base_zero h sf hu).1)
  obtain ⟨b,i,y,hy,rfl⟩ := triangular_sound h valid d.pivots h.triangular hx (by simp)
  obtain ⟨cy,zy⟩ := base_zero h sf hy
  have eval : L.read (d.lift i ^^^ y) = d.frame L i := by
    rw [L.read_xor (lift_cycle h i) cy,zy]; simp [frame]
  cases b
  · simp [oddPart,eval] at null
    have hi := frame_injective h sf (null.trans (frame_zero h L).symm)
    rw [hi,h.zero]; simp [oddPart]
    exact List.mem_append_left _ hy
  · simp only [oddPart,ite_true,L.read_xor h.oddCycle
      (xor_isCycle (lift_cycle h i) cy),norm,eval] at null
    have hk := frame_injective h sf (BitVec.xor_eq_zero_iff.mp null)
    subst i
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hy,rfl⟩)

omit h
end Data

def weight (x : BitVec m) := ((List.finRange m).filter (fun e => x.getLsbD e.val)).length

/-- A nonzero word of weight less than ten saves this many positions
relative to a ten-edge support. Heavier words save none. -/
def deficit (x : BitVec m) := if x = 0 then 0 else 10 - weight x

def cost (xs : List (BitVec m)) := (xs.map deficit).sum

private theorem cost_le {xs ys : List (BitVec m)} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    cost xs ≤ cost ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
    have bound : cost xs ≤ cost (ys.erase x) :=
      ih tail (fun z hz => (List.mem_erase_of_ne
        (show z ≠ x from fun e => notin (e ▸ hz))).mpr (sub (List.mem_cons_of_mem _ hz)))
    have eq := ((List.perm_cons_erase (sub List.mem_cons_self)).map deficit).sum_nat
    unfold cost at *
    rw [eq]
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem cost_lower (xs : List (BitVec m)) (nz : ∀ x ∈ xs, x ≠ 0) :
    10 * xs.length ≤ (xs.map weight).sum + cost xs := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih =>
    have h := ih (fun y hy => nz y (List.mem_cons_of_mem x hy))
    have e : deficit x = 10 - weight x := ite_eq_right (nz x List.mem_cons_self)
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons,e] at *
    omega


def Bound (G : Presentation m) (f minimum : Nat) : Prop :=
  ∀ (L : G.CycleMap 4), L.SumFreeImage → ∀ xs : List (BitVec m),
    xs.Nodup → xs.length = f → (∀ x ∈ xs, G.IsCycle x ∧ x ≠ 0 ∧ L.read x = 0) →
    minimum ≤ (xs.map weight).sum

theorem weight_bound {d : Data m} (h : d.Valid) {f minimum : Nat}
    (ok : ((vectors 4).all fun k => decide (cost (d.kernelList k) + minimum ≤ 10*f)) = true) :
    Bound d.G f minimum := by
  intro L sf xs nd len hx
  obtain ⟨k,hk⟩ := Data.frame_onto h sf (L.read d.odd)
  have sub : xs ⊆ d.kernelList k := fun x h' =>
    Data.in_kernel h sf hk.symm (hx x h').1 (hx x h').2.2
  have hi := cost_le nd sub
  have cap := of_decide_eq_true (List.all_eq_true.mp ok k (mem_vectors _))
  have lo := cost_lower xs (fun x h' => (hx x h').2.1)
  omega

end HomologicalSnark.Catalogue
