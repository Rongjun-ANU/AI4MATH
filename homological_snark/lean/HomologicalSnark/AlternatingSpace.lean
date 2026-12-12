import HomologicalSnark.ConnectedLeaves
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The binary alternating space and the odd matching cover on a cubic graph.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition
open Presentation BridgelessMatching

/-- Sums of pairs of perfect matchings, equivalently their symmetric differences. -/
def InAlternatingSpace (G : Presentation m) (z : BitVec m) : Prop :=
  ∃ ms : List (BitVec m), (∀ x ∈ ms, G.PerfectMatching x) ∧
    ms.length % 2 = 0 ∧ cycleListSum ms = z

private theorem even_sum_complements {G : Presentation m} {z : BitVec m} :
    InAlternatingSpace G z ↔ ∃ fs : List (BitVec m), (∀ x ∈ fs, G.Factor x) ∧
      fs.length % 2 = 0 ∧ cycleListSum fs = z := by
  constructor <;> rintro ⟨xs,valid,even,sum⟩
  all_goals refine ⟨xs.map (fun x => ~~~x),?_,by simpa using even,?_⟩
  · rintro _ hx
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hx
    exact valid x h
  · simpa only [cycleListSum_complements,even,ite_true] using sum
  · rintro _ hx
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hx
    simpa only [PerfectMatching,BitVec.not_not] using valid x h
  · simpa only [cycleListSum_complements,even,ite_true] using sum

/-- Testing any single two-factor for membership in the alternating space
decides whether an odd matching cover exists. -/
theorem factor_mem_alternating_iff {G : Presentation m} {z : BitVec m} (hz : G.Factor z) :
    InAlternatingSpace G z ↔ OddMatchingCover G := by
  rw [even_sum_complements,← odd_sum_iff_odd_matching_cover]
  constructor <;> rintro ⟨xs,valid,par,sum⟩ <;>
    refine ⟨z :: xs,List.forall_mem_cons.mpr ⟨hz,valid⟩,by simp only [List.length_cons]; omega,?_⟩ <;>
    simp [cycleListSum,sum]

/-- Number of selected edges retained by the presentation. A contracted-away
label has no incidences and contributes zero. -/
def activeSize (G : Presentation m) (z : BitVec m) : Nat :=
  ∑ e : Fin m, if e ∈ G.stars.flatMap starList then (z.getLsbD e.val).toNat else 0

private theorem incidence_sum (es : List (Fin m)) (z : BitVec m) :
    ∑ e : Fin m, es.count e * (z.getLsbD e.val).toNat = hits es z := by
  induction es with
  | nil => simp [hits]
  | cons a es ih =>
    simp only [List.count_cons,Nat.add_mul,Finset.sum_add_distrib,ih]
    simp [hits,beq_iff_eq,ite_mul,Nat.add_comm]

private theorem degree_sum (ss : List (Star m)) (z : BitVec m) :
    hits (ss.flatMap starList) z = (ss.map fun s => degreeAt s z).sum := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons,hits,List.map_append,List.sum_append] at ih ⊢
    rw [ih]
    simp [degreeAt,starList,Nat.add_assoc]

theorem twice_activeSize {G : Presentation m} (ends : TwoEnds G) (z : BitVec m) :
    2 * activeSize G z = (G.stars.map fun s => degreeAt s z).sum := by
  rw [← degree_sum,← incidence_sum,activeSize,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split
  · rename_i he
    have h := List.count_pos_iff.mpr he
    rcases ends e with zero|two
    · omega
    · rw [two]
  · rename_i he
    simp [List.count_eq_zero_of_not_mem he]

/-- A two-factor has one active edge per vertex, also after tight-cut contraction. -/
theorem factor_activeSize {G : Presentation m} (dist : DistinctStars G) (ends : TwoEnds G)
    {z : BitVec m} (hz : G.Factor z) : activeSize G z = G.stars.length := by
  have degree (s : Star m) (hs : s ∈ G.stars) : degreeAt s z = 2 := by
    have h := (matching_at_star_iff (x := ~~~z) (dist s hs)).mp (by simpa using hz s hs)
    simp only [degreeAt,BitVec.getLsbD_not,Fin.isLt,decide_true,Bool.true_and] at h ⊢
    exact (show ∀ a b c : Bool, (!a).toNat + (!b).toNat + (!c).toNat = 1 →
      a.toNat + b.toNat + c.toNat = 2 by decide) _ _ _ h
  have h := twice_activeSize ends z
  rw [List.map_congr_left degree] at h
  simp at h
  omega

def EvenCycle (G : Presentation m) (z : BitVec m) : Prop :=
  G.IsCycle z ∧ Even (activeSize G z)

theorem factor_evenCycle {G : Presentation m} (dist : DistinctStars G) (ends : TwoEnds G)
    {z : BitVec m} (hz : G.Factor z) : EvenCycle G z :=
  ⟨hz.isCycle,factor_activeSize dist ends hz ▸ even_vertices ends⟩

private theorem activeSize_xor (G : Presentation m) (a b : BitVec m) :
    activeSize G a + activeSize G b =
      activeSize G (a ^^^ b) + 2 * activeSize G (a &&& b) := by
  simp only [activeSize,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases active : e ∈ G.stars.flatMap starList
  · simp only [active,ite_true,BitVec.getLsbD_xor,BitVec.getLsbD_and]
    cases a.getLsbD e.val <;> cases b.getLsbD e.val <;> rfl
  · simp [active]

theorem alternating_evenCycle {G : Presentation m} (dist : DistinctStars G) (ends : TwoEnds G)
    {z : BitVec m} (hz : InAlternatingSpace G z) : EvenCycle G z := by
  obtain ⟨xs,valid,par,rfl⟩ := even_sum_complements.mp hz
  clear hz par
  induction xs with
  | nil => exact ⟨G.zero_isCycle,by simp [cycleListSum,activeSize]⟩
  | cons x xs ih =>
    obtain ⟨now,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨cycle,even⟩ := ih rest
    have a := Nat.even_iff.mp (factor_evenCycle dist ends now).2
    have b := Nat.even_iff.mp even
    have add := activeSize_xor G x (cycleListSum xs)
    exact ⟨xor_isCycle now.isCycle cycle,Nat.even_iff.mpr (by change activeSize G (x ^^^ _) % 2 = 0; omega)⟩

private theorem terminal_factor {G : Presentation m} (h : TerminalComponent G) : ∃ z, G.Factor z := by
  cases hs : G.stars with
  | nil => exact ⟨0,by simp [Factor,hs]⟩
  | cons s ss =>
    have mem : s ∈ G.stars := by simp [hs]
    obtain ⟨x,hx,_⟩ := h.matchingCovered s.1 ⟨s,mem,.inl rfl⟩
    exact ⟨~~~x,hx⟩

/-- A failed terminal component has an even cycle outside the alternating
space. In fact every two-factor witnesses that failure. -/
theorem terminal_even_cycle_outside {G : Presentation m} (h : TerminalComponent G)
    (no : ¬ OddMatchingCover G) : ∃ z, G.Factor z ∧ EvenCycle G z ∧ ¬ InAlternatingSpace G z := by
  obtain ⟨z,hz⟩ := terminal_factor h
  exact ⟨z,hz,factor_evenCycle h.distinct h.ends hz,fun a => no ((factor_mem_alternating_iff hz).mp a)⟩

/-- A terminal obstruction forces a strict cardinal deficit in the binary
alternating space. Inactive ambient coordinates are counted on both sides. -/
theorem terminal_alternating_card_lt {G : Presentation m} (h : TerminalComponent G)
    (no : ¬ OddMatchingCover G) :
    Nat.card {z // InAlternatingSpace G z} < Nat.card {z // EvenCycle G z} := by
  classical
  let _ : Fintype (BitVec m) := Fintype.ofList (vectors m) mem_vectors
  let inc (z : {z // InAlternatingSpace G z}) : {z // EvenCycle G z} :=
    ⟨z.val,alternating_evenCycle h.distinct h.ends z.property⟩
  obtain ⟨f,_,even,outside⟩ := terminal_even_cycle_outside h no
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective inc
    (fun _ _ eq => Subtype.ext (congrArg (fun y : {z // EvenCycle G z} => y.val) eq))
  intro surj
  obtain ⟨x,hx⟩ := surj ⟨f,even⟩
  have eq : x.val = f := congrArg (fun y : {z // EvenCycle G z} => y.val) hx
  exact outside (eq ▸ x.property)

/-- The cardinal consequence of the binary matching-space dimension theorem
suffices on each non-Petersen leaf of an arbitrary tight-cut tree. -/
theorem hyperplane_iff_petersen_of_binary_card {G : Presentation m} (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected) (t : Tree G)
    (size : ∀ H : Presentation m, TerminalComponent H → ¬ IsPetersen H →
      Nat.card {z // EvenCycle H z} ≤ Nat.card {z // InAlternatingSpace H z}) :
    HasFactorHyperplane G ↔ SomeLeaf IsPetersen t := by
  apply hyperplane_iff_petersen_of_terminal_classification I hb conn t
  intro H terminal no
  by_contra nonPet
  exact (Nat.not_lt_of_ge (size H terminal nonPet)) (terminal_alternating_card_lt terminal no)

/-- Each coordinate is an edge of the contracted graph. -/
abbrev ActiveEdge (G : Presentation m) := {e : Fin m // incident G.stars e}

def activeVector (G : Presentation m) (x : BitVec m) : ActiveEdge G → ZMod 2 :=
  fun e => if x.getLsbD e.val.val then 1 else 0

private theorem activeVector_add (G : Presentation m) (x y : BitVec m) :
    activeVector G (x ^^^ y) = activeVector G x + activeVector G y := by
  funext e
  simp only [activeVector,BitVec.getLsbD_xor,Pi.add_apply]
  cases x.getLsbD e.val.val <;> cases y.getLsbD e.val.val <;> decide

private def restrictedSpace (G : Presentation m) (P : BitVec m → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x ^^^ y)) : Submodule (ZMod 2) (ActiveEdge G → ZMod 2) where
  carrier := {v | ∃ x, P x ∧ activeVector G x = v}
  zero_mem' := ⟨0,zero,by funext e; simp [activeVector]⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x ^^^ y,add x y hx hy,activeVector_add G x y⟩
  smul_mem' := by
    intro a v hv
    have bit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases bit a with rfl | rfl
    · rw [zero_smul]
      exact ⟨0,zero,by funext e; simp [activeVector]⟩
    · simpa using hv

/-- The binary alternating space on the actual edge set of the leaf. -/
def binaryAlternating (G : Presentation m) : Submodule (ZMod 2) (ActiveEdge G → ZMod 2) :=
  restrictedSpace G (InAlternatingSpace G)
  ⟨[],by simp,rfl,rfl⟩ (by
    rintro _ _ ⟨xs,hx,px,rfl⟩ ⟨ys,hy,py,rfl⟩
    refine ⟨xs ++ ys,List.forall_mem_append.mpr ⟨hx,hy⟩,by rw [List.length_append]; omega,?_⟩
    clear hx px
    induction xs with
    | nil => simp [cycleListSum]
    | cons x xs ih => simp [cycleListSum,ih,BitVec.xor_assoc])

/-- Vertex-even cycles of even edge cardinality in the same coordinates. -/
def binaryEvenCycles (G : Presentation m) : Submodule (ZMod 2) (ActiveEdge G → ZMod 2) :=
  restrictedSpace G (EvenCycle G)
  ⟨G.zero_isCycle,by simp [activeSize]⟩ (by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    have h := activeSize_xor G x y
    obtain ⟨a,ha⟩ := px
    obtain ⟨b,hb⟩ := py
    exact ⟨xor_isCycle hx hy,Nat.even_iff.mpr (by omega)⟩)

private theorem mask_of_same_active {G : Presentation m} {x f : BitVec m}
    (same : activeVector G x = activeVector G f) (s : Star m) (hs : s ∈ G.stars) :
    x &&& s.mask = f &&& s.mask := by
  have bits (e : Fin m) (he : touches s e) : x.getLsbD e.val = f.getLsbD e.val := by
    have eq := congrFun same ⟨e,⟨s,hs,he⟩⟩
    change (if x.getLsbD e.val then (1 : ZMod 2) else 0) = (if f.getLsbD e.val then 1 else 0) at eq
    cases hx : x.getLsbD e.val <;> cases hy : f.getLsbD e.val <;> simp_all
  have mask := Split.same_at_star s (~~~x) (~~~f) (fun e he => by simp only [BitVec.getLsbD_not,bits e he])
  simpa only [BitVec.not_not] using mask

private theorem terminal_active_lt {G : Presentation m} (h : TerminalComponent G)
    (no : ¬ OddMatchingCover G) : binaryAlternating G < binaryEvenCycles G := by
  refine lt_of_le_of_ne ?_ (fun eq => ?_)
  · rintro v ⟨x,hx,rfl⟩
    exact ⟨x,alternating_evenCycle h.distinct h.ends hx,rfl⟩
  obtain ⟨f,hf,even,_⟩ := terminal_even_cycle_outside h no
  have inside : activeVector G f ∈ binaryAlternating G := eq ▸
    (show activeVector G f ∈ binaryEvenCycles G from ⟨f,even,rfl⟩)
  obtain ⟨x,hx,same⟩ := inside
  have factor : G.Factor x := fun s hs => (mask_of_same_active same s hs) ▸ hf s hs
  exact no ((factor_mem_alternating_iff factor).mp hx)

/-- Failure of an odd cover costs at least one binary dimension after every
contracted-away coordinate has been removed. -/
theorem terminal_active_finrank_lt {G : Presentation m} (h : TerminalComponent G)
    (no : ¬ OddMatchingCover G) :
    Module.finrank (ZMod 2) (binaryAlternating G) < Module.finrank (ZMod 2) (binaryEvenCycles G) := by
  let _ : FiniteDimensional (ZMod 2) (ActiveEdge G → ZMod 2) :=
    FiniteDimensional.finiteDimensional_pi (ZMod 2)
  let _ : FiniteDimensional (ZMod 2) (binaryEvenCycles G) :=
    FiniteDimensional.finiteDimensional_submodule (binaryEvenCycles G)
  exact Submodule.finrank_lt_finrank_of_lt (terminal_active_lt h no)

/-- The matching-space dimension implication needed for Theorem 3.1 now uses
only the retained edge coordinates of a non-Petersen terminal component. -/
theorem hyperplane_iff_petersen_of_active_finrank {G : Presentation m} (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected) (t : Tree G)
    (dim : ∀ H : Presentation m, TerminalComponent H → ¬ IsPetersen H →
      Module.finrank (ZMod 2) (binaryEvenCycles H) ≤ Module.finrank (ZMod 2) (binaryAlternating H)) :
    HasFactorHyperplane G ↔ SomeLeaf IsPetersen t := by
  apply hyperplane_iff_petersen_of_terminal_classification I hb conn t
  intro H h no
  by_contra nonPet
  exact (Nat.not_lt_of_ge (dim H h nonPet)) (terminal_active_finrank_lt h no)

/-- The ordinary binary linear span of the perfect matchings of the leaf. -/
def binaryMatching (G : Presentation m) : Submodule (ZMod 2) (ActiveEdge G → ZMod 2) :=
  Submodule.span (ZMod 2) {v | ∃ x, G.PerfectMatching x ∧ activeVector G x = v}

/-- The unrestricted matching space has one more dimension than the alternating
space: a fixed perfect matching represents its nontrivial coset. -/
theorem matching_finrank_eq_alternating_succ {G : Presentation m} (h : TerminalComponent G)
    (vertex : G.HasCubicVertex) :
    Module.finrank (ZMod 2) (binaryMatching G) = Module.finrank (ZMod 2) (binaryAlternating G) + 1 := by
  classical
  let _ : FiniteDimensional (ZMod 2) (ActiveEdge G → ZMod 2) := FiniteDimensional.finiteDimensional_pi _
  obtain ⟨f,hf⟩ := terminal_factor h
  let p := ~~~f
  have hp : G.PerfectMatching p := by simpa [p,PerfectMatching] using hf
  let v := activeVector G p
  let A := binaryAlternating G
  let L := binaryMatching G
  let line := Submodule.span (ZMod 2) {v}
  have pm {x} (hx : G.PerfectMatching x) : activeVector G x ∈ L :=
    Submodule.subset_span ⟨x,hx,rfl⟩
  have out : v ∉ A := by
    rintro ⟨x,hx,same⟩
    have cycle := (alternating_evenCycle h.distinct h.ends hx).1
    have pc : G.IsCycle p := fun s hs => (mask_of_same_active same s hs) ▸ cycle s hs
    apply all_edges_not_cycle vertex
    have all := xor_isCycle pc hf.isCycle
    have ones : p ^^^ f = BitVec.allOnes m := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [p,hi]
    exact ones ▸ all
  have alt_le : A ≤ L := by
    rintro _ ⟨_,⟨ms,valid,par,rfl⟩,rfl⟩
    clear par
    induction ms with
    | nil =>
      have zero : activeVector G 0 = 0 := by funext e; simp [activeVector]
      exact zero ▸ L.zero_mem
    | cons x xs ih =>
      rw [cycleListSum,activeVector_add]
      obtain ⟨now,rest⟩ := List.forall_mem_cons.mp valid
      exact L.add_mem (pm now) (ih rest)
  have vl : v ∈ line := Submodule.subset_span (Set.mem_singleton _)
  have line_le : line ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (pm hp))
  have split : L = A ⊔ line := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le alt_le line_le)
    rintro _ ⟨x,hx,rfl⟩
    have pair : activeVector G (x ^^^ p) ∈ A :=
      ⟨_,⟨[x,p],by simp [hx,hp],by simp,by simp [cycleListSum]⟩,rfl⟩
    have eq : activeVector G (x ^^^ p) + v = activeVector G x := by
      change activeVector G (x ^^^ p) + activeVector G p = _
      rw [← activeVector_add,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
    exact Submodule.mem_sup.mpr ⟨_,pair,_,vl,eq⟩
  have disjointLine : A ⊓ line = ⊥ := by
    apply le_antisymm _ bot_le
    rintro z ⟨hz,hl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hl
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) a with rfl | rfl
    · simp
    · exact (out (by simpa using hz)).elim
  have nonzero : v ≠ 0 := fun hz => out (hz ▸ A.zero_mem)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq A line
  rw [disjointLine,finrank_bot,Nat.add_zero] at dim
  change Module.finrank (ZMod 2) L = Module.finrank (ZMod 2) A + 1
  rw [split,dim]
  exact congrArg (Module.finrank (ZMod 2) A + ·) (finrank_span_singleton nonzero)

/-- A lower bound for the ordinary binary span of perfect matchings on each
non-Petersen terminal graph suffices for the hyperplane characterization. -/
theorem hyperplane_iff_petersen_of_matching_finrank {G : Presentation m} (I : EdgeIncidence G)
    (hb : CubicCuts.Bridgeless (edgeList I)) (conn : (supportGraph (edgeList I)).Connected) (t : Tree G)
    (dim : ∀ H : Presentation m, TerminalComponent H → ¬ IsPetersen H → H.HasCubicVertex →
      Module.finrank (ZMod 2) (binaryEvenCycles H) < Module.finrank (ZMod 2) (binaryMatching H)) :
    HasFactorHyperplane G ↔ SomeLeaf IsPetersen t := by
  apply hyperplane_iff_petersen_of_terminal_classification I hb conn t
  intro H terminal no
  by_contra nonPet
  have vertex : H.HasCubicVertex := by
    cases stars : H.stars with
    | nil =>
      exact (no ((odd_sum_iff_odd_matching_cover H).mp ⟨[0],by simp [Factor,stars],
        by simp,by simp [cycleListSum]⟩)).elim
    | cons s ss =>
      have hs : s ∈ H.stars := by simp [stars]
      obtain ⟨ab,ac,bc⟩ := terminal.distinct s hs
      exact ⟨s.1,s.2.1,s.2.2,hs,fun e => ab (Fin.ext e),fun e => ac (Fin.ext e),fun e => bc (Fin.ext e)⟩
  have deficit := terminal_active_finrank_lt terminal no
  have extra := matching_finrank_eq_alternating_succ terminal vertex
  have lower := dim H terminal nonPet vertex
  omega

end HomologicalSnark.CutDecomposition
