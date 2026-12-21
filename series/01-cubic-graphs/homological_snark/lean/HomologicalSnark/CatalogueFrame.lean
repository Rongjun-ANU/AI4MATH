import HomologicalSnark.NamedExamples
import HomologicalSnark.BoundarySpan

/-! A uniform certificate for lower bounds on the total support of facial
boundaries in a four-bit kernel. The colour of five factors with sum zero
fixes coordinates for every sum-free map. A list of forbidden differences
then forces the colours of the remaining factors.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.Catalogue
open Presentation NamedExamples BinarySubspaces

abbrev Color := BitVec 4
def palette : List Color := [1,2,4,8,15]

variable {m : Nat}
abbrev Entry (m : Nat) := BitVec m × List (BitVec m × Nat)

structure Data (m : Nat) where
  G : Presentation m
  fs : List (BitVec m)
  code : BitVec m → Color
  lift : Color → BitVec m
  steps : List (Entry m)
  seeds : List (BitVec m)
  odd : BitVec m
  pivots : List (Fin m × BitVec m)
  stars : List (Star m)

namespace Data
variable (d : Data m)

def anchors := palette.map d.lift
def freeRows := d.seeds.map fun x => x ^^^ d.lift (d.code x)
def base := sums d.freeRows
def oddPart (b : Bool) : BitVec m := if b then d.odd else 0
def kernelList (k : Color) := d.base ++ d.base.map (fun y => d.odd ^^^ (d.lift k ^^^ y))

def witness (x y : BitVec m) (w : Nat) :=
  match d.fs[w/64]?, d.fs[w%64]? with
  | some b, some c => d.fs.contains (x ^^^ y ^^^ b ^^^ c)
  | _, _ => false

def check (known : List (BitVec m)) (row : Entry m) :=
  d.fs.contains row.1 && palette.all fun i =>
    i == d.code row.1 || row.2.any fun p =>
      known.contains p.1 && d.code p.1 == i && d.witness row.1 p.1 p.2

def run : List (BitVec m) → List (Entry m) → Bool
  | known, [] => d.fs.all fun f => known.contains f
  | known, row :: rs => d.check known row && run (row.1 :: known) rs

def inBase (x : BitVec m) :=
  d.base.contains (x ^^^ d.oddPart (parity (List.finRange m) x) ^^^ d.lift (d.code x))

def clear : List (Star m) → BitVec m → Bool
  | [], active => active == BitVec.allOnes m
  | s :: ss, active =>
    (s.pairs.all fun y => y &&& active != 0) && clear ss (active ||| s.mask)

def triangular : List (Fin m × BitVec m) → BitVec m → Bool
  | [], active => clear d.stars active
  | (e,x) :: rs, active => d.inBase x && x.getLsbD e.val && (x &&& active == 0) &&
    triangular rs (active ||| Star.bit e)

structure Valid : Prop where
  exactFactors : ∀ x, x ∈ d.fs ↔ d.G.Factor x
  additive : ((vectors 4).all fun i => (vectors 4).all fun j =>
    d.lift (i ^^^ j) == d.lift i ^^^ d.lift j) = true
  zero : d.lift 0 = 0
  cycles : ((vectors 4).all fun j => d.G.stars.all fun s =>
    (0 :: s.pairs).contains (d.lift j &&& s.mask)) = true
  factors : (palette.all fun i => d.fs.contains (d.lift i) && d.code (d.lift i) == i) = true
  forbidden : ((vectors 4).all fun j => j == 0 || d.anchors.any fun x =>
    d.anchors.any fun y => d.anchors.contains (d.lift j ^^^ x ^^^ y)) = true
  propagate : d.run d.anchors d.steps = true
  seedFactors : (d.seeds.all fun x => d.fs.contains x) = true
  oddCycle : d.G.IsCycle d.odd
  perm : d.stars.Perm d.G.stars
  triangular : d.triangular d.pivots 0 = true

def frame (L : d.G.CycleMap 4) (i : Color) : Color := L.read (d.lift i)
def Correct (L : d.G.CycleMap 4) (xs : List (BitVec m)) :=
  ∀ x ∈ xs, d.G.Factor x ∧ L.read x = d.frame L (d.code x)

variable {d : Data m} (h : d.Valid)
include h

theorem lift_add (i j : Color) : d.lift (i ^^^ j) = d.lift i ^^^ d.lift j := by
  have test := h.additive
  simp only [List.all_eq_true,beq_iff_eq] at test
  exact test i (mem_vectors _) j (mem_vectors _)

theorem lift_cycle (i : Color) : d.G.IsCycle (d.lift i) := by
  have test := h.cycles
  simp only [List.all_eq_true,List.contains_iff_mem] at test
  exact test i (mem_vectors _)

private theorem lift_factor {i : Color} (hi : i ∈ palette) : d.G.Factor (d.lift i) := by
  exact (h.exactFactors _).mp (List.contains_iff_mem.mp
    (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h.factors i hi)).1)

private theorem lift_forbidden {i : Color} (hi : i ≠ 0) : d.G.Forbidden (d.lift i) := by
  have test := h.forbidden
  simp only [List.all_eq_true,List.any_eq_true,List.contains_iff_mem,Bool.or_eq_true,
    beq_iff_eq] at test
  apply tripleFrom_forbidden (fs := d.anchors) _ ((test i (mem_vectors _)).resolve_left hi)
  rintro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact lift_factor h hj

theorem frame_add (L : d.G.CycleMap 4) (i j : Color) :
    d.frame L (i ^^^ j) = d.frame L i ^^^ d.frame L j := by
  unfold frame
  rw [lift_add h,L.read_xor (lift_cycle h _) (lift_cycle h _)]

theorem frame_zero (L : d.G.CycleMap 4) : d.frame L 0 = 0 := by
  rw [frame,h.zero,L.read_zero]

theorem frame_injective {L : d.G.CycleMap 4} (sf : L.SumFreeImage) :
    ∀ {i j}, d.frame L i = d.frame L j → i = j := by
  intro i j eq
  apply Classical.byContradiction
  intro ne
  have hn : i ^^^ j ≠ 0 := fun e => ne (BitVec.xor_eq_zero_iff.mp e)
  have q : d.frame L (i ^^^ j) ≠ 0 := (sumFree_iff_kernel_avoids L).mp sf _ (lift_forbidden h hn)
  exact q (by rw [frame_add h,eq,BitVec.xor_self]; rfl)

theorem frame_onto {L : d.G.CycleMap 4} (sf : L.SumFreeImage) (z : Color) :
    ∃ i, d.frame L i = z := by
  have nd : ((vectors 4).map (d.frame L)).Nodup := by
    apply List.pairwise_map.mpr
    exact (show (vectors 4).Nodup by decide +kernel).imp
      (fun ne eq => ne (frame_injective h sf eq))
  by_cases h : z ∈ (vectors 4).map (d.frame L)
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    exact ⟨i,hi⟩
  have impossible := (List.nodup_cons.mpr ⟨h,nd⟩).length_le_of_subset
    (show z :: (vectors 4).map (d.frame L) ⊆ vectors 4 from fun _ _ => mem_vectors _)
  simp only [List.length_cons,List.length_map] at impossible
  omega

/-- Every other color is the sum of two palette elements. -/
private theorem in_palette {L : d.G.CycleMap 4} (sf : L.SumFreeImage)
    (x : BitVec m) (hx : d.G.Factor x) : ∃ i ∈ palette, L.read x = d.frame L i := by
  have test : ((vectors 4).all fun z => palette.contains z ||
      palette.any fun i => palette.any fun j => i ^^^ j == z) = true := by decide +kernel
  simp only [List.all_eq_true,List.any_eq_true,List.contains_iff_mem,Bool.or_eq_true,
    beq_iff_eq] at test
  obtain ⟨i,hi⟩ := frame_onto h sf (L.read x)
  rcases test i (mem_vectors _) with h | ⟨b,hb,c,hc,rfl⟩
  · exact ⟨i,h,hi.symm⟩
  exact (sf _ _ _ (lift_factor h hb) (lift_factor h hc) hx
    (BitVec.xor_eq_zero_iff.mpr ((frame_add h L b c).symm.trans hi))).elim

private theorem witness_sound {x y : BitVec m} {w : Nat} (hw : d.witness x y w = true) :
    d.G.Forbidden (x ^^^ y) := by
  apply tripleFrom_forbidden (fun z hz => (h.exactFactors z).mp hz)
  unfold witness at hw
  split at hw
  · rename_i b c hb hc
    exact ⟨b,List.mem_of_getElem? hb,c,List.mem_of_getElem? hc,List.contains_iff_mem.mp hw⟩
  · contradiction

private theorem propagate {L : d.G.CycleMap 4} (sf : L.SumFreeImage) {xs : List (BitVec m)}
    (known : d.Correct L xs) (rs : List (Entry m)) (test : d.run xs rs = true) :
    d.Correct L d.fs := by
  induction rs generalizing xs with
  | nil => exact fun _ hx => known _ (List.contains_iff_mem.mp (List.all_eq_true.mp test _ hx))
  | cons row rs ih =>
    obtain ⟨x,ws⟩ := row
    simp only [run,check,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
      List.contains_iff_mem,beq_iff_eq] at test
    refine ih ?_ test.2
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · have factor := (h.exactFactors _).mp test.1.1
      refine ⟨factor,?_⟩
      obtain ⟨i,hi,hy⟩ := in_palette h sf _ factor
      rcases test.1.2 i hi with he | ⟨⟨y,w⟩,_,⟨hy',hc⟩,hw⟩
      · exact hy.trans (congrArg (d.frame L) he)
      obtain ⟨fy,ey⟩ := known y hy'
      have eq : L.read _ = L.read y := hy.trans ((congrArg (d.frame L) hc.symm).trans ey.symm)
      have bad := (sumFree_iff_kernel_avoids L).mp sf _ (witness_sound h hw)
      exact (bad ((L.read_xor factor.isCycle fy.isCycle).trans (BitVec.xor_eq_zero_iff.mpr eq))).elim
    · exact known _ hz

theorem factor_code {L : d.G.CycleMap 4} (sf : L.SumFreeImage) (x : BitVec m)
    (hx : d.G.Factor x) : L.read x = d.frame L (d.code x) := by
  have initial : d.Correct L d.anchors := by
    have test := h.factors
    simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at test
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact ⟨lift_factor h hi,by rw [(test _ hi).2]; rfl⟩
  exact (propagate h sf initial d.steps h.propagate x ((h.exactFactors _).mpr hx)).2

omit h
end Data
end HomologicalSnark.Catalogue
