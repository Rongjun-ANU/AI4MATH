import ParityTunneling.OddSectorCut
import ParityTunneling.Belts

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
The monochromatic sector and the bicolored components which preserve it. -/
namespace ParityTunneling.MonoRings
open Tait.Nanotube Tait.Nanotube.Connectivity Tait.Nanotube.GraphRows
open SixOrbits PhysicalMoves RowColorings WidthMoves SwitchConstruction
abbrev State (L : Nat) := Labeled L .all
def Uniform {L} (x : State L) (c : Color) :=
  ∀ r, r≤L → ∀ j, j<6 → read x.val (.cut r j)=some c

private theorem wordFacts {u : Word} (h : u.length=6) (c : Color) :
    (u.count c=6 ↔ u=List.replicate 6 c) ∧
    (Belts.multiplicity c u=6 ↔ u=List.replicate 6 c) := by
  have cert : (words 6).all (fun v => colors.all (fun d => decide
      ((v.count d=6 ↔ v=List.replicate 6 d) ∧ (Belts.multiplicity d v=6 ↔ v=List.replicate 6 d))))=true := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert u ((mem_words ..).mpr h)) c (mem_colors c))
private theorem rows_cuts (g : CapEdges) : (rows g).map Prod.fst=Belts.cuts g := by
  induction g <;> simp_all [rows,Belts.cuts]
private theorem cut_width {L g} (h : ProperCap 6 L g) : ∀ u∈Belts.cuts g, u.length=6 := by
  induction h with
  | pole width _ => simpa [Belts.cuts] using width
  | belt _ width _ ih => simpa [Belts.cuts] using And.intro width ih
private theorem boundary_mem (g : CapEdges) : g.boundary∈Belts.cuts g := by cases g <;> simp [Belts.cuts,CapEdges.boundary]
private theorem mem_cut {x : EdgeColoring} (u : Word) : u∈cuts x ↔ u∈Belts.cuts x.cap := by
  simp only [cuts,List.map_reverse,rows_cuts,List.mem_reverse]
private theorem available {L} (x : State L) : (cuts x.val).length=L+1 := by
  simpa [cuts] using rows_length x.property.1
private theorem uniform_iff {L} (x : State L) (c : Color) : Uniform x c ↔
    ∀ u∈Belts.cuts x.val.cap, u=List.replicate 6 c := by
  constructor
  · intro all u hu
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem ((mem_cut u).mpr hu)
    have index : (cuts x.val)[i]?=some u := (List.getElem?_eq_getElem hi).trans (congrArg some eq)
    have size := cut_width x.property.1 u hu
    apply List.ext_getElem (by simp [size])
    intro j hj _
    have entry := all i (by have := available x; omega) j (by omega)
    rw [List.getElem_replicate]
    simpa only [PhysicalMoves.read,PhysicalMoves.entry,index,Option.bind_some,List.getElem?_eq_getElem hj,Option.some.injEq] using entry
  · intro all r hr j hj
    have inside : r<(cuts x.val).length := by rw [available]; omega
    have eq := all _ ((mem_cut _).mp (List.getElem_mem inside))
    simp only [PhysicalMoves.read,PhysicalMoves.entry,List.getElem?_eq_getElem inside,Option.bind_some,eq,List.getElem?_replicate,if_pos hj]

theorem mono_iff {L} (x : State L) : OddSectorCut.kind (Quotient.mk _ x)=.mono ↔ ∃ c, Uniform x c := by
  rw [OddSectorCut.raw_kind]
  change (colors.any fun c => x.val.cap.boundary.count c == 6)=true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c,_,hc⟩
    have atEnd := (wordFacts x.property.1.width c).1.mp (eq_of_beq hc)
    refine ⟨c,(uniform_iff x c).mpr (fun u hu => ?_)⟩
    have counts := (Belts.exact_belt_multiplicity x.property c hu (boundary_mem _)).1
    exact (wordFacts (cut_width x.property.1 u hu) c).2.mp
      (counts.trans ((wordFacts x.property.1.width c).2.mpr atEnd))
  · rintro ⟨c,hc⟩
    exact ⟨c,mem_colors c,beq_iff_eq.mpr ((wordFacts x.property.1.width c).1.mpr
      ((uniform_iff x c).mp hc _ (boundary_mem _)))⟩

private theorem spoke_key (L r i : Nat) : ∃ t j, spoke 6 L r i=.cut t j := by
  unfold spoke
  split <;> first | exact ⟨_,_,rfl⟩ | split <;> exact ⟨_,_,rfl⟩
theorem size_pos (L r : Nat) : 0<rowSize 6 L r := by unfold rowSize; split <;> decide
theorem ring_read {L} {x : State L} {c} (u : Uniform x c) {r i} (hr : r≤L+1)
    (hi : i<rowSize 6 L r) : ∃ d, read x.val (.ring r i)=some d ∧ d≠c := by
  obtain ⟨f,hf⟩ := exists_build x.val x.property
  have ok := (build_iff (Or.inr rfl) L f).mp (hf ▸ x.property)
  obtain ⟨t,j,eq⟩ := spoke_key L r i
  have sp := live_at (Or.inr rfl) hr hi (spoke 6 L r i) (by rw [incidence_eq hr hi]; simp)
  rw [eq] at sp
  have cut := u t sp.1 j sp.2
  rw [← hf,read_build,if_pos sp] at cut
  have p := ok r hr i hi
  unfold vOK at p
  rw [eq,Option.some.inj cut] at p
  simp only [vertexProper,Option.some.injEq] at p
  obtain ⟨_,_,_,rfl,rfl,rfl,_,_,ne⟩ := p
  exact ⟨_,by rw [← hf,read_build,if_pos (show Live 6 L (.ring r i) from ⟨hr,hi⟩)],ne⟩

theorem present {L} (x : State L) (k : Key) : (read x.val k).isSome=true ↔ Live 6 L k := by
  obtain ⟨f,eq⟩ := exists_build x.val x.property
  rw [← eq,read_build]
  by_cases h : Live 6 L k <;> simp [h]
theorem absent {L} (x : State L) {k} (h : ¬Live 6 L k) : read x.val k=none := by
  cases e : read x.val k with
  | none => rfl
  | some a => exact False.elim (h ((present x k).mp (by simp [e])))
theorem active_iff {L} {x : State L} {c} (u : Uniform x c) (k : Key) :
    active c (read x.val k)=true ↔ ∃ r i, k=.ring r i ∧ Live 6 L k := by
  cases k with
  | cut r j =>
    by_cases h : Live 6 L (.cut r j)
    · simp [active,u r h.1 j h.2]
    · simp [active,absent x h]
  | ring r i =>
    by_cases h : Live 6 L (.ring r i)
    · obtain ⟨d,hd,ne⟩ := ring_read u h.1 h.2
      simp [active,hd,ne,h]
    · simp [active,absent x h,h]

private def ringRow : Key → Option Nat
  | .cut _ _ => none
  | .ring r _ => some r
private theorem row_at {L r j i s} (h : Key.ring s j∈incidence 6 L r i) : s=r := by
  change Key.ring s j ∈ (if r>L+1 ∨ i≥rowSize 6 L r then []
    else [spoke 6 L r i,.ring r ((i+rowSize 6 L r-1)%rowSize 6 L r),.ring r i]) at h
  split at h
  · contradiction
  · obtain ⟨t,k,e⟩ := spoke_key L r i
    simp only [e,List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,false_or,Key.ring.injEq] at h
    exact h.elim And.left And.left
private theorem path_row {L} {x : State L} {c} (u : Uniform x c) {a b}
    (p : Path (Related 6 L x.val c) a b) : ringRow a=ringRow b ∧
      (active c (read x.val a)=true ↔ active c (read x.val b)=true) := by
  induction p with
  | refl => exact ⟨rfl,Iff.rfl⟩
  | edge e =>
    obtain ⟨⟨r,i,ha,hb⟩,ca,cb⟩ := e
    obtain ⟨s,j,rfl,_⟩ := (active_iff u _).mp ca
    obtain ⟨t,k,rfl,_⟩ := (active_iff u _).mp cb
    exact ⟨congrArg some ((row_at ha).trans (row_at hb).symm),iff_of_true ca cb⟩
  | symm _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.trans jh.2⟩

/-- The complementary factor at a monochromatic coloring has one whole
component per horizontal ring, including the two cap rings. -/
theorem ring_component {L} {x : State L} {c} (u : Uniform x c) {r} (hr : r≤L+1) (k : Key) :
    Path (Related 6 L x.val c) (.ring r 0) k ↔ ∃ j, k=.ring r j ∧ j<rowSize 6 L r := by
  let n := rowSize 6 L r
  have act (j) (hj : j<n) := (active_iff u (.ring r j)).mpr ⟨r,j,rfl,hr,hj⟩
  constructor
  · intro p
    obtain ⟨row,activeEnd⟩ := path_row u p
    obtain ⟨s,i,rfl,h⟩ := (active_iff u _).mp (activeEnd.mp (act 0 (size_pos L r)))
    obtain rfl : r=s := Option.some.inj row
    exact ⟨i,rfl,h.2⟩
  · rintro ⟨j,rfl,hj⟩
    induction j with
    | zero => exact .refl _
    | succ j ih =>
      have h : j<n := by omega
      have prev : (j+1+n-1)%n=j := by rw [show j+1+n-1=n+j by omega,Nat.add_mod_left,Nat.mod_eq_of_lt h]
      have eq := incidence_eq (w:=6) hr hj
      change incidence 6 L r (j+1)=[_,.ring r ((j+1+n-1)%n),.ring r (j+1)] at eq
      rw [prev] at eq
      exact .trans (ih h) (.edge ⟨⟨r,j+1,by rw [eq]; simp,by rw [eq]; simp⟩,act j h,act (j+1) hj⟩)
end ParityTunneling.MonoRings
