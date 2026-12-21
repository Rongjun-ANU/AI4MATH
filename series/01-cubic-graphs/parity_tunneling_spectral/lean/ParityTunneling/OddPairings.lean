import Tait.NanotubeRotationGeometry
import Tait.NanotubeNormalize
import Tait.NanotubeSouth
import ParityTunneling.ComponentCertificates

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Propagate all three bicolored boundary pairings across the actual belt
fillings of an odd six-fold tube. Color names are fixed at the first pole. -/
namespace ParityTunneling.OddPairings
open Tait.Nanotube Tait.Nanotube.Connectivity
private instance : Inhabited Color := ⟨.red⟩
abbrev Partition := List (List Nat)
abbrev Links := List (Nat × Nat)

def components (n : Nat) (edges : Links) :=
  Tait.Finite.components (List.range n) (fun v => edges.flatMap fun (a,b) =>
    if v=a then [b] else if v=b then [a] else [])

def cyclic (vs : List Nat) (ring : Word) (excluded : Color) : Links :=
  ((vs.zip (vs.drop 1 ++ vs.take 1)).zip ring).filterMap (fun (e,c) => if c=excluded then none else some e)
def restrictTo (cs : Partition) (cut : Word) (first : Nat) (excluded : Color) : Partition × Nat :=
  let ports := cs.map (fun c => (c.filter (fun v => first≤v && v<first+6 && cut[v-first]! != excluded)).map (·-first))
  ((ports.filter (fun p => !p.isEmpty)).mergeSort (fun a b => a.head?.getD 0 ≤ b.head?.getD 0),
    ports.countP List.isEmpty)
def capLinks (p : Tile) (o : Color) := cyclic (List.range 6) (p.edgeColors.drop 6) o
def capPairs (p : Tile) (o : Color) := (restrictTo (components 6 (capLinks p o)) p.upper 0 o).1
def links (ps : Partition) : Links := ps.filterMap fun p => match p with
  | [a,b] => some (a,b)
  | _ => none
def ringOrder (f : Bool) :=
  (GraphRows.slots 6 f).map (fun slot => if slot.lower then slot.column else 6+slot.column)

structure State where
  cut : Word
  pairings : List Partition
  deriving DecidableEq
def omitted (mono : Bool) : List Color := if mono then [.green,.blue] else colors
def initial (mono : Bool) (p : Tile) : State := ⟨p.upper,(omitted mono).map (capPairs p)⟩
def attachment (f : Bool) (t : Tile) (o : Color) (ps : Partition) :=
  let es := links ps ++ cyclic (ringOrder f) (t.edgeColors.drop 12) o
  restrictTo (components 12 es) t.upper 6 o
def step (mono f : Bool) (s : State) (t : Tile) : State × Nat :=
  let parts := ((omitted mono).zip s.pairings).map fun (o,ps) => attachment f t o ps
  (⟨t.upper,parts.map Prod.fst⟩,(parts.map Prod.snd).sum)
def fixedNames (mono : Bool) (u : Word) := if mono then u.count .red == 6 else u.count .red == 4 && u.count .green == 2
def seeds (mono : Bool) : List State := (ends 6 (fixedNames mono)).map (initial mono)
private def advance (mono f : Bool) (states : List State) :=
  states.flatMap (fun s => (beltTiles f s.cut).map (fun t => (step mono f s t).1))
def domain (mono : Bool) := if mono then advance true true (advance true false (seeds true)) else seeds false

private def sectorNumber (u : Word) := if colors.any (fun c => u.count c==6) then 0
  else if colors.all (fun c => u.count c==2) then 2 else 1

/-- Closing pairs are combined with the actual six north ring edges.
When a color pair has exactly two cycles the complementary switches
give one global-color orbit. -/
private def targets (u : Word) (p : Tile) (o : Color) (ps : Partition) : List Nat :=
  let es := links ps ++ capLinks p o
  let blocks := (restrictTo (components 6 es) u 0 o).1
  let cycles := if blocks.length≤1 then [] else if blocks.length=2 then blocks.take 1 else blocks
  cycles.map (fun cyc => sectorNumber (u.zipIdx.map fun (c,i) => if i∈cyc then flip o c else c))
private def profile (mono : Bool) (s : State) (p : Tile) : List Nat :=
  let all := ((omitted mono).zip s.pairings).flatMap (fun (o,ps) => targets s.cut p o ps)
  [all.count 0,all.count 1,all.count 2]
def closingProfiles (mono : Bool) (s : State) : List (List Nat) :=
  (poleTiles true s.cut).map (profile mono s)

private def present (xs : List State) (v : State) := xs.any (fun z => decide (z=v))
private theorem present_spec {xs v} : present xs v=true ↔ v∈xs := by
  simp [present]
private def transitionTest (mono : Bool) (xs : List State) := xs.all fun s =>
  let first := beltTiles false s.cut
  first.length==2 && first.all fun lo =>
    let (t,lost) := step mono false s lo
    let second := beltTiles true t.cut
    lost==0 && second.length==2 && second.all fun hi =>
      let (v,lost') := step mono true t hi
      lost'==0 && present (domain mono) v

private theorem finite_tests :
    transitionTest false (seeds false)=true ∧ transitionTest true (seeds true)=true ∧
    transitionTest true (domain true)=true ∧
    (domain false).all (fun s => decide (closingProfiles false s=[[1,2,1]]))=true ∧
    (domain true).all (fun s => decide ((closingProfiles true s).Perm [[0,0,0],[0,6,0]]))=true := by
  native_decide

private theorem certified {mono xs} (test : transitionTest mono xs=true) {s} (hs : s∈xs)
    {lo hi : Tile} (a : lo∈beltTiles false s.cut)
    (b : hi∈beltTiles true (step mono false s lo).1.cut) :
    (beltTiles false s.cut).length=2 ∧ (step mono false s lo).2=0 ∧
    (beltTiles true (step mono false s lo).1.cut).length=2 ∧
    (step mono true (step mono false s lo).1 hi).2=0 ∧
    (step mono true (step mono false s lo).1 hi).1∈domain mono := by
  have h := List.all_eq_true.mp test s hs
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have l := List.all_eq_true.mp h.2 lo a
  simp only [Bool.and_eq_true,beq_iff_eq] at l
  have u := List.all_eq_true.mp l.2 hi b
  simp only [Bool.and_eq_true,beq_iff_eq,present_spec] at u
  exact ⟨h.1,l.1.1,l.1.2,u.1,u.2⟩

/-- A legal capped prefix grown by pairs of alternating belts. The last
index counts all completed bicolored cycles removed from its boundary
description. In the monochromatic case it counts the two vertical pairs. -/
inductive Prefix (mono : Bool) : Nat → State → Nat → Prop
  | pole {s} : s∈seeds mono → Prefix mono 0 s 0
  | belts {n s z lo hi} : Prefix mono n s z → lo∈beltTiles false s.cut →
      hi∈beltTiles true (step mono false s lo).1.cut →
      Prefix mono (n+1) (step mono true (step mono false s lo).1 hi).1
        (z+(step mono false s lo).2+(step mono true (step mono false s lo).1 hi).2)

theorem classified {mono n s z} (p : Prefix mono n s z) :
    z=0 ∧ (if n=0 then s∈seeds mono else s∈domain mono) := by
  induction p with
  | pole base => exact ⟨rfl,by simpa using base⟩
  | @belts n s z lo hi p a b ih =>
    have h : (step mono false s lo).2=0 ∧ (step mono true (step mono false s lo).1 hi).2=0 ∧
        (step mono true (step mono false s lo).1 hi).1∈domain mono := by
      have extract {xs} (ok : transitionTest mono xs=true) (mem : s∈xs) := certified ok mem a b
      cases mono with
      | false =>
        have v : s∈seeds false := by simpa [domain] using ih.2
        have c := extract finite_tests.1 v
        exact ⟨c.2.1,c.2.2.2⟩
      | true =>
        by_cases hn : n=0
        · have c := extract finite_tests.2.1 (by simpa [hn] using ih.2)
          exact ⟨c.2.1,c.2.2.2⟩
        · have c := extract finite_tests.2.2.1 (by simpa [hn] using ih.2)
          exact ⟨c.2.1,c.2.2.2⟩
    exact ⟨by simp [ih.1,h.1,h.2.1],by simpa using h.2.2⟩

/-- For every legally grown (4,2,0) prefix, north closure has the
one/two/one sector profile. -/
theorem two_color_profile {n s z} (p : Prefix false n s z) :
    z=0 ∧ closingProfiles false s=[[1,2,1]] := by
  have c := classified p
  have h : s∈domain false := by simpa [domain] using c.2
  exact ⟨c.1,of_decide_eq_true (List.all_eq_true.mp finite_tests.2.2.2.1 s h)⟩

/-- At odd lengths k=2n+1 with n positive, exactly one of the two
north phases gives six vertical switches to the two-color sector. -/
theorem monochrome_profile {n s z} (p : Prefix true (n+1) s z) :
    z=0 ∧ (closingProfiles true s).Perm [[0,0,0],[0,6,0]] := by
  have c := classified p
  have h : s∈domain true := by simpa using c.2
  exact ⟨c.1,of_decide_eq_true (List.all_eq_true.mp finite_tests.2.2.2.2 s h)⟩

def scan (mono : Bool) : Nat → State → Nat → Code → Option (State × Nat × Tile)
  | 0,s,z,[p] => some (s,z,p)
  | n+1,s,z,lo::hi::xs =>
    let a := step mono false s lo
    let b := step mono true a.1 hi
    scan mono n b.1 (z+a.2+b.2) xs
  | _,_,_,_ => none

private theorem scan_sound {mono d s z} (p : Prefix mono d s z) (n : Nat) {xs}
    (h : xs∈codes (2*n) s.cut) : ∃ t c pole, scan mono n s z xs=some (t,c,pole) ∧
      Prefix mono (d+n) t c ∧ pole∈poleTiles true t.cut := by
  induction n generalizing d s z xs with
  | zero =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨s,z,a,rfl,p,ha⟩
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega] at h
    obtain ⟨lo,hlo,tail⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp tail
    obtain ⟨hi,hhi,tail⟩ := List.mem_flatMap.mp hys
    obtain ⟨ts,hts,rfl⟩ := List.mem_map.mp tail
    have a : lo∈beltTiles false s.cut := by simpa [show (2*n+1)%2=1 by omega] using hlo
    have b : hi∈beltTiles true (step mono false s lo).1.cut := by
      simpa [step,show (2*n)%2=0 by omega] using hhi
    obtain ⟨t,c,pole,hscan,reach,hpole⟩ := ih (.belts p a b) hts
    exact ⟨t,c,pole,hscan,by simpa only [show d+1+n=d+(n+1) by omega] using reach,hpole⟩

def readClosed (mono : Bool) (n : Nat) : Code → Option (State × Nat × Tile)
  | p::xs => scan mono n (initial mono p) 0 xs
  | [] => none

theorem read_closed {mono n x} (hx : x∈closedCodes 6 (2*n) (fixedNames mono)) :
    ∃ s z pole, readClosed mono n x=some (s,z,pole) ∧ Prefix mono n s z ∧ pole∈poleTiles true s.cut := by
  obtain ⟨p,hp,tail⟩ := List.mem_flatMap.mp hx
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp tail
  have init : Prefix mono 0 (initial mono p) 0 := .pole (List.mem_map.mpr ⟨p,hp,rfl⟩)
  obtain ⟨s,z,pole,sc,pr,h⟩ := scan_sound init n hxs
  exact ⟨s,z,pole,sc,by simpa using pr,h⟩

/-- The boundary computation returns the stated profile on every full
proper two-color-sector code, regardless of belt length. -/
theorem two_color_closed {n x} (hx : x∈closedCodes 6 (2*n) (fixedNames false)) :
    ∃ s pole, readClosed false n x=some (s,0,pole) ∧ profile false s pole=[1,2,1] := by
  obtain ⟨s,z,pole,sc,pr,h⟩ := read_closed hx
  obtain ⟨rfl,counts⟩ := two_color_profile pr
  have mem : profile false s pole ∈ closingProfiles false s := List.mem_map.mpr ⟨pole,h,rfl⟩
  rw [counts] at mem
  exact ⟨s,pole,sc,List.mem_singleton.mp mem⟩

/-- On every complete monochromatic-sector code for odd k at least
three, the two legal closing phases have exactly the two displayed
vertical-switch profiles, and the actual closing pole is one of them. -/
theorem monochrome_closed {n x} (hx : x∈closedCodes 6 (2*(n+1)) (fixedNames true)) :
    ∃ s pole, readClosed true (n+1) x=some (s,0,pole) ∧ pole∈poleTiles true s.cut ∧
      (closingProfiles true s).Perm [[0,0,0],[0,6,0]] := by
  obtain ⟨s,z,pole,sc,pr,h⟩ := read_closed hx
  obtain ⟨rfl,counts⟩ := monochrome_profile pr
  exact ⟨s,pole,sc,h,counts⟩

/-- The physical links passed to the component search at the two poles
and each belt. A compressed pair is a link joining its two cut ports. -/
def initialLinks (mono : Bool) (t : Tile) := (omitted mono).map (capLinks t)
def beltLinks (mono f : Bool) (s : State) (t : Tile) :=
  ((omitted mono).zip s.pairings).map fun (o,ps) =>
    links ps ++ cyclic (ringOrder f) (t.edgeColors.drop 12) o
def closingLinks (mono : Bool) (s : State) (t : Tile) :=
  ((omitted mono).zip s.pairings).map fun (o,ps) => links ps ++ capLinks t o

private def checked (n : Nat) (es : Links) := ComponentCertificates.check n es (components n es)
private def auditState (mono : Bool) (s : State) :=
  (poleTiles true s.cut).all (fun p => (closingLinks mono s p).all (checked 6)) &&
  (beltTiles false s.cut).all fun lo =>
    let mid := (step mono false s lo).1
    (beltLinks mono false s lo).all (checked 12) &&
    (beltTiles true mid.cut).all fun hi => (beltLinks mono true mid hi).all (checked 12)

private theorem audited : ∀ mono : Bool,
    (ends 6 (fixedNames mono)).all (fun t => (initialLinks mono t).all (checked 6))=true ∧
    (seeds mono ++ domain mono).all (auditState mono)=true := by native_decide

def ExactComponents (n : Nat) (es : Links) := ∀ a<n, ∀ b<n,
  (∃ c∈components n es, a∈c ∧ b∈c) ↔ Path (ComponentCertificates.Edge es) a b
private theorem exact_of_check {n es} (ok : checked n es=true) : ExactComponents n es :=
  fun _ a _ b => ComponentCertificates.same_block_iff ok a b

theorem initial_components {mono t es} (h : t∈ends 6 (fixedNames mono)) (e : es∈initialLinks mono t) :
    ExactComponents 6 es :=
  exact_of_check (List.all_eq_true.mp (List.all_eq_true.mp (audited mono).1 t h) es e)

private theorem state_audit {mono n s z} (p : Prefix mono n s z) : auditState mono s=true := by
  have member := (classified p).2
  have mem : s∈seeds mono ++ domain mono := by
    by_cases h : n=0
    · exact List.mem_append_left _ (by simpa only [if_pos h] using member)
    · exact List.mem_append_right _ (by simpa only [if_neg h] using member)
  exact List.all_eq_true.mp (audited mono).2 s mem

/-- At every length, all connected components computed during an
admissible pair of belts coincide with genuine two-color path classes. -/
theorem belt_components {mono n s z lo hi} (p : Prefix mono n s z) (a : lo∈beltTiles false s.cut)
    (b : hi∈beltTiles true (step mono false s lo).1.cut) {es}
    (e : es∈beltLinks mono false s lo ++ beltLinks mono true (step mono false s lo).1 hi) :
    ExactComponents 12 es := by
  have h := state_audit p
  simp only [auditState,Bool.and_eq_true] at h
  have pair := List.all_eq_true.mp h.2 lo a
  simp only [Bool.and_eq_true] at pair
  apply exact_of_check
  exact (List.mem_append.mp e).elim (List.all_eq_true.mp pair.1 es)
    (List.all_eq_true.mp (List.all_eq_true.mp pair.2 hi b) es)

theorem closing_components {mono n s z t es} (p : Prefix mono n s z) (h : t∈poleTiles true s.cut)
    (e : es∈closingLinks mono s t) : ExactComponents 6 es := by
  have c := state_audit p
  simp only [auditState,Bool.and_eq_true] at c
  exact exact_of_check (List.all_eq_true.mp (List.all_eq_true.mp c.1 t h) es e)
end ParityTunneling.OddPairings
