/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/

import JFlat.IndexSupport
import JFlat.Cellular
import Mathlib.Data.Finset.Card

/-! Count the vertices and sides in the union of retained polygons.
The result uses sets of distinct cells and is independent of the
order of the hash table and repeated owner labels. -/
namespace JFlat.Disk.Spherical.Fixed
open Radial

namespace Retain
abbrev Table (α : Type) [BEq α] [Hashable α] := Std.HashMap α (List Nat)
variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [DecidableEq α]
  (col : Nat → Nat) (k : Nat)

def survives (t : Table α) (x : α) : Prop := keep col k (t.getD x []) = true

def attach (xs : List α) (i : Nat) (initial : Table α) : Table α := Id.run do
  let mut t := initial
  for x in xs do t := t.insert x (i :: t.getD x [])
  return t

theorem add (xs : List α) (i : Nat) (m : Table α) (x : α) :
    survives col k (attach xs i m) x ↔ survives col k m x ∨ (x ∈ xs ∧ col i ≠ k) := by
  induction xs generalizing m with
  | nil => simp [attach]
  | cons a xs ih =>
    have e : attach (a::xs) i m = attach xs i (m.insert a (i::m.getD a [])) := by
      simp only [attach,List.forIn_cons]
      rfl
    rw [e,ih]
    by_cases h : a = x
    · subst a
      simp only [survives,Std.HashMap.getD_insert_self,keep,List.any_cons,Bool.or_eq_true,
        bne_iff_ne,List.mem_cons,true_or,true_and]
      tauto
    · simp [survives,Std.HashMap.getD_insert,h,Ne.symm h]

theorem count_keys (m : Table α) (s : Finset α) (ok : ∀ x, x ∈ s ↔ survives col k m x) :
    (m.toList.map Prod.snd).countP (keep col k) = s.card := by
  let t := m.toList.filter (keep col k ∘ Prod.snd)
  have nd : (m.toList.map Prod.fst).Nodup := by
    rw [Std.HashMap.map_fst_toList_eq_keys]
    exact Std.HashMap.nodup_keys
  have sub : (t.map Prod.fst).Sublist (m.toList.map Prod.fst) :=
    List.filter_sublist.map _
  have eq : (t.map Prod.fst).toFinset = s := by
    ext x
    rw [List.mem_toFinset,ok,survives,Std.HashMap.getD_eq_getD_getElem?]
    constructor
    · intro h
      obtain ⟨⟨a,l⟩,m,rfl⟩ := List.mem_map.mp h
      obtain ⟨mem,hk⟩ := List.mem_filter.mp m
      simp only [Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,Option.getD_some]
      exact hk
    · intro h
      cases e : m[x]? with
      | none => simp [e,keep] at h
      | some l =>
        rw [e] at h
        exact List.mem_map.mpr ⟨(x,l),List.mem_filter.mpr
          ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e,h⟩,rfl⟩
  rw [← eq,List.toFinset_card_of_nodup (nd.sublist sub),List.length_map,
    List.countP_map,List.countP_eq_length_filter]

abbrev Row := Block × Nat

def present (cells : Block → List α) (r : List Row) (x : α) :=
  ∃ b i, (b,i) ∈ r ∧ x ∈ cells b ∧ col i ≠ k

def union (cells : Block → List α) (r : List Row) :=
  ((r.filter fun z => col z.2 != k).flatMap fun z => cells z.1).toFinset

omit [BEq α] [Hashable α] [LawfulBEq α] in
theorem belongs (cells : Block → List α) (r : List Row) (x : α) :
    x ∈ union col k cells r ↔ present col k cells r x := by
  simp only [union,List.mem_toFinset,List.mem_flatMap,List.mem_filter,bne_iff_ne,present]
  constructor
  · rintro ⟨⟨b,i⟩,⟨a,c⟩,v⟩
    exact ⟨b,i,a,v,c⟩
  · rintro ⟨b,i,a,v,c⟩
    exact ⟨(b,i),⟨a,c⟩,v⟩

omit [BEq α] [Hashable α] [LawfulBEq α] [DecidableEq α] in
theorem cons (cells : Block → List α) (b : Block) (i : Nat) (r : List Row) (x : α) :
    present col k cells ((b,i)::r) x ↔
       (x ∈ cells b ∧ col i ≠ k) ∨ present col k cells r x := by
  constructor
  · rintro ⟨b',i',m,v,t⟩
    rcases List.mem_cons.mp m with e|e
    · cases e
      exact Or.inl ⟨v,t⟩
    · exact Or.inr ⟨_,_,e,v,t⟩
  · rintro (⟨v,t⟩|⟨b',i',m,v,t⟩)
    · exact ⟨_,_,List.mem_cons_self,v,t⟩
    · exact ⟨_,_,List.mem_cons_of_mem _ m,v,t⟩

end Retain
end JFlat.Disk.Spherical.Fixed

/-! Alternating counts in the retained radial subcomplex. Each
corner and side is counted once, even at shared seams. -/
namespace JFlat.Disk.Spherical.Fixed
open Radial

namespace Retain
abbrev Ledger := Table Pair × Table Block × List (List Nat)

def scanRows (r : List Row) (z : Ledger) : Ledger := Id.run do
  let mut v := z.1
  let mut l := z.2.1
  let mut f := z.2.2
  for (b,i) in r do
    f := [i] :: f
    for p in (Radial.corners b).eraseDups do v := v.insert p (i :: v.getD p [])
    for u in b.sides do l := l.insert u (i :: l.getD u [])
  return (v,l,f)

def update (b : Block) (i : Nat) (z : Ledger) : Ledger :=
  (attach (Radial.corners b).eraseDups i z.1,attach b.sides i z.2.1,[i]::z.2.2)

theorem step (b : Block) (i : Nat) (r : List Row) (z : Ledger) :
    scanRows ((b,i)::r) z = scanRows r (update b i z) := by
  simp only [scanRows,List.forIn_cons,update,attach]
  rfl

def initial : Ledger := ({},{},[])
def readLedger (z : Ledger) : Cells :=
  (z.1.toList.map Prod.snd,z.2.1.toList.map Prod.snd,z.2.2)

theorem read (d : Grid) :
    incidences d = readLedger (scanRows d.cells.toList initial) := by
  simp only [incidences,← Array.forIn_toList (xs:=d.cells),readLedger,scanRows,initial]
  rfl

variable (col : Nat → Nat) (k : Nat)

def countPages (r : List Row) := r.countP fun z => col z.2 != k

theorem scan (r : List Row) (z : Ledger) :
    let y := scanRows r z
    (∀ x, survives col k y.1 x ↔ survives col k z.1 x ∨ present col k Radial.corners r x) ∧
    (∀ x, survives col k y.2.1 x ↔ survives col k z.2.1 x ∨ present col k Block.sides r x) ∧
    y.2.2.countP (keep col k) = z.2.2.countP (keep col k) + countPages col k r := by
  induction r generalizing z with
  | nil =>
    change (∀ x, survives col k z.1 x ↔ _) ∧ (∀ x, survives col k z.2.1 x ↔ _) ∧
      z.2.2.countP (keep col k) = _
    simp [present,countPages]
  | cons e r ih =>
    obtain ⟨b,i⟩ := e
    rw [step]
    obtain ⟨v,l,f⟩ := ih (update b i z)
    refine ⟨fun x => ?_,fun x => ?_,?_⟩
    · rw [v,cons,update,add,List.mem_eraseDups,or_assoc]
    · rw [l,cons,update,add,or_assoc]
    · rw [f]
      simp only [update,countPages,List.countP_cons]
      have eq : keep col k [i] = (col i != k) := by simp [keep]
      rw [eq]
      omega

def vertexSet (d : Grid) := union col k Radial.corners d.cells.toList
def sideSet (d : Grid) := union col k Block.sides d.cells.toList

theorem alternating (d : Grid) :
    subEuler d col k = ((vertexSet col k d).card : Int) -
      (sideSet col k d).card + countPages col k d.cells.toList := by
  let y := scanRows d.cells.toList initial
  obtain ⟨v,l,f⟩ := scan col k d.cells.toList initial
  have vert := count_keys col k y.1 (vertexSet col k d) (fun x => by
    rw [vertexSet,belongs]
    simpa only [y,initial,survives,Std.HashMap.getD_empty,keep,List.any_nil,
      Bool.false_eq_true,false_or] using (v x).symm)
  have edge := count_keys col k y.2.1 (sideSet col k d) (fun x => by
    rw [sideSet,belongs]
    simpa only [y,initial,survives,Std.HashMap.getD_empty,keep,List.any_nil,
      Bool.false_eq_true,false_or] using (l x).symm)
  have face : y.2.2.countP (keep col k) = countPages col k d.cells.toList := by
    simpa [y,initial] using f
  rw [subEuler,read]
  change (((y.1.toList.map Prod.snd ++ y.2.2).countP (keep col k) : Nat) : Int) -
    (y.2.1.toList.map Prod.snd).countP (keep col k) = _
  rw [List.countP_append,vert,edge,face]
  omega

end Retain
end JFlat.Disk.Spherical.Fixed
