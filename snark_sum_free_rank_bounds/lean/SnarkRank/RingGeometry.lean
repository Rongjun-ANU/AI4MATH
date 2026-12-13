import Std

/-!
Geometry of the cyclic ring of m copies of the first Blanusa 4-pole.
Gemini 4 Neon, GPT 6.3 Astra and Igniz

Within each 18-vertex block, vertices 0..9 belong to the anchor and
10..17 to the Petersen link. The two seam edges join 12 and 13 to the
next block's 0 and 1. Bits 0..12 are the anchor edges, 13..22 the
link edges, and 23,24 are the edges (7,10) and (9,14).
-/

namespace RingGeom

abbrev Seam := BitVec 2
abbrev Shore := BitVec 18
abbrev Cell := BitVec 27
abbrev Pole := BitVec 29

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

/-- The order in each pair is low bit first. -/
def left (m : Shore) : Seam := m.extractLsb' 0 2
def right (m : Shore) : Seam := m.extractLsb' 12 2

/-! Each step adds the incoming seam cost and the 25-edge internal cost.
The first incoming pair is read from the last block. -/

def seamCost (a b : Seam) : Nat := (a ^^^ b).cpop.toNat

private theorem unpair {m n : Nat} (x : BitVec (m+n)) :
    ∃ a : BitVec m, ∃ b : BitVec n, x = a ++ b := by
  refine ⟨x.extractLsb' n m,x.extractLsb' 0 n,?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  split
  · next h => simp only [BitVec.getLsbD_extractLsb',decide_eq_true h,Bool.true_and,Nat.zero_add]
  · next h =>
    rw [BitVec.getLsbD_extractLsb',decide_eq_true (by omega : i-n < m),Bool.true_and,
      Nat.add_sub_of_le (by omega : n ≤ i)]

/-! Split the 18 vertices at the two R edges. On each side we can
check all shore masks directly in the kernel. -/
private abbrev A := BitVec 10
private abbrev B := BitVec 8
private def aIn (a : A) : Seam := a.extractLsb' 0 2
private def aOut (a : A) : Seam := BitVec.ofBool a[9] ++ BitVec.ofBool a[7]
private def bIn (b : B) : Seam := BitVec.ofBool b[4] ++ BitVec.ofBool b[0]
private def bOut (b : B) : Seam := b.extractLsb' 2 2

private def word : (l : List Bool) → BitVec l.length
  | [] => 0
  | x :: xs => BitVec.cons x (word xs)

private theorem wordCount (l : List Bool) : (word l).cpop.toNat = l.countP id := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [word, BitVec.toNat_cpop_cons, ih, List.countP_cons]
    cases x <;> simp [Nat.add_comm]

private def aBits (x : A) : List Bool :=
  [x[4] ^^ x[9], x[9] ^^ x[6], x[4] ^^ x[0], x[3] ^^ x[8], x[8] ^^ x[5],
   x[3] ^^ x[4], x[2] ^^ x[7], x[2] ^^ x[3], x[1] ^^ x[6], x[6] ^^ x[8],
   x[1] ^^ x[2], x[0] ^^ x[5], x[5] ^^ x[7]]

private def bBits (x : B) : List Bool :=
  [x[2] ^^ x[7], x[7] ^^ x[4], x[1] ^^ x[6], x[6] ^^ x[3], x[1] ^^ x[2],
   x[0] ^^ x[5], x[5] ^^ x[7], x[0] ^^ x[1], x[4] ^^ x[6], x[3] ^^ x[5]]

private def aCut (a : A) := (aBits a).countP id
private def bCut (b : B) := (bBits b).countP id

/-- Internal cut mask. From high to low, the two R edges are followed
by the ten B edges and thirteen A edges. -/
def inner (m : Shore) : BitVec 25 :=
  let a := m.extractLsb' 0 10
  let b := m.extractLsb' 10 8
  ((aOut a ^^^ bIn b) ++ word (bBits b)) ++ word (aBits a)

def internal (m : Shore) := (inner m).cpop.toNat

private theorem innerSplit (a : A) (b : B) :
    internal (b ++ a) = seamCost (aOut a) (bIn b) + bCut b + aCut a := by
  unfold internal inner
  rw [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right]
  exact (BitVec.toNat_cpop_append (x := (aOut a ^^^ bIn b) ++ word (bBits b))
    (y := word (aBits a))).trans (by
      rw [BitVec.toNat_cpop_append,wordCount,wordCount]
      rfl)

private theorem leftSplit (a : A) (b : B) : left (b ++ a) = aIn a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [left,aIn,BitVec.getLsbD_extractLsb',Nat.zero_add,BitVec.getLsbD_append,
    ite_eq_left (by omega : i < 10)]

private theorem rightSplit (a : A) (b : B) : right (b ++ a) = bOut b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [right,bOut,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,
    ite_eq_right (by omega : ¬12+i < 10),show 12+i-10 = 2+i by omega]

def finish (a : Seam) : List Shore → Seam
  | [] => a
  | m :: w => finish (right m) w

def boundaryFrom (a : Seam) : List Shore → Nat
  | [] => 0
  | m :: w => seamCost a (left m) + internal m + boundaryFrom (right m) w

def boundary (w : List Shore) := boundaryFrom (finish 0 w) w

private theorem finish_append (a : Seam) (u v : List Shore) :
    finish a (u ++ v) = finish (finish a u) v := by
  induction u generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (right x)

private theorem boundary_append (a : Seam) (u v : List Shore) :
    boundaryFrom a (u ++ v) = boundaryFrom a u + boundaryFrom (finish a u) v := by
  induction u generalizing a with
  | nil => simp [boundaryFrom, finish]
  | cons x xs ih =>
    simp only [List.cons_append, boundaryFrom, finish, ih, Nat.add_assoc]

def size (flip : Bool) (m : Shore) : Nat :=
  (if flip then ~~~m else m).cpop.toNat

private def potential (flip : Bool) (a : Seam) : Nat :=
  (if flip then ~~~a else a).cpop.toNat

private def lower (j : Nat) : Nat := if j = 0 then 0 else if j = 1 then 3 else 4

private theorem linkBound : ∀ (flip : Bool) (a b : Seam),
    potential flip a ≤ seamCost a b + potential flip b ∧
    potential flip b ≤ seamCost a b + potential flip a := by decide +kernel

private def Profile {n : Nat} (x : BitVec n) (a b : Seam) (t : Nat) :=
  (2 ≤ t ∨ x = 0 ∨ x = ~~~0) ∧
  b.cpop.toNat ≤ x.cpop.toNat ∧ a.cpop.toNat ≤ t + b.cpop.toNat ∧
  lower x.cpop.toNat ≤ a.cpop.toNat + b.cpop.toNat + t

/- Bound the memory per kernel reduction by splitting the anchor masks into
four batches of 256 according to their two high bits. -/
private def checkA (u : BitVec 2) :=
  ∀ v : BitVec 8, let x := u ++ v; Profile x (aIn x) (aOut x) (aCut x)

private theorem checkA0 : checkA 0 := by unfold checkA Profile; decide +kernel
private theorem checkA1 : checkA 1 := by unfold checkA Profile; decide +kernel
private theorem checkA2 : checkA 2 := by unfold checkA Profile; decide +kernel
private theorem checkA3 : checkA 3 := by unfold checkA Profile; decide +kernel

private theorem cutA (x : A) : Profile x (aIn x) (aOut x) (aCut x) := by
  obtain ⟨u,v,rfl⟩ := unpair (m := 2) (n := 8) x
  have split : ∀ u : BitVec 2, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
  rcases split u with rfl | rfl | rfl | rfl
  · exact checkA0 v
  · exact checkA1 v
  · exact checkA2 v
  · exact checkA3 v

private theorem cutB (x : B) : Profile x (bIn x) (bOut x) (bCut x) := by
  unfold Profile
  decide +kernel +revert

private theorem noBridge (m : Shore) :
    2#25 ≤ (inner m).cpop ∨ m = 0 ∨ m = ~~~0 := by
  obtain ⟨b,a,rfl⟩ := unpair (m := 8) (n := 10) m
  change 2 ≤ internal (b ++ a) ∨ _ ∨ _
  rw [innerSplit]
  rcases (cutA a).1 with h | rfl | rfl
  · left; omega
  all_goals
    rcases (cutB b).1 with h | rfl | rfl
    · left; omega
    all_goals decide

private theorem oneShore (m : Shore) :
    (right m).cpop.toNat ≤ m.cpop.toNat ∧
    (left m).cpop.toNat ≤ internal m + (right m).cpop.toNat ∧
    lower m.cpop.toNat ≤ (left m).cpop.toNat + (right m).cpop.toNat + internal m := by
  obtain ⟨b,a,rfl⟩ := unpair (m := 8) (n := 10) m
  rw [innerSplit,leftSplit,rightSplit,BitVec.toNat_cpop_append]
  obtain ⟨-,ha1,ha2,ha3⟩ := cutA a
  obtain ⟨-,hb1,hb2,hb3⟩ := cutB b
  have link := linkBound false (aOut a) (bIn b)
  simp only [potential,Bool.false_eq_true, ↓reduceIte] at link
  refine ⟨by omega,by omega,?_⟩
  unfold lower at *
  split at ha3 <;> (try split at ha3)
  all_goals split at hb3 <;> (try split at hb3)
  all_goals split <;> first | omega | split <;> omega

private theorem internal_not (m : Shore) : internal (~~~m) = internal m := by
  obtain ⟨b,a,rfl⟩ := unpair (m := 8) (n := 10) m
  rw [BitVec.not_append,innerSplit,innerSplit]
  have nb : ∀ x, BitVec.ofBool (!x) = ~~~(BitVec.ofBool x) := by decide
  have ns : ∀ p q, seamCost (~~~p) (~~~q) = seamCost p q := by decide
  simp only [aCut,bCut,aBits,bBits,aOut,bIn,BitVec.getElem_not,Bool.not_xor_not,nb,
    ← BitVec.not_append, ns]

private theorem blockBound (flip : Bool) (m : Shore) :
    potential flip (right m) ≤ size flip m ∧
    potential flip (left m) ≤ internal m + potential flip (right m) ∧
    lower (size flip m) ≤ potential flip (left m) + potential flip (right m) + internal m := by
  cases flip
  · exact oneShore m
  · have h := oneShore (~~~m)
    have hl : left (~~~m) = ~~~(left m) := BitVec.extractLsb'_not_of_lt (by decide)
    have hr : right (~~~m) = ~~~(right m) := BitVec.extractLsb'_not_of_lt (by decide)
    rw [hl, hr, internal_not] at h
    exact h

/-- If a cut costs less than two per block, some whole block exists.
Choose the shore on which that block is empty and start at its exit. -/
private theorem findAnchor (a : Seam) (w : List Shore)
    (h : boundaryFrom a w < 2 * w.length) :
    ∃ (u v : List Shore) (flip : Bool), w = u ++ v ∧ potential flip (finish a u) = 0 := by
  induction w generalizing a with
  | nil => simp [boundaryFrom] at h
  | cons m w ih =>
    rcases noBridge m with h2 | rfl | rfl
    · have hi : 2 ≤ internal m := BitVec.le_def.mp h2
      rw [boundaryFrom, List.length_cons] at h
      obtain ⟨u, v, flip, rfl, hz⟩ := ih (right m) (by omega)
      exact ⟨m :: u, v, flip, rfl, hz⟩
    · exact ⟨[0], w, false, rfl, by change potential false (right 0) = 0; decide⟩
    · exact ⟨[~~~0], w, true, rfl, by change potential true (right (~~~0)) = 0; decide⟩

/- The number of selected outgoing ports is a potential. Add it to the
crossing count so far. The adjusted count is at least 3 after one selected
vertex and 4 after two or more. A nonempty new block costs at least 3 in
isolation, and when only one vertex has been seen it can cancel at most
one pair of seam contributions. -/
private theorem advance (flip : Bool) (a : Seam) (m : Shore) (t j : Nat)
    (ha : potential flip a ≤ j) (ht : lower j ≤ t + potential flip a) :
    lower (j + size flip m) ≤
      t + (seamCost a (left m) + internal m) + potential flip (right m) := by
  obtain ⟨_, hout, hloc⟩ := blockBound flip m
  obtain ⟨h₁, h₂⟩ := linkBound flip a (left m)
  by_cases hj : j = 0
  · rw [hj, Nat.zero_add]
    omega
  by_cases hm : size flip m = 0
  · rw [hm, Nat.add_zero]
    omega
  have hj3 : 3 ≤ lower j := by
    unfold lower
    rw [ite_eq_right hj]
    split <;> decide
  have hm3 : 3 ≤ lower (size flip m) := by
    unfold lower
    rw [ite_eq_right hm]
    split <;> decide
  have hjm : lower (j + size flip m) = 4 := by
    unfold lower
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hjm]
  by_cases hj1 : j = 1
  · omega
  · have hj4 : lower j = 4 := by simp [lower, hj, hj1]
    omega

private theorem accumulate (flip : Bool) (a : Seam) (w : List Shore) (t j : Nat)
    (ha : potential flip a ≤ j) (ht : lower j ≤ t + potential flip a) :
    lower (j + (w.map (size flip)).sum) ≤
      t + boundaryFrom a w + potential flip (finish a w) := by
  induction w generalizing a t j with
  | nil => simpa [boundaryFrom, finish] using ht
  | cons m w ih =>
    have hinc := advance flip a m t j ha ht
    have hnext : potential flip (right m) ≤ j + size flip m :=
      Nat.le_trans (blockBound flip m).1 (Nat.le_add_left _ _)
    have h := ih (right m) (t + (seamCost a (left m) + internal m))
      (j + size flip m) hnext hinc
    simpa only [List.map_cons, List.sum_cons, Nat.add_assoc, boundaryFrom, finish] using h

private theorem smallSide (a : Seam) (u v : List Shore) (flip : Bool)
    (hz : potential flip (finish a u) = 0)
    (hend : finish a (u ++ v) = a) (hcut : boundaryFrom a (u ++ v) ≤ 3) :
    ((u ++ v).map (size flip)).sum ≤ 1 := by
  rw [finish_append] at hend
  rw [boundary_append] at hcut
  have h := accumulate flip (finish a u) (v ++ u) 0 0 (by omega) (by simp [lower])
  rw [boundary_append, finish_append, hend, hz, Nat.zero_add, Nat.zero_add,
    Nat.add_zero, List.map_append, List.sum_append] at h
  rw [List.map_append, List.sum_append]
  unfold lower at h
  split at h
  · omega
  · split at h <;> omega

/-- Any cut of at most three edges in a ring of at least two fragments
has a shore containing at most one vertex. In particular no such cut
can separate two cycles. -/
theorem cyclicFourDirect (w : List Shore) (hsize : 2 ≤ w.length)
    (hcut : boundary w ≤ 3) :
    (w.map (size false)).sum ≤ 1 ∨ (w.map (size true)).sum ≤ 1 := by
  unfold boundary at hcut
  have hend : finish (finish 0 w) w = finish 0 w := by cases w <;> rfl
  obtain ⟨u, v, flip, rfl, hz⟩ := findAnchor (finish 0 w) w (by omega)
  have h := smallSide _ u v flip hz hend hcut
  cases flip
  · exact .inl h
  · exact .inr h

/-! Even-degree edge sets. In a cell, bits 25 and 26 are the outgoing
seam. The local pole inserts the incoming pair at positions 25,26 and
moves the outgoing pair to 27,28. -/

def outgoing (c : Cell) : Seam := c.extractLsb' 25 2

def localEdges (a : Seam) (c : Cell) : Pole :=
  (outgoing c ++ a) ++ c.extractLsb' 0 25

def star (x y z : Bool) : Bool := !(x ^^ y ^^ z)

/-- The 18 vertices are checked in order 0..17. -/
def evenPole (x : Pole) : Bool :=
  star x[1] x[10] x[25] &&
  star x[2] x[4] x[26] &&
  star x[2] x[6] x[5] &&
  star x[7] x[9] x[5] &&
  star x[7] x[10] x[12] &&
  star x[0] x[1] x[8] &&
  star x[3] x[4] x[11] &&
  star x[0] x[6] x[23] &&
  star x[3] x[8] x[9] &&
  star x[11] x[12] x[24] &&
  star x[15] x[17] x[23] &&
  star x[15] x[18] x[20] &&
  star x[18] x[22] x[27] &&
  star x[13] x[19] x[28] &&
  star x[14] x[21] x[24] &&
  star x[13] x[16] x[17] &&
  star x[14] x[19] x[20] &&
  star x[16] x[21] x[22]

def evenBlock (a : Seam) (c : Cell) : Bool := evenPole (localEdges a c)
def weight (c : Cell) : Nat := c.cpop.toNat

private def evenA (p : Seam) (a : BitVec 13) (r : Seam) : Prop :=
  star a[1] a[10] p[0] = true ∧
  star a[2] a[4] p[1] = true ∧
  star a[2] a[6] a[5] = true ∧
  star a[7] a[9] a[5] = true ∧
  star a[7] a[10] a[12] = true ∧
  star a[0] a[1] a[8] = true ∧
  star a[3] a[4] a[11] = true ∧
  star a[0] a[6] r[0] = true ∧
  star a[3] a[8] a[9] = true ∧
  star a[11] a[12] r[1] = true

private def evenB (r : Seam) (b : BitVec 10) (q : Seam) : Prop :=
  star b[2] b[4] r[0] = true ∧
  star b[2] b[5] b[7] = true ∧
  star b[5] b[9] q[0] = true ∧
  star b[0] b[6] q[1] = true ∧
  star b[1] b[8] r[1] = true ∧
  star b[0] b[3] b[4] = true ∧
  star b[1] b[6] b[7] = true ∧
  star b[3] b[8] b[9] = true

private theorem splitEven (p : Seam) (a : BitVec 13) (r : Seam) (b : BitVec 10) (q : Seam)
    (h : evenBlock p (q ++ (r ++ (b ++ a))) = true) : evenA p a r ∧ evenB r b q := by
  unfold evenBlock localEdges outgoing at h
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right] at h
  have read (i : Nat) : ((q ++ p) ++ (r ++ (b ++ a)) : Pole).getLsbD i =
      if i < 25 then if i < 23 then
        if i < 13 then a.getLsbD i else b.getLsbD (i-13)
      else r.getLsbD (i-23)
      else if i-25 < 2 then p.getLsbD (i-25) else q.getLsbD (i-25-2) := by
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append,
      BitVec.getLsbD_append]
  simpa only [evenPole, evenA, evenB, and_assoc, Bool.and_eq_true, ← BitVec.getLsbD_eq_getElem,
    read, Nat.reduceLT, Nat.reduceSub, ↓reduceIte] using h

private theorem pop {n : Nat} (x : BitVec (n+1)) :
    ∃ b : Bool, ∃ y : BitVec n, x = BitVec.cons b y :=
  ⟨x.msb, x.setWidth n, (BitVec.cons_msb_setWidth x).symm⟩

private theorem rule1 {x y z : Bool} (h : star x y z = true) : x = (y ^^ z) := by
  decide +revert

private theorem rule2 {x y z : Bool} (h : star x y z = true) : y = (x ^^ z) := by
  decide +revert

private theorem rule3 {x y z : Bool} (h : star x y z = true) : z = (x ^^ y) := by
  decide +revert

/- Solve ten vertex equations for ten bits. With empty input the five
remaining bits are a3, a4, a7, a9 and a10. -/
private theorem smallA (a : BitVec 13) (r : Seam) (h : evenA 0 a r)
    (hw : a.cpop.toNat + r.cpop.toNat < 5) : a = 0 ∧ r = 0 := by
  obtain ⟨a12,a,rfl⟩ := pop (n := 12) a
  obtain ⟨a11,a,rfl⟩ := pop (n := 11) a
  obtain ⟨a10,a,rfl⟩ := pop (n := 10) a
  obtain ⟨a9,a,rfl⟩ := pop (n := 9) a
  obtain ⟨a8,a,rfl⟩ := pop (n := 8) a
  obtain ⟨a7,a,rfl⟩ := pop (n := 7) a
  obtain ⟨a6,a,rfl⟩ := pop (n := 6) a
  obtain ⟨a5,a,rfl⟩ := pop (n := 5) a
  obtain ⟨a4,a,rfl⟩ := pop (n := 4) a
  obtain ⟨a3,a,rfl⟩ := pop (n := 3) a
  obtain ⟨a2,a,rfl⟩ := pop (n := 2) a
  obtain ⟨a1,a,rfl⟩ := pop (n := 1) a
  obtain ⟨a0,a,rfl⟩ := pop (n := 0) a
  rw [BitVec.eq_nil a] at *
  obtain ⟨r1,r,rfl⟩ := pop (n := 1) r
  obtain ⟨r0,r,rfl⟩ := pop (n := 0) r
  rw [BitVec.eq_nil r] at *
  simp [evenA, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_cons] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have := rule1 h0; clear h0; subst a1
  have := rule1 h1; clear h1; subst a2
  have := rule3 h3; clear h3; subst a5
  have := rule2 h2; clear h2; subst a6
  have := rule3 h4; clear h4; subst a12
  have := rule3 h6; clear h6; subst a11
  have := rule2 h8; clear h8; subst a8
  have := rule1 h5; clear h5; subst a0
  have := rule3 h7; clear h7; subst r0
  have := rule3 h9; clear h9; subst r1
  decide +kernel +revert

/- On the link the eight equations leave b3, b4, b7, b8 and the two
input bits free. Check all 64 possibilities. -/
private theorem smallB (r : Seam) (b : BitVec 10) (q : Seam) (h : evenB r b q)
    (hw : b.cpop.toNat + q.cpop.toNat < 5) :
    (r = 0 → b = 0 ∧ q = 0) ∧ (q ≠ 0 → 2 ≤ b.cpop.toNat + q.cpop.toNat) := by
  obtain ⟨r1,r,rfl⟩ := pop (n := 1) r
  obtain ⟨r0,r,rfl⟩ := pop (n := 0) r
  rw [BitVec.eq_nil r] at *
  obtain ⟨b9,b,rfl⟩ := pop (n := 9) b
  obtain ⟨b8,b,rfl⟩ := pop (n := 8) b
  obtain ⟨b7,b,rfl⟩ := pop (n := 7) b
  obtain ⟨b6,b,rfl⟩ := pop (n := 6) b
  obtain ⟨b5,b,rfl⟩ := pop (n := 5) b
  obtain ⟨b4,b,rfl⟩ := pop (n := 4) b
  obtain ⟨b3,b,rfl⟩ := pop (n := 3) b
  obtain ⟨b2,b,rfl⟩ := pop (n := 2) b
  obtain ⟨b1,b,rfl⟩ := pop (n := 1) b
  obtain ⟨b0,b,rfl⟩ := pop (n := 0) b
  rw [BitVec.eq_nil b] at *
  obtain ⟨q1,q,rfl⟩ := pop (n := 1) q
  obtain ⟨q0,q,rfl⟩ := pop (n := 0) q
  rw [BitVec.eq_nil q] at *
  simp [evenB, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_cons] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  have := rule1 h0; clear h0; subst b2
  have := rule2 h1; clear h1; subst b5
  have := rule1 h4; clear h4; subst b1
  have := rule1 h5; clear h5; subst b0
  have := rule2 h6; clear h6; subst b6
  have := rule3 h3; clear h3; subst q1
  have := rule3 h7; clear h7; subst b9
  have := rule3 h2; clear h2; subst q0
  decide +kernel +revert

private theorem smallCell (p : Seam) (c : Cell)
    (hv : evenBlock p c = true) (hw : c.cpop < 5) :
    (p = 0 → c = 0) ∧ (outgoing c ≠ 0 → 3#27 ≤ c.cpop) := by
  obtain ⟨q,d,rfl⟩ := unpair (m := 2) (n := 25) c
  obtain ⟨r,e,rfl⟩ := unpair (m := 2) (n := 23) d
  obtain ⟨b,a,rfl⟩ := unpair (m := 10) (n := 13) e
  obtain ⟨ha,hb⟩ := splitEven p a r b q hv
  change (q ++ (r ++ (b ++ a))).cpop.toNat < 5 at hw
  rw [BitVec.toNat_cpop_append, BitVec.toNat_cpop_append, BitVec.toNat_cpop_append] at hw
  obtain ⟨hz,hq⟩ := smallB r b q hb (by omega)
  constructor
  · rintro rfl
    obtain ⟨rfl,rfl⟩ := smallA a r ha (by omega)
    obtain ⟨rfl,rfl⟩ := hz rfl
    decide
  · rw [outgoing, BitVec.extractLsb'_append_eq_left]
    intro hn
    have h := hq hn
    have hr : r ≠ 0 := fun e => hn (hz e).2
    have pos : ∀ s : Seam, s ≠ 0 → 1 ≤ s.cpop.toNat := by decide
    have hp := pos r hr
    change 3 ≤ (q ++ (r ++ (b ++ a))).cpop.toNat
    rw [BitVec.toNat_cpop_append, BitVec.toNat_cpop_append, BitVec.toNat_cpop_append]
    omega

def lastPort (a : Seam) : List Cell → Seam
  | [] => a
  | c :: w => lastPort (outgoing c) w

def evenFrom (a : Seam) : List Cell → Prop
  | [] => True
  | c :: w => evenBlock a c = true ∧ evenFrom (outgoing c) w

def EvenSet (w : List Cell) := evenFrom (lastPort 0 w) w

/-- On a path of weight less than five, an empty incoming seam forces
the whole path to be empty. A nonempty final seam forces every outgoing
seam to be nonempty, costing at least three edges in every block. -/
private theorem shortEven (a : Seam) (w : List Cell) (h : evenFrom a w)
    (hsmall : (w.map weight).sum < 5) :
    (a = 0 → (w.map weight).sum = 0) ∧
    (lastPort a w ≠ 0 → a ≠ 0 ∧ 3 * w.length ≤ (w.map weight).sum) := by
  induction w generalizing a with
  | nil => simp [lastPort]
  | cons c w ih =>
    rw [evenFrom] at h
    rw [List.map_cons, List.sum_cons] at hsmall
    obtain ⟨ih0, ih1⟩ := ih (outgoing c) h.2 (by omega)
    have hc : weight c < 5 := by omega
    obtain ⟨p, q⟩ := smallCell a c h.1 (BitVec.lt_def.mpr hc)
    rw [List.map_cons, List.sum_cons, lastPort, List.length_cons]
    constructor
    · intro ha
      have hz := p ha
      rw [ih0 (by rw [hz]; decide), hz, Nat.add_zero]
      decide
    · intro hl
      obtain ⟨ho, hw⟩ := ih1 hl
      have h3 : 3 ≤ weight c := BitVec.le_def.mp (q ho)
      constructor
      · intro ha
        exact ho (by rw [p ha]; decide)
      · omega

/-- A nonempty even-degree edge subset has at least five edges. -/
theorem girthLower (w : List Cell) (hsize : 2 ≤ w.length) (h : EvenSet w)
    (hpos : 0 < (w.map weight).sum) : 5 ≤ (w.map weight).sum := by
  by_cases h5 : 5 ≤ (w.map weight).sum
  · exact h5
  have hend : lastPort (lastPort 0 w) w = lastPort 0 w := by cases w <;> rfl
  obtain ⟨h0, h1⟩ := shortEven (lastPort 0 w) w h (by omega)
  rw [hend] at h1
  by_cases hz : lastPort 0 w = 0
  · have := h0 hz
    omega
  · have := (h1 hz).2
    omega

private theorem emptyCells (m : Nat) :
    lastPort 0 (List.replicate m 0) = 0 ∧ evenFrom 0 (List.replicate m 0) := by
  induction m with
  | zero => exact ⟨rfl, trivial⟩
  | succ m ih =>
    rw [List.replicate_succ, lastPort, evenFrom, show outgoing 0 = 0 by decide]
    exact ⟨ih.1, by decide, ih.2⟩

/-- Bits 10,7,9,8,1 give the pentagon 0–4–3–8–5–0 in the first anchor. -/
theorem pentagon (m : Nat) (hm : 2 ≤ m) :
    ∃ w : List Cell, w.length = m ∧ EvenSet w ∧ (w.map weight).sum = 5 := by
  refine ⟨1922 :: List.replicate (m - 1) 0, ?_, ?_, ?_⟩
  · rw [List.length_cons, List.length_replicate]
    omega
  · obtain ⟨hl, he⟩ := emptyCells (m - 1)
    unfold EvenSet
    rw [lastPort, evenFrom, show outgoing 1922 = 0 by decide, hl]
    exact ⟨by decide, he⟩
  · rw [List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate_nat,
      show weight 0 = 0 by decide, Nat.mul_zero, Nat.add_zero]
    decide

/-- The minimum weight of a nonempty even-degree subset is five. -/
theorem girthFive (m : Nat) (hm : 2 ≤ m) :
    (∀ w : List Cell, w.length = m → EvenSet w →
      0 < (w.map weight).sum → 5 ≤ (w.map weight).sum) ∧
    ∃ w : List Cell, w.length = m ∧ EvenSet w ∧ (w.map weight).sum = 5 := by
  refine ⟨?_, pentagon m hm⟩
  intro w hlen
  exact girthLower w (by omega)

end RingGeom
