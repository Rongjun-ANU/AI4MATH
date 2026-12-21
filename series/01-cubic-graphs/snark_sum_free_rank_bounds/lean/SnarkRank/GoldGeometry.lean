import Std

/-!
Goldberg snarks: cyclic edge-connectivity and girth in the block model.

Gemini 4 Neon, GPT 6.3 Astra and Igniz
-/

namespace GoldGeom

abbrev Seam := Fin 8
abbrev Shore := Fin 256
abbrev Cell := Fin 4096

def bit (x i : Nat) : Nat := (x >>> i) &&& 1

/-! Shared trace machinery. The final seam of each block is the incoming
seam of its successor, and closed traces identify the last seam with the
first. Each step contributes a nonnegative integer cost. -/

structure Model (α : Type) where
  out : α → Seam
  valid : Seam → α → Bool
  cost : Seam → α → Nat

inductive Path {α : Type} (M : Model α) : Seam → List α → Seam → Nat → Prop where
  | nil (s) : Path M s [] s 0
  | cons {s e x w n} (v : M.valid s x = true) (p : Path M (M.out x) w e n) :
      Path M s (x :: w) e (M.cost s x + n)

def Closed {α : Type} (M : Model α) (w : List α) (n : Nat) : Prop :=
  ∃ s, Path M s w s n

variable {α : Type} {M : Model α} {s e f : Seam} {u v w : List α} {n k : Nat}

theorem Path.append (p : Path M s u e n) (q : Path M e v f k) :
    Path M s (u ++ v) f (n + k) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .cons h (ih q)

/-- A path costing less than its length contains a zero-cost step.
Split immediately *after* such a step. -/
private theorem splitCheap (p : Path M s w e n) (cheap : n < w.length) :
    ∃ (u v : List α) (a : Seam) (x : α) (i j : Nat),
      w = u ++ v ∧ M.cost a x = 0 ∧ M.valid a x = true ∧
      Path M s u (M.out x) i ∧ Path M (M.out x) v e j ∧ n = i + j := by
  induction p with
  | nil => simp at cheap
  | @cons s e x w n h p ih =>
    by_cases hz : M.cost s x = 0
    · exact ⟨[x], w, s, x, M.cost s x + 0, n, rfl, hz, h, .cons h (.nil _), p, rfl⟩
    · rw [List.length_cons] at cheap
      obtain ⟨u, v, a, y, i, j, rfl, hy, hv, l, r, rfl⟩ := ih (by omega)
      exact ⟨x :: u, v, a, y, M.cost s x + i, j, rfl, hy, hv, .cons h l, r,
        (Nat.add_assoc _ _ _).symm⟩

/-- Rotation retains the exact cost and permits starting from a seam
immediately after a zero-cost block. -/
private theorem rotateCheap (c : Closed M w n) (cheap : n < w.length) :
    ∃ (u v : List α) (a : Seam) (x : α),
      w = u ++ v ∧ M.cost a x = 0 ∧ M.valid a x = true ∧
      Path M (M.out x) (v ++ u) (M.out x) n := by
  obtain ⟨s, p⟩ := c
  obtain ⟨u, v, a, x, i, j, hu, hz, hv, l, r, rfl⟩ := splitCheap p cheap
  exact ⟨u, v, a, x, hu, hz, hv, by rw [Nat.add_comm]; exact r.append l⟩

/-! A shore mask lists the vertices u,v,x,y,z,w,s,t in bits 0..7.
The link edges are ordered t→s, y→x, u→u. -/

def ports (m : Shore) (i j : Nat) : Seam :=
  ⟨(bit m.val i + 2 * bit m.val j + 4 * bit m.val 0) % 8, Nat.mod_lt _ (by decide)⟩

def left (m : Shore) := ports m 6 2
def right (m : Shore) := ports m 7 3

def pop3 (q : Seam) : Nat := bit q.val 0 + bit q.val 1 + bit q.val 2

def pop8 (m : Shore) : Nat :=
  bit m.val 0 + bit m.val 1 + bit m.val 2 + bit m.val 3 +
  bit m.val 4 + bit m.val 5 + bit m.val 6 + bit m.val 7

def diff (m : Shore) (i j : Nat) : Nat := bit m.val i ^^^ bit m.val j

/-- Number of crossing edges among uv, xy, xz, yw, zv, zt, vw, ws, st. -/
def internal (m : Shore) : Nat :=
  diff m 0 1 + diff m 2 3 + diff m 2 4 + diff m 3 5 +
  diff m 4 1 + diff m 4 7 + diff m 1 5 + diff m 5 6 + diff m 6 7

def seamCost (a b : Seam) : Nat :=
  pop3 ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩

def cuts : Model Shore where
  out := right
  valid := fun _ _ => true
  cost := fun a m => seamCost a (left m) + internal m

/-- Select either shore of the cut. -/
def size (flip : Bool) (m : Shore) : Nat :=
  if flip then 8 - pop8 m else pop8 m

def potential (flip : Bool) (s : Seam) : Nat :=
  if flip then 3 - pop3 s else pop3 s

private def lower (v : Nat) : Nat := if v = 0 then 0 else if v = 1 then 3 else 4

private theorem linkBound : ∀ (flip : Bool) (a b : Seam),
    potential flip a ≤ seamCost a b + potential flip b ∧
    potential flip b ≤ seamCost a b + potential flip a := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem blockBound : ∀ (flip : Bool) (m : Shore),
    potential flip (right m) ≤ size flip m ∧
    potential flip (left m) ≤ internal m + potential flip (right m) ∧
    lower (size flip m) ≤ potential flip (left m) + internal m + potential flip (right m) := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem anchor : ∀ (m : Shore), internal m = 0 →
    potential false (right m) = 0 ∨ potential true (right m) = 0 := by decide +kernel

/- The potential counts the selected vertices among the outgoing ports.
Adding it to the spent cost gives a lower bound of 3 after one vertex
and 4 after two or more. A new block cannot decrease the adjusted cost.
If exactly one vertex has been seen, at most one seam bit can be set, so
the next nonempty block increases the adjusted cost by at least 3−2. -/
private theorem advance (flip : Bool) (a : Seam) (m : Shore) (t j : Nat)
    (ha : potential flip a ≤ j) (ht : lower j ≤ t + potential flip a) :
    lower (j + size flip m) ≤ t + cuts.cost a m + potential flip (right m) := by
  obtain ⟨_, hout, hloc⟩ := blockBound flip m
  obtain ⟨h₁, h₂⟩ := linkBound flip a (left m)
  change lower (j + size flip m) ≤
    t + (seamCost a (left m) + internal m) + potential flip (right m)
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

private theorem accumulate (flip : Bool) {w : List Shore}
    (p : Path cuts s w e n) (t j : Nat)
    (ha : potential flip s ≤ j) (ht : lower j ≤ t + potential flip s) :
    lower (j + (w.map (size flip)).sum) ≤ t + n + potential flip e := by
  induction p generalizing t j with
  | nil => simpa using ht
  | @cons a e m w n _ _ ih =>
    have hinc := advance flip a m t j ha ht
    have hnext : potential flip (cuts.out m) ≤ j + size flip m :=
      Nat.le_trans (blockBound flip m).1 (Nat.le_add_left _ _)
    have h := ih (t + cuts.cost a m) (j + size flip m) hnext hinc
    simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using h

private theorem smallSide {w : List Shore} (flip : Bool)
    (p : Path cuts s w s n) (hzero : potential flip s = 0) (hcut : n ≤ 3) :
    (w.map (size flip)).sum ≤ 1 := by
  have h := accumulate flip p 0 0 (by omega) (by simp [lower])
  simp only [hzero, Nat.zero_add, Nat.add_zero] at h
  unfold lower at h
  split at h
  · omega
  · split at h <;> omega

/-- Every cut of size at most three in a Goldberg ring of at least five
blocks has a shore of size at most one. A nonempty cyclic shore needs
more than one vertex, so this implies cyclic 4-edge-connectivity. -/
theorem cyclicFour {w : List Shore} (hsize : 5 ≤ w.length)
    (h : Closed cuts w n) (hcut : n ≤ 3) :
    (w.map (size false)).sum ≤ 1 ∨ (w.map (size true)).sum ≤ 1 := by
  obtain ⟨u, v, a, m, rfl, hz, _, p⟩ := rotateCheap h (by omega)
  change seamCost a (left m) + internal m = 0 at hz
  rcases anchor m (by omega) with h0 | h0
  · left
    simpa only [List.map_append, List.sum_append, Nat.add_comm] using
      smallSide false p h0 hcut
  · right
    simpa only [List.map_append, List.sum_append, Nat.add_comm] using
      smallSide true p h0 hcut

/-! Edge masks use the order uv, xy, xz, yw, zv, zt, vw, ws, st,
followed by the outgoing edges at t, y, u. Incoming bits correspond to
s, x, u. Thus each undirected edge contributes to the cost once. -/

def outgoing (c : Cell) : Seam :=
  ⟨(c.val >>> 9) % 8, Nat.mod_lt _ (by decide)⟩

def weight (c : Cell) : Nat :=
  bit c.val 0 + bit c.val 1 + bit c.val 2 + bit c.val 3 + bit c.val 4 +
  bit c.val 5 + bit c.val 6 + bit c.val 7 + bit c.val 8 + pop3 (outgoing c)

/-- Degree parity at u,v,x,y,z,w,s,t respectively. -/
def evenBlock (a : Seam) (c : Cell) : Bool :=
  decide ((bit c.val 0 + bit a.val 2 + bit c.val 11) % 2 = 0 ∧
    (bit c.val 0 + bit c.val 4 + bit c.val 6) % 2 = 0 ∧
    (bit c.val 1 + bit c.val 2 + bit a.val 1) % 2 = 0 ∧
    (bit c.val 1 + bit c.val 3 + bit c.val 10) % 2 = 0 ∧
    (bit c.val 2 + bit c.val 4 + bit c.val 5) % 2 = 0 ∧
    (bit c.val 3 + bit c.val 6 + bit c.val 7) % 2 = 0 ∧
    (bit c.val 7 + bit c.val 8 + bit a.val 0) % 2 = 0 ∧
    (bit c.val 5 + bit c.val 8 + bit c.val 9) % 2 = 0)

def cycles : Model Cell where
  out := outgoing
  valid := evenBlock
  cost := fun _ c => weight c

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem weightZero : ∀ c : Cell, weight c = 0 → c = 0 := by decide +kernel

private theorem emptyIncoming : ∀ a : Seam, evenBlock a 0 = true → a = 0 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
private theorem firstCell : ∀ c : Cell, evenBlock 0 c = true → weight c ≠ 0 →
    4 ≤ weight c ∧ (outgoing c = 0 → 5 ≤ weight c) := by decide +kernel

private theorem dryPath {w : List Cell} (p : Path cycles s w e n) (hz : n = 0) :
    s = e := by
  induction p with
  | nil => rfl
  | @cons s e c w n h _ ih =>
    change weight c + n = 0 at hz
    have hc := weightZero c (by omega)
    subst c
    exact (emptyIncoming s h).trans (ih (by omega))

private theorem returnCost {w : List Cell} (p : Path cycles s w e n)
    (hs : s = 0) (he : e = 0) : n = 0 ∨ 5 ≤ n := by
  induction p with
  | nil => exact .inl rfl
  | @cons s e c w n h q ih =>
    subst s
    change weight c + n = 0 ∨ 5 ≤ weight c + n
    by_cases hz : weight c = 0
    · rw [hz, Nat.zero_add]
      exact ih (by rw [weightZero c hz]; rfl) he
    obtain ⟨h4, h5⟩ := firstCell c h hz
    right
    by_cases hn : n = 0
    · have ho : outgoing c = 0 := (dryPath q hn).trans he
      exact Nat.le_trans (h5 ho) (Nat.le_add_right _ _)
    · omega

/-- A nonempty even-degree edge set needs five or more edges. If fewer
than five are used, some block has no outgoing or internal edge. Rotate
to its right seam. The first active block costs at least four, and if
it costs only four, another edge is needed to close the walk. -/
theorem girthLower {w : List Cell} (hsize : 5 ≤ w.length)
    (h : Closed cycles w n) (hpos : 0 < n) : 5 ≤ n := by
  by_cases h5 : 5 ≤ n
  · exact h5
  obtain ⟨_, _, _, c, _, hz, _, p⟩ := rotateCheap h (by omega)
  have hc := weightZero c hz
  have hs : cycles.out c = 0 := by rw [hc]; rfl
  exact (returnCost p hs hs).resolve_left (by omega)

private theorem emptyBlocks (k : Nat) :
    Path cycles 0 (List.replicate k (0 : Cell)) 0 0 := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    rw [List.replicate_succ]
    exact Path.cons (M := cycles) (s := 0) (x := 0) (n := 0) (by decide) ih

/-- The first block contributes the pentagon x–y–w–v–z–x.
Its mask 94 sets exactly bits 1, 2, 3, 4, 6. -/
theorem pentagon (k : Nat) (hsize : 5 ≤ k) :
    ∃ w : List Cell, w.length = k ∧ Closed cycles w 5 := by
  refine ⟨94 :: List.replicate (k - 1) 0, ?_, 0, ?_⟩
  · simp only [List.length_cons, List.length_replicate]
    omega
  · exact Path.cons (M := cycles) (s := 0) (x := 94) (n := 0)
      (by decide) (emptyBlocks (k - 1))

/-! Direct formulations on arbitrary lists. These supply the cyclic
boundary condition from the last block without assuming a trace. -/

private theorem lastIdem (l : List Seam) :
    l.getLastD (l.getLastD 0) = l.getLastD 0 := by
  cases l with
  | nil => rfl
  | cons x xs => rw [List.getLastD_cons, List.getLastD_cons]

def boundaryFrom (a : Seam) : List Shore → Nat
  | [] => 0
  | x :: xs => seamCost a (left x) + internal x + boundaryFrom (right x) xs

/-- Total number of edges across a vertex cut, including the closing seam. -/
def boundary (w : List Shore) : Nat :=
  boundaryFrom ((w.map right).getLastD 0) w

private theorem cutPath (a : Seam) (w : List Shore) :
    Path cuts a w ((w.map right).getLastD a) (boundaryFrom a w) := by
  induction w generalizing a with
  | nil => exact .nil _
  | cons x xs ih =>
    rw [List.map_cons, List.getLastD_cons]
    exact .cons (M := cuts) (s := a) (x := x) rfl (ih (right x))

theorem cyclicFourDirect (w : List Shore) (hsize : 5 ≤ w.length)
    (hcut : boundary w ≤ 3) :
    (w.map (size false)).sum ≤ 1 ∨ (w.map (size true)).sum ≤ 1 := by
  have p := cutPath ((w.map right).getLastD 0) w
  rw [lastIdem] at p
  exact cyclicFour hsize ⟨_, p⟩ hcut

def evenFrom (a : Seam) : List Cell → Prop
  | [] => True
  | x :: xs => evenBlock a x = true ∧ evenFrom (outgoing x) xs

/-- Every vertex has even degree in the selected edge set. -/
def EvenSet (w : List Cell) : Prop :=
  evenFrom ((w.map outgoing).getLastD 0) w

private theorem edgePath (a : Seam) (w : List Cell) (h : evenFrom a w) :
    Path cycles a w ((w.map outgoing).getLastD a) (w.map weight).sum := by
  induction w generalizing a with
  | nil => exact .nil _
  | cons x xs ih =>
    rw [List.map_cons, List.getLastD_cons, List.map_cons, List.sum_cons]
    rw [evenFrom] at h
    exact .cons (M := cycles) (s := a) (x := x) h.1 (ih (outgoing x) h.2)

private theorem edgeFacts {w : List Cell} (p : Path cycles s w e n) :
    evenFrom s w ∧ (w.map outgoing).getLastD s = e ∧ (w.map weight).sum = n := by
  induction p with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | @cons a e c w n hv _ ih =>
    rw [List.map_cons, List.getLastD_cons, List.map_cons, List.sum_cons, ih.2.2]
    exact ⟨⟨hv, ih.1⟩, ih.2.1, rfl⟩

theorem closedCycles (w : List Cell) (n : Nat) :
    Closed cycles w n ↔ EvenSet w ∧ (w.map weight).sum = n := by
  constructor
  · rintro ⟨a, p⟩
    obtain ⟨hv, hs, hc⟩ := edgeFacts p
    refine ⟨?_, hc⟩
    cases w with
    | nil => trivial
    | cons c w =>
      unfold EvenSet
      rw [List.map_cons, List.getLastD_cons]
      rw [List.map_cons, List.getLastD_cons] at hs
      rw [hs]
      exact hv
  · rintro ⟨he, rfl⟩
    have p := edgePath ((w.map outgoing).getLastD 0) w he
    rw [lastIdem] at p
    exact ⟨_, p⟩

/-- Among positive-weight even edge sets on k blocks the minimum is 5.
This gives the girth, since an even set is a disjoint union of cycles
in a cubic graph. -/
theorem girthFive (k : Nat) (hk : 5 ≤ k) :
    (∀ w : List Cell, w.length = k → EvenSet w →
      0 < (w.map weight).sum → 5 ≤ (w.map weight).sum) ∧
    ∃ w : List Cell, w.length = k ∧ EvenSet w ∧ (w.map weight).sum = 5 := by
  constructor
  · intro w hlen he hpos
    exact girthLower (by omega) ((closedCycles w _).mpr ⟨he, rfl⟩) hpos
  · obtain ⟨w, hlen, h⟩ := pentagon k hk
    exact ⟨w, hlen, (closedCycles w 5).mp h⟩

end GoldGeom
