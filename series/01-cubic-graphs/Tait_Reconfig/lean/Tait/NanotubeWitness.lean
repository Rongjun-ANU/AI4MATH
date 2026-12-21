import Tait.Nanotube

/-! Explicit pairs of closed colourings and their branching costs. -/

namespace Tait.Nanotube

abbrev EdgePair := Color × Color
abbrev PairedWord := List EdgePair

def firstWord (v : PairedWord) : Word := v.map Prod.fst
def secondWord (v : PairedWord) : Word := v.map Prod.snd

/-- The last field counts changed edge ends. For a closed tube every changed
edge contributes twice. All four counts are accumulated before reduction. -/
structure PairCounts where
  positiveA : Nat
  positiveB : Nat
  branches : Nat
  changedEnds : Nat
  deriving DecidableEq, Repr

def PairCounts.plus (a b : PairCounts) : PairCounts :=
  ⟨a.positiveA + b.positiveA, a.positiveB + b.positiveB, a.branches + b.branches,
   a.changedEnds + b.changedEnds⟩

def residueOf (n : Nat) : Residue := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

theorem residueOf_add (a b : Nat) : residueOf (a + b) = residueOf a + residueOf b := by
  apply Fin.ext
  exact Nat.add_mod _ _ _

/-- The spoke, incoming edge and outgoing edge give all three incident colors
in both colourings. A branch has three changed incidences. -/
def vertexCounts (reverse : Bool) (spoke incoming outgoing : EdgePair) : PairCounts :=
  let ends := (spoke.1 != spoke.2).toNat + (incoming.1 != incoming.2).toNat +
    (outgoing.1 != outgoing.2).toNat
  ⟨(positive spoke.1 incoming.1 outgoing.1 != reverse).toNat,
   (positive spoke.2 incoming.2 outgoing.2 != reverse).toNat,
   (ends == 3).toNat, ends⟩

abbrev Port := EdgePair × Bool

/-- Walk around one pair of rings. Both edge colors at the next position are
forced by cubic propriety, independently in the two colourings. -/
def runRing : List Port → EdgePair → Option (EdgePair × PairCounts)
  | [], i => some (i, ⟨0, 0, 0, 0⟩)
  | (spoke, reverse) :: tail, i => do
    let a ← third spoke.1 i.1
    let b ← third spoke.2 i.2
    let j := (a, b)
    let (last, rest) ← runRing tail j
    pure (last, (vertexCounts reverse spoke i j).plus rest)

def polePorts (north : Bool) (v : PairedWord) : List Port := v.map fun s => (s, north)

def pairOrient (forward : Bool) : PairedWord → PairedWord
  | [] => []
  | a :: tail => a :: (if forward then tail else tail.reverse)

def pairRotate : PairedWord → PairedWord
  | [] => []
  | a :: tail => tail ++ [a]

/-- Two vertices per step, in the same order and rotations as the labelled
transfer. Unequal cut widths have no belt port list. -/
def weave (forward : Bool) : PairedWord → PairedWord → Option (List Port)
  | [], [] => some []
  | u :: us, v :: vs => (weave forward us vs).map fun tail =>
      (u, !forward) :: (v, forward) :: tail
  | _, _ => none

def beltPorts (forward : Bool) (u v : PairedWord) : Option (List Port) :=
  weave forward (pairOrient forward u) (pairRotate (pairOrient forward v))

structure PairedPole (north : Bool) (v : PairedWord) (x : PairCounts) : Prop where
  walk : ∃ seed, runRing (polePorts north v) seed = some (seed, x)
  first : PoleFilling north (firstWord v) (residueOf x.positiveA)
  second : PoleFilling north (secondWord v) (residueOf x.positiveB)

structure PairedBelt (forward : Bool) (u v : PairedWord) (x : PairCounts) : Prop where
  walk : ∃ seed, ((beltPorts forward u v).bind fun p => runRing p seed) = some (seed, x)
  first : BeltFilling forward (firstWord u) (firstWord v) (residueOf x.positiveA)
  second : BeltFilling forward (secondWord u) (secondWord v) (residueOf x.positiveB)

private def hasMove (forward : Bool) (u v : Word) (r : Residue) : Bool :=
  (predecessors forward v).any fun m => decide (m = ⟨u, r⟩)

private theorem hasMove_spec (forward : Bool) (u v : Word) (r : Residue) :
    hasMove forward u v r = true ↔ BeltFilling forward u v r := by
  simp [hasMove, ← predecessors_spec forward v ⟨u, r⟩]

private def poleCert (north : Bool) (v : PairedWord) (seed : EdgePair) (x : PairCounts) : Bool :=
  decide (runRing (polePorts north v) seed = some (seed, x)) &&
  (poleOffsets north (firstWord v)).contains (residueOf x.positiveA) &&
  (poleOffsets north (secondWord v)).contains (residueOf x.positiveB)

private theorem checkedPole {n : Bool} {v : PairedWord} (seed : EdgePair) {x : PairCounts}
    (h : poleCert n v seed x = true) : PairedPole n v x := by
  simp only [poleCert, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  exact ⟨⟨seed, h.1.1⟩, (poleOffsets_spec _ _ _).mp h.1.2, (poleOffsets_spec _ _ _).mp h.2⟩

private def beltCert (f : Bool) (u v : PairedWord) (seed : EdgePair) (x : PairCounts) : Bool :=
  decide (((beltPorts f u v).bind fun p => runRing p seed) = some (seed, x)) &&
  hasMove f (firstWord u) (firstWord v) (residueOf x.positiveA) &&
  hasMove f (secondWord u) (secondWord v) (residueOf x.positiveB)

private theorem checkedBelt {f : Bool} {u v : PairedWord} (seed : EdgePair) {x : PairCounts}
    (h : beltCert f u v seed x = true) : PairedBelt f u v x := by
  simp only [beltCert, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨seed, h.1.1⟩, (hasMove_spec _ _ _ _).mp h.1.2, (hasMove_spec _ _ _ _).mp h.2⟩

/-- The same pair of labelled cuts must occur on both sides of each seam. -/
inductive PairedCap (w : Nat) : Nat → PairedWord → PairCounts → Prop
  | north {v x} (width : v.length = w) (pole : PairedPole true v x) : PairedCap w 0 v x
  | belt {L u v x d} (cap : PairedCap w L u x) (strip : PairedBelt (L % 2 == 0) u v d) :
      PairedCap w (L + 1) v (x.plus d)

theorem PairedCap.projections {w L : Nat} {v : PairedWord} {x : PairCounts}
    (h : PairedCap w L v x) :
    CapFilling w L (firstWord v) (residueOf x.positiveA) ∧
    CapFilling w L (secondWord v) (residueOf x.positiveB) := by
  induction h with
  | north hw p =>
    exact ⟨.pole (by simpa [firstWord] using hw) p.first,
           .pole (by simpa [secondWord] using hw) p.second⟩
  | belt _ b ih =>
    simp only [PairCounts.plus, residueOf_add]
    exact ⟨.belt ih.1 b.first, .belt ih.2 b.second⟩

def PairedTube (w L : Nat) (s t : Sector) (total : PairCounts) : Prop :=
  ∃ v x d, s.accepts (firstWord v) = true ∧ t.accepts (secondWord v) = true ∧
    PairedCap w L v x ∧ PairedPole false v d ∧ x.plus d = total

theorem PairedTube.projections {w L : Nat} {s t : Sector} {x : PairCounts}
    (h : PairedTube w L s t x) :
    ClosedFilling w L s (residueOf x.positiveA) ∧
    ClosedFilling w L t (residueOf x.positiveB) := by
  obtain ⟨v, c, d, hs, ht, cap, south, rfl⟩ := h
  exact ⟨⟨_, _, _, hs, cap.projections.1, south.first, (residueOf_add _ _).symm⟩,
         ⟨_, _, _, ht, cap.projections.2, south.second, (residueOf_add _ _).symm⟩⟩

def repeatCounts (x a b : PairCounts) (n : Nat) : PairCounts :=
  ⟨x.positiveA + (a.positiveA + b.positiveA) * n,
   x.positiveB + (a.positiveB + b.positiveB) * n,
   x.branches + (a.branches + b.branches) * n,
   x.changedEnds + (a.changedEnds + b.changedEnds) * n⟩

private theorem repeatCounts_zero (x a b : PairCounts) : repeatCounts x a b 0 = x := by
  cases x; simp [repeatCounts]

private theorem repeatCounts_succ (x a b : PairCounts) (n : Nat) :
    repeatCounts x a b (n + 1) = ((repeatCounts x a b n).plus a).plus b := by
  simp only [repeatCounts, PairCounts.plus, Nat.mul_succ, PairCounts.mk.injEq]
  omega

/-- Insert the same two belts any number of times. Both boundary words and
the orientation agree at every repeated seam. -/
theorem repeatPair {w L : Nat} {u v : PairedWord} {x a b : PairCounts}
    (cap : PairedCap w L u x) (one : PairedBelt (L % 2 == 0) u v a)
    (two : PairedBelt ((L + 1) % 2 == 0) v u b) (n : Nat) :
    PairedCap w (L + 2*n) u (repeatCounts x a b n) := by
  induction n with
  | zero => rwa [repeatCounts_zero]
  | succ n ih =>
    have h1 : PairedBelt ((L + 2*n) % 2 == 0) u v a := by
      rwa [show (L + 2*n) % 2 = L % 2 by omega]
    have h2 : PairedBelt ((L + 2*n + 1) % 2 == 0) v u b := by
      rwa [show (L + 2*n + 1) % 2 = (L+1) % 2 by omega]
    rw [show L+2*(n+1) = L+2*n+1+1 by omega, repeatCounts_succ]
    exact .belt (.belt ih h1) h2


section ConcretePieces
open Color

private def evenM : PairedWord :=
  [(red, blue), (blue, blue), (green, blue), (red, blue), (blue, blue), (green, blue)]

private def evenA : PairedWord :=
  [(blue, blue), (red, blue), (green, blue), (blue, blue), (red, blue), (green, blue)]

private def oddNorth : PairedWord :=
  [(red, red), (red, red), (green, red), (blue, blue), (blue, blue), (green, red)]

private def oddA : PairedWord :=
  [(red, red), (red, red), (green, red), (green, red), (blue, blue), (blue, blue)]

private def oddM : PairedWord :=
  [(red, red), (green, red), (green, red), (red, red), (blue, blue), (blue, blue)]

private def fiveNorth : PairedWord :=
  [(red, green), (red, blue), (blue, red), (green, red), (red, red)]

private def fiveFirst : PairedWord :=
  [(red, blue), (red, red), (green, green), (red, red), (blue, red)]

private def fiveSecond : PairedWord :=
  [(red, red), (red, red), (blue, blue), (red, red), (green, green)]

private def fiveV : PairedWord :=
  [(red, red), (red, red), (red, red), (green, green), (blue, blue)]

private def fiveX : PairedWord :=
  [(red, red), (red, red), (red, red), (blue, blue), (green, green)]

private theorem evenNorthPole : PairedPole true evenM ⟨6, 3, 2, 12⟩ :=
  checkedPole (blue, red) (by decide +kernel)

private theorem evenSouth : PairedPole false evenA ⟨6, 3, 2, 12⟩ :=
  checkedPole (red, red) (by decide +kernel)

private theorem oddNorthPole : PairedPole true oddNorth ⟨3, 3, 0, 8⟩ :=
  checkedPole (blue, blue) (by decide +kernel)

private theorem oddSouth : PairedPole false oddM ⟨3, 3, 0, 4⟩ :=
  checkedPole (green, green) (by decide +kernel)

private theorem fiveNorthPole : PairedPole true fiveNorth ⟨4, 1, 2, 12⟩ :=
  checkedPole (green, blue) (by decide +kernel)

private theorem fiveSouthV : PairedPole false fiveV ⟨4, 4, 0, 0⟩ :=
  checkedPole (green, green) (by decide +kernel)

private theorem fiveSouthX : PairedPole false fiveX ⟨1, 1, 0, 0⟩ :=
  checkedPole (blue, blue) (by decide +kernel)

private theorem evenForward : PairedBelt true evenM evenA ⟨8, 0, 0, 16⟩ :=
  checkedBelt (green, green) (by decide +kernel)

private theorem evenReverse : PairedBelt false evenA evenM ⟨4, 12, 0, 16⟩ :=
  checkedBelt (green, green) (by decide +kernel)

private theorem oddInitial : PairedBelt true oddNorth oddA ⟨8, 8, 0, 16⟩ :=
  checkedBelt (green, green) (by decide +kernel)

private theorem oddReverse : PairedBelt false oddA oddM ⟨4, 8, 0, 8⟩ :=
  checkedBelt (blue, blue) (by decide +kernel)

private theorem oddForward : PairedBelt true oddM oddA ⟨8, 4, 0, 8⟩ :=
  checkedBelt (blue, blue) (by decide +kernel)

private theorem fiveInitial : PairedBelt true fiveNorth fiveFirst ⟨7, 3, 2, 18⟩ :=
  checkedBelt (green, red) (by decide +kernel)

private theorem fiveNext : PairedBelt false fiveFirst fiveSecond ⟨4, 5, 0, 6⟩ :=
  checkedBelt (green, green) (by decide +kernel)

private theorem fiveLast : PairedBelt true fiveSecond fiveV ⟨7, 7, 0, 0⟩ :=
  checkedBelt (green, green) (by decide +kernel)

private theorem fiveReverse : PairedBelt false fiveV fiveX ⟨2, 2, 0, 0⟩ :=
  checkedBelt (green, green) (by decide +kernel)

private theorem fiveForward : PairedBelt true fiveX fiveV ⟨8, 8, 0, 0⟩ :=
  checkedBelt (green, green) (by decide +kernel)

private theorem evenCap : PairedCap 6 1 evenA ⟨14, 3, 2, 28⟩ :=
  PairedCap.belt (.north (w := 6) rfl evenNorthPole) evenForward

private theorem oddCap : PairedCap 6 2 oddM ⟨15, 19, 0, 32⟩ :=
  PairedCap.belt (.belt (.north (w := 6) rfl oddNorthPole) oddInitial) oddReverse

/-- The fixed three-belt cap has four branches and 36 changed edge ends.
The two terminal words coincide, including all five boundary colors. -/
private theorem fiveCap : PairedCap 5 3 fiveV ⟨22, 16, 4, 36⟩ :=
  PairedCap.belt (.belt (.belt (.north (w := 5) rfl fiveNorthPole) fiveInitial)
    fiveNext) fiveLast

end ConcretePieces

/-- Sixfold doubly capped witness at k = 2 + 2n. All four branch vertices
belong to the two polar hexagons. -/
theorem sixfold_even_pair (n : Nat) :
    PairedTube 6 (1 + 2*n) .balanced .monochromatic
      ⟨20 + 12*n, 6 + 12*n, 4, 40 + 32*n⟩ := by
  have cap := repeatPair evenCap evenReverse evenForward n
  refine ⟨evenA, _, _, by decide +kernel, by decide +kernel, cap, evenSouth, ?_⟩
  simp only [repeatCounts, PairCounts.plus, PairCounts.mk.injEq]
  omega

/-- Sixfold doubly capped witness at k = 3 + 2n. Both the balanced and the
(4,2,0) colouring have residue 2, with zero branches between them. -/
theorem sixfold_odd_pair (n : Nat) :
    PairedTube 6 (2 + 2*n) .balanced .twoColors
      ⟨18 + 12*n, 22 + 12*n, 0, 36 + 16*n⟩ := by
  have cap := repeatPair oddCap oddForward oddReverse n
  refine ⟨oddM, _, _, by decide +kernel, by decide +kernel, cap, oddSouth, ?_⟩
  simp only [repeatCounts, PairCounts.plus, PairCounts.mk.injEq]
  omega

/-- Closing at the common word (1,1,1,2,3) gives the fivefold even-index
bridge at k = 4 + 2n. All changes occur in the fixed initial cap. -/
theorem fivefold_even_pair (n : Nat) :
    PairedTube 5 (3 + 2*n) .all .all ⟨26 + 10*n, 20 + 10*n, 4, 36⟩ := by
  have cap := repeatPair fiveCap fiveReverse fiveForward n
  refine ⟨fiveV, _, _, rfl, rfl, cap, fiveSouthV, ?_⟩
  simp only [repeatCounts, PairCounts.plus, PairCounts.mk.injEq]
  omega

/-- One final common belt closes at the word (1,1,1,3,2), giving the
fivefold odd-index bridge at k = 5 + 2n. -/
theorem fivefold_odd_pair (n : Nat) :
    PairedTube 5 (4 + 2*n) .all .all ⟨25 + 10*n, 19 + 10*n, 4, 36⟩ := by
  have cap := repeatPair fiveCap fiveReverse fiveForward n
  have tail : PairedBelt ((3 + 2*n) % 2 == 0) fiveV fiveX ⟨2, 2, 0, 0⟩ := by
    rw [show (3 + 2*n) % 2 = 1 by omega]
    exact fiveReverse
  rw [show 4 + 2*n = (3 + 2*n) + 1 by omega]
  refine ⟨fiveX, _, _, rfl, rfl, .belt cap tail, fiveSouthX, ?_⟩
  simp only [repeatCounts, PairCounts.plus, PairCounts.mk.injEq]
  omega

/-- Existence of simultaneous closed fillings, with a common edge pairing,
a prescribed branching count and the two indicated Vigneron residues. -/
def TransitionWitness (w k : Nat) (s t : Sector) (branches : Nat) (a b : Residue) : Prop :=
  ∃ x, PairedTube w (k - 1) s t x ∧ x.branches = branches ∧
    residueOf x.positiveA = a ∧ residueOf x.positiveB = b

theorem sixfold_even_bridge (k : Nat) (hk : 2 ≤ k) (even : k % 2 = 0) :
    TransitionWitness 6 k .balanced .monochromatic 4 0 2 := by
  let n := (k - 2) / 2
  have len : k - 1 = 1 + 2*n := by dsimp [n]; omega
  unfold TransitionWitness
  rw [len]
  refine ⟨_, sixfold_even_pair n, rfl, ?_, ?_⟩
  · apply Fin.ext
    change (20 + 12*n) % 4 = 0
    omega
  · apply Fin.ext
    change (6 + 12*n) % 4 = 2
    omega

theorem sixfold_odd_bridge (k : Nat) (hk : 3 ≤ k) (odd : k % 2 = 1) :
    TransitionWitness 6 k .balanced .twoColors 0 2 2 := by
  let n := (k - 3) / 2
  have len : k - 1 = 2 + 2*n := by dsimp [n]; omega
  unfold TransitionWitness
  rw [len]
  refine ⟨_, sixfold_odd_pair n, rfl, ?_, ?_⟩
  · apply Fin.ext
    change (18 + 12*n) % 4 = 2
    omega
  · apply Fin.ext
    change (22 + 12*n) % 4 = 2
    omega

/-- For every fivefold k ≥ 4 there is a pair of distinct residues joined
by a four-branch change. The changed incidences give exactly 18 edges. -/
theorem fivefold_eighteen_edge_bridge (k : Nat) (hk : 4 ≤ k) :
    ∃ x, PairedTube 5 (k - 1) .all .all x ∧ x.branches = 4 ∧ x.changedEnds = 2 * 18 ∧
      residueOf x.positiveA ≠ residueOf x.positiveB := by
  by_cases even : k % 2 = 0
  · let n := (k - 4) / 2
    rw [show k - 1 = 3 + 2*n by dsimp [n]; omega]
    refine ⟨_, fivefold_even_pair n, rfl, rfl, ?_⟩
    intro he
    have hh := congrArg Fin.val he
    change (26 + 10*n) % 4 = (20 + 10*n) % 4 at hh
    omega
  · let n := (k - 5) / 2
    rw [show k - 1 = 4 + 2*n by dsimp [n]; omega]
    refine ⟨_, fivefold_odd_pair n, rfl, rfl, ?_⟩
    intro he
    have hh := congrArg Fin.val he
    change (25 + 10*n) % 4 = (19 + 10*n) % 4 at hh
    omega

end Tait.Nanotube
