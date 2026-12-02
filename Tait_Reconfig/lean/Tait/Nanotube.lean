import Std

/-! The labelled cut-word transfer for the fivefold and sixfold zigzag tubes.
A tube of index k has two poles and k - 1 intervening cycle belts. -/

namespace Tait.Nanotube

inductive Color where
  | red | green | blue
  deriving DecidableEq, Repr, BEq

abbrev Word := List Color
abbrev Residue := Fin 4

def colors : List Color := [.red, .green, .blue]

@[simp] theorem mem_colors (c : Color) : c ∈ colors := by cases c <;> simp [colors]

/-- The forced third edge color of a proper cubic vertex. -/
def third : Color → Color → Option Color
  | .red, .green | .green, .red => some .blue
  | .green, .blue | .blue, .green => some .red
  | .blue, .red | .red, .blue => some .green
  | _, _ => none

theorem third_eq_some_iff (i j k : Color) :
    third i j = some k ↔ i ≠ j ∧ j ≠ k ∧ k ≠ i := by
  cases i <;> cases j <;> cases k <;> decide

/-- Positive cyclic order for (spoke, incoming ring edge, outgoing ring edge). -/
def positive : Color → Color → Color → Bool
  | .red, .green, .blue | .green, .blue, .red | .blue, .red, .green => true
  | _, _, _ => false

def contribution (reversed : Bool) (spoke incoming outgoing : Color) : Residue :=
  if positive spoke incoming outgoing != reversed then 1 else 0

/-- A path around a pole from the first incoming color, with the residues
added vertex by vertex. The north and south pole use opposite rotations. -/
def polePath (north : Bool) : Word → Color → Option (Color × Residue)
  | [], i => some (i, 0)
  | spoke :: rest, i => do
    let j ← third spoke i
    let (last, r) ← polePath north rest j
    pure (last, contribution north spoke i j + r)

def poleOffsets (north : Bool) (v : Word) : List Residue :=
  colors.filterMap fun first => do
    let (last, r) ← polePath north v first
    if last = first then some r else none

/-- Traversing the negative phase reflects the cut about position zero. -/
def orient (forward : Bool) : Word → Word
  | [] => []
  | a :: rest => a :: (if forward then rest else rest.reverse)

@[simp] theorem orient_twice (forward : Bool) (v : Word) :
    orient forward (orient forward v) = v := by
  cases v <;> cases forward <;> simp [orient]

@[simp] theorem orient_length (forward : Bool) (v : Word) :
    (orient forward v).length = v.length := by
  cases v <;> cases forward <;> simp [orient]

/-- Lower positions are visited one position ahead of the upper ones. -/
def rotate : Word → Word
  | [] => []
  | a :: rest => rest ++ [a]

@[simp] theorem rotate_length (v : Word) : (rotate v).length = v.length := by
  cases v <;> simp [rotate]

structure Trace where
  last : Color
  upper : Word
  residue : Residue
  deriving DecidableEq, Repr

/-- Starting at an upper vertex, choose the ring edge between this upper
vertex and the next lower vertex. Its colors and the incoming edge uniquely
determine the upper spoke. The fixed lower spoke forces the next ring edge. -/
def beltPaths (forward : Bool) : Word → Color → List Trace
  | [], i => [⟨i, [], 0⟩]
  | lower :: rest, i =>
    colors.flatMap fun j =>
      match third i j, third lower j with
      | some upper, some k =>
        (beltPaths forward rest k).map fun t =>
          ⟨t.last, upper :: t.upper,
           contribution (!forward) upper i j + contribution forward lower j k + t.residue⟩
      | _, _ => []

structure Move where
  upper : Word
  offset : Residue
  deriving DecidableEq, Repr

/-- Every predecessor is produced by a closed locally proper cycle walk.
The first upper vertex is at cut index zero. -/
def predecessors (forward : Bool) (lower : Word) : List Move :=
  colors.flatMap fun first =>
    (beltPaths forward (rotate (orient forward lower)) first).filterMap fun t =>
      if t.last = first then some ⟨orient forward t.upper, t.residue⟩ else none

/-- The four fields record existence for residue 0, 1, 2 and 3. -/
structure Mask where
  r0 : Bool
  r1 : Bool
  r2 : Bool
  r3 : Bool
  deriving DecidableEq, Repr, BEq

namespace Mask

def zero : Mask := ⟨false, false, false, false⟩
def singleZero : Mask := ⟨true, false, false, false⟩
def oneValue (f : Residue → Bool) : Mask := ⟨f 0, f 1, f 2, f 3⟩
def has (m : Mask) (r : Residue) : Bool :=
  match r.val with
  | 0 => m.r0
  | 1 => m.r1
  | 2 => m.r2
  | _ => m.r3

@[simp] theorem has_oneValue (f : Residue → Bool) (r : Residue) :
    (oneValue f).has r = f r := by
  rcases r with ⟨n, hn⟩
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 => omega

def union (a b : Mask) : Mask :=
  ⟨a.r0 || b.r0, a.r1 || b.r1, a.r2 || b.r2, a.r3 || b.r3⟩

@[simp] theorem has_union (a b : Mask) (r : Residue) :
    (a.union b).has r = (a.has r || b.has r) := by
  rcases r with ⟨n, hn⟩
  match n with
  | 0 | 1 | 2 | n + 3 => rfl

@[simp] theorem has_zero (r : Residue) : zero.has r = false := by
  rcases r with ⟨n, hn⟩
  match n with
  | 0 | 1 | 2 | n + 3 => rfl

def shift (m : Mask) (d : Residue) : Mask :=
  oneValue fun r => m.has (r - d)

def gather {α : Type} (xs : List α) (f : α → Mask) : Mask :=
  xs.foldr (fun x acc => (f x).union acc) zero

theorem has_gather {α : Type} (xs : List α) (f : α → Mask) (r : Residue) :
    (gather xs f).has r = true ↔ ∃ x ∈ xs, (f x).has r = true := by
  induction xs with
  | nil => simp [gather]
  | cons a xs ih => simp [gather] at ih ⊢; grind

def offsets (ds : List Residue) : Mask := oneValue fun r => ds.contains r

@[simp] theorem has_offsets (ds : List Residue) (r : Residue) :
    (offsets ds).has r = true ↔ r ∈ ds := by simp [offsets]

end Mask

/-- A labelled state is indexed by the actual ternary cut word. -/
inductive Table where
  | leaf (entry : Mask)
  | node (red green blue : Table)
  deriving DecidableEq, Repr, BEq

namespace Table

def build : Nat → (Word → Mask) → Table
  | 0, f => .leaf (f [])
  | n + 1, f => .node
    (build n fun w => f (.red :: w))
    (build n fun w => f (.green :: w))
    (build n fun w => f (.blue :: w))

def get : Table → Word → Mask
  | .leaf x, [] => x
  | .node a _ _, .red :: s => a.get s
  | .node _ b _, .green :: s => b.get s
  | .node _ _ c, .blue :: s => c.get s
  | _, _ => Mask.zero

theorem get_build (v : Word) (f : Word → Mask) :
    (build v.length f).get v = f v := by
  induction v generalizing f with
  | nil => rfl
  | cons c cs ih => cases c <;> apply ih

theorem get_build_width {v : Word} {w : Nat} (hv : v.length = w) (f : Word → Mask) :
    (build w f).get v = f v := by subst w; exact get_build v f

end Table

structure CapState where
  forward : Bool
  table : Table
  deriving DecidableEq, Repr, BEq

def initial (w : Nat) : CapState :=
  ⟨true, Table.build w fun v => Mask.offsets (poleOffsets true v)⟩

def step (w : Nat) (s : CapState) : CapState :=
  ⟨!s.forward, Table.build w fun v =>
    Mask.gather (predecessors s.forward v) fun m => (s.table.get m.upper).shift m.offset⟩

/-- One north pole followed by L alternating zigzag belts. -/
def state (w : Nat) : Nat → CapState
  | 0 => initial w
  | L + 1 => step w (state w L)

def words : Nat → List Word
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [.red :: w, .green :: w, .blue :: w]

theorem mem_words (w : Nat) (v : Word) : v ∈ words w ↔ v.length = w := by
  induction w generalizing v with
  | zero => cases v <;> simp [words]
  | succ n ih =>
    cases v with
    | nil => simp [words]
    | cons c cs =>
      cases c <;> simp [words, List.mem_flatMap, ih] <;> grind

/-- The sectors impose their stated colour multiplicities on the sixfold cut.
The fivefold output is evaluated on every word. -/
inductive Sector where
  | all | monochromatic | twoColors | balanced
  deriving DecidableEq, Repr, BEq

def Sector.accepts (s : Sector) (v : Word) : Bool :=
  match s with
  | .all => true
  | .monochromatic => colors.any fun c => v.count c == 6
  | .twoColors => (colors.any fun c => v.count c == 4) && (colors.any fun c => v.count c == 2)
  | .balanced => colors.all fun c => v.count c == 2

def close (w : Nat) (s : Sector) (cap : CapState) : Mask :=
  Mask.gather (words w) fun v =>
    if s.accepts v then
      Mask.gather (poleOffsets false v) fun d => (cap.table.get v).shift d
    else Mask.zero

def closed (w L : Nat) (s : Sector) : Mask := close w s (state w L)

/-- Equal full labelled states with the same next orientation have identical
extensions by any prescribed number of additional belts. -/
theorem state_repeat {w a b : Nat} (h : state w a = state w b) (n : Nat) :
    state w (a + n) = state w (b + n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact congrArg (step w) ih

/-- Independent local filling predicates. The intermediate edge colors are
witnesses at each constructor and each vertex has three different colors. -/
inductive PoleWalk (north : Bool) : Word → Color → Color → Residue → Prop
  | nil (i : Color) : PoleWalk north [] i i 0
  | cons {lower : Word} {spoke i j last : Color} {r : Residue}
      (proper : spoke ≠ i ∧ i ≠ j ∧ j ≠ spoke)
      (rest : PoleWalk north lower j last r) :
      PoleWalk north (spoke :: lower) i last (contribution north spoke i j + r)

theorem polePath_spec (north : Bool) (v : Word) (i last : Color) (r : Residue) :
    polePath north v i = some (last, r) ↔ PoleWalk north v i last r := by
  induction v generalizing i last r with
  | nil =>
    constructor
    · intro h
      simp [polePath] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .nil _
    · intro h
      cases h
      rfl
  | cons c v ih =>
    constructor
    · intro h
      cases hj : third c i with
      | none => simp [polePath, hj] at h
      | some j =>
        cases hrest : polePath north v j with
        | none => simp [polePath, hj, hrest] at h
        | some output =>
          obtain ⟨last', r'⟩ := output
          simp [polePath, hj, hrest] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .cons ((third_eq_some_iff _ _ _).mp hj) ((ih _ _ _).mp hrest)
    · intro h
      cases h with
      | cons proper rest =>
        rw [← (ih _ _ _)] at rest
        simp [polePath, (third_eq_some_iff _ _ _).mpr proper, rest]

def PoleFilling (north : Bool) (v : Word) (r : Residue) : Prop :=
  ∃ first, PoleWalk north v first first r

theorem poleOffsets_spec (north : Bool) (v : Word) (r : Residue) :
    r ∈ poleOffsets north v ↔ PoleFilling north v r := by
  simp only [poleOffsets, List.mem_filterMap, mem_colors, true_and, PoleFilling]
  apply exists_congr
  intro first
  rw [← polePath_spec]
  cases hx : polePath north v first with
  | none => simp
  | some out =>
    obtain ⟨last, a⟩ := out
    by_cases he : last = first <;> simp [he]

/-- One upper and one lower cubic vertex alternate. The common middle color
and the next incoming color describe their two ring edges. -/
inductive BeltWalk (forward : Bool) : Word → Color → Color → Word → Residue → Prop
  | nil (i : Color) : BeltWalk forward [] i i [] 0
  | cons {rest up : Word} {lower upper i j k last : Color} {r : Residue}
      (upperProper : i ≠ j ∧ j ≠ upper ∧ upper ≠ i)
      (lowerProper : lower ≠ j ∧ j ≠ k ∧ k ≠ lower)
      (tail : BeltWalk forward rest k last up r) :
      BeltWalk forward (lower :: rest) i last (upper :: up)
        (contribution (!forward) upper i j + contribution forward lower j k + r)

theorem BeltWalk.length_eq {forward : Bool} {lower upper : Word} {i last : Color}
    {r : Residue} (h : BeltWalk forward lower i last upper r) : upper.length = lower.length := by
  induction h <;> simp_all

theorem beltPaths_spec (forward : Bool) (lower : Word) (i : Color) (t : Trace) :
    t ∈ beltPaths forward lower i ↔ BeltWalk forward lower i t.last t.upper t.residue := by
  induction lower generalizing i t with
  | nil =>
    obtain ⟨last, up, r⟩ := t
    constructor
    · simp only [beltPaths, List.mem_singleton]
      rintro ⟨⟩
      exact .nil _
    · intro h
      cases h
      simp [beltPaths]
  | cons c cs ih =>
    constructor
    · intro h
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
      cases hu : third i j with
      | none => simp [hu] at hj
      | some u =>
        cases hk : third c j with
        | none => simp [hu, hk] at hj
        | some k =>
          simp only [hu, hk, List.mem_map] at hj
          obtain ⟨tail, ht, rfl⟩ := hj
          exact .cons ((third_eq_some_iff _ _ _).mp hu)
            ((third_eq_some_iff _ _ _).mp hk) ((ih _ _).mp ht)
    · obtain ⟨last, upper, r⟩ := t
      intro h
      cases h with
      | @cons rest up u a i j k e rr properTop properBot tail =>
        apply List.mem_flatMap.mpr
        refine ⟨j, mem_colors _, ?_⟩
        simp only [(third_eq_some_iff _ _ _).mpr properTop,
          (third_eq_some_iff _ _ _).mpr properBot, List.mem_map]
        exact ⟨⟨_, _, _⟩, (ih _ _).mpr tail, rfl⟩

def BeltFilling (forward : Bool) (upper lower : Word) (r : Residue) : Prop :=
  ∃ first, BeltWalk forward (rotate (orient forward lower)) first first (orient forward upper) r

theorem BeltFilling.length_eq {forward : Bool} {upper lower : Word} {d : Residue}
    (h : BeltFilling forward upper lower d) : upper.length = lower.length := by
  obtain ⟨first, hw⟩ := h
  simpa using hw.length_eq

theorem predecessors_spec (forward : Bool) (lower : Word) (m : Move) :
    m ∈ predecessors forward lower ↔ BeltFilling forward m.upper lower m.offset := by
  obtain ⟨upper, d⟩ := m
  simp only [predecessors, List.mem_flatMap, List.mem_filterMap, mem_colors, true_and,
    BeltFilling]
  apply exists_congr
  intro first
  constructor
  · rintro ⟨⟨last, up, r⟩, ht, hm⟩
    by_cases he : last = first
    · subst last
      simp at hm
      obtain ⟨rfl, rfl⟩ := hm
      simpa using (beltPaths_spec _ _ _ _).mp ht
    · simp [he] at hm
  · intro h
    refine ⟨⟨first, orient forward upper, d⟩, (beltPaths_spec _ _ _ _).mpr h, ?_⟩
    simp

/-- A cap consists of a closed north pole, followed by exactly L locally
proper belts. The outer boundary is shared literally when two pieces glue. -/
inductive CapFilling (w : Nat) : Nat → Word → Residue → Prop
  | pole {v r} (width : v.length = w) (filling : PoleFilling true v r) : CapFilling w 0 v r
  | belt {L u v a d} (north : CapFilling w L u a)
      (strip : BeltFilling (L % 2 == 0) u v d) : CapFilling w (L + 1) v (a + d)

theorem CapFilling.width {w L : Nat} {v : Word} {r : Residue} (h : CapFilling w L v r) :
    v.length = w := by
  induction h with
  | pole width _ => exact width
  | belt _ strip ih => exact strip.length_eq.symm.trans ih

theorem state_forward (w L : Nat) : (state w L).forward = (L % 2 == 0) := by
  induction L with
  | zero => rfl
  | succ n ih =>
    change (!(state w n).forward) = _
    rw [ih]
    have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h with h | h <;> simp [h] <;> omega

private theorem sub_add_four : ∀ r d : Residue, r - d + d = r := by decide
private theorem add_sub_four : ∀ r d : Residue, r + d - d = r := by decide

/-- The transfer records precisely the sums of positive signs of the explicit
pole and belt walks, with no restriction on the internal cut words. -/
theorem state_spec (w L : Nat) (v : Word) (r : Residue) (hv : v.length = w) :
    ((state w L).table.get v).has r = true ↔ CapFilling w L v r := by
  induction L generalizing v r with
  | zero =>
    change ((Table.build w _).get v).has r = true ↔ _
    rw [← hv, Table.get_build, Mask.has_offsets, poleOffsets_spec]
    constructor
    · intro hp; exact .pole rfl hp
    · intro hp; cases hp; assumption
  | succ L ih =>
    change ((Table.build w _).get v).has r = true ↔ _
    rw [Table.get_build_width hv]
    rw [Mask.has_gather]
    constructor
    · rintro ⟨m, hm, got⟩
      have strip := (predecessors_spec _ _ _).mp hm
      rw [state_forward] at strip
      have hu := strip.length_eq.trans hv
      simp only [Mask.shift, Mask.has_oneValue] at got
      have north := (ih _ _ hu).mp got
      have all := CapFilling.belt north strip
      simpa only [sub_add_four] using all
    · intro h
      cases h with
      | @belt _ u _ a d north strip =>
        refine ⟨⟨u, d⟩, ?_, ?_⟩
        · apply (predecessors_spec _ _ _).mpr
          rw [state_forward]
          exact strip
        · simp only [Mask.shift, Mask.has_oneValue, add_sub_four]
          exact (ih _ _ north.width).mpr north

/-- A closed tube additionally carries a proper south-pole filling on the
same labelled last cut. L = k - 1 for the nanotube C_(2wk). -/
def ClosedFilling (w L : Nat) (s : Sector) (r : Residue) : Prop :=
  ∃ v a d, s.accepts v = true ∧ CapFilling w L v a ∧ PoleFilling false v d ∧ a + d = r

theorem closed_spec (w L : Nat) (s : Sector) (r : Residue) :
    (closed w L s).has r = true ↔ ClosedFilling w L s r := by
  unfold closed close
  rw [Mask.has_gather]
  constructor
  · rintro ⟨v, hv, yes⟩
    cases hs : s.accepts v with
    | false => simp [hs] at yes
    | true =>
      simp only [hs, ite_true, Mask.has_gather, Mask.shift, Mask.has_oneValue] at yes
      obtain ⟨d, hd, got⟩ := yes
      exact ⟨v, r - d, d, hs, (state_spec _ _ _ _ ((mem_words _ _).mp hv)).mp got,
        (poleOffsets_spec _ _ _).mp hd, sub_add_four _ _⟩
  · rintro ⟨v, a, d, hs, north, south, rfl⟩
    refine ⟨v, (mem_words _ _).mpr north.width, ?_⟩
    simp only [hs, ite_true, Mask.has_gather, Mask.shift, Mask.has_oneValue]
    refine ⟨d, (poleOffsets_spec _ _ _).mpr south, ?_⟩
    rw [add_sub_four]
    exact (state_spec _ _ _ _ north.width).mpr north

theorem state_twoCycle {w base : Nat} (cycle : state w (base + 2) = state w base) :
    ∀ n, state w (base + n) = state w (base + n % 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => calc
    state w (base + (n + 2)) = state w ((base + 2) + n) := by congr 1 <;> omega
    _ = state w (base + n) := state_repeat cycle n
    _ = state w (base + n % 2) := state_twoCycle cycle n
    _ = state w (base + (n + 2) % 2) := by congr 1 <;> omega

theorem state_after {w base L : Nat} (cycle : state w (base + 2) = state w base)
    (hL : base ≤ L) : state w L = state w (base + (L - base) % 2) := by
  have h := state_twoCycle cycle (L - base)
  rwa [show base + (L - base) = L by omega] at h

def evenMask : Mask := ⟨true, false, true, false⟩
def oddMask : Mask := ⟨false, true, false, true⟩
def zeroOnly : Mask := ⟨true, false, false, false⟩
def twoOnly : Mask := ⟨false, false, true, false⟩

/-- Closed sixfold residues at an even or odd tube index k. -/
def sixExpected (evenK : Bool) : Sector → Mask
  | .all => if evenK then evenMask else twoOnly
  | .balanced => if evenK then zeroOnly else twoOnly
  | .monochromatic | .twoColors => twoOnly

/-- For a fivefold cut, all three multiplicities are odd, namely 3,1,1. -/
def fiveAdmissible (v : Word) : Bool :=
  (colors.any fun c => v.count c == 3) && (colors.filter fun c => v.count c == 1).length == 2

def Mask.isParityPair (m : Mask) : Bool := decide (m = evenMask ∨ m = oddMask)

def Mask.isSingleton (m : Mask) : Bool :=
  (m.r0.toNat + m.r1.toNat + m.r2.toNat + m.r3.toNat) == 1

def wordTest (w : Nat) (accept : Word → Bool) (test : Mask → Bool) (cap : CapState) : Bool :=
  (words w).all fun v => !(accept v) || test (cap.table.get v)

theorem wordTest_spec {w : Nat} {accept : Word → Bool} {test : Mask → Bool}
    {cap : CapState} (h : wordTest w accept test cap = true) (v : Word)
    (width : v.length = w) (hv : accept v = true) : test (cap.table.get v) = true := by
  have hh := List.all_eq_true.mp h v ((mem_words _ _).mpr width)
  simpa [hv] using hh

theorem Mask.singleton_spec (m : Mask) (h : m.isSingleton = true) :
    ∃ r : Residue, ∀ a : Residue, m.has a = true ↔ a = r := by
  obtain ⟨b0, b1, b2, b3⟩ := m
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    first | contradiction | (first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ |
                                    exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩)


/-! The following tables are finite calculation certificates. The low four bits
give the 0,1,2,3 residue mask of the first lexicographic word, followed
by the bits of the next word. Each initial value and each belt application
is checked by reduction in the Lean kernel. -/

private def unpackTable : Nat → Nat → Table
  | 0, data => .leaf ⟨data.testBit 0, data.testBit 1, data.testBit 2, data.testBit 3⟩
  | w + 1, data =>
    let stride := 4 * 3 ^ w
    .node (unpackTable w data) (unpackTable w (data >>> stride))
      (unpackTable w (data >>> (2 * stride)))

private def cut5_0 : CapState :=
  ⟨true, unpackTable 5
    0x1020000000100000200000000000000000001000100000001000000000200020000000000020002000000000000000000020002000000020002000100010000000100010000000000000000000100010000000000010001000000000200000002000200000000000000000001000002000000010200000⟩

private def cut5_1 : CapState :=
  ⟨false, unpackTable 5
    0x8010001000800080100000008000100000008010800080008010800000100010001000008010001000800000001080100010001000008010001000800080100000800080008010800000001000800080100000800080008000001080100010001080100000008000100000008010001000800080100000⟩

private def cut5_2 : CapState :=
  ⟨true, unpackTable 5
    0x408000a000400050800000005000a000000040a04000500040a050000080008000a00000508000800050000000a050a00080008000005080008000400040a000004000400050a050000000a000400040a0000050004000400000a0508000a0008050800000005000a000000040a0008000500040800000⟩

private def cut5_3 : CapState :=
  ⟨false, unpackTable 5
    0xa050005000a000a050000000a00050000000a050a000a000a050a0000050005000500000a050005000a000000050a050005000500000a050005000a000a0500000a000a000a050a00000005000a000a0500000a000a000a0000050a05000500050a050000000a00050000000a050005000a000a0500000⟩

private def cut5_4 : CapState :=
  ⟨true, unpackTable 5
    0x50a000a000500050a00000005000a000000050a05000500050a0500000a000a000a0000050a000a00050000000a050a000a000a0000050a000a000500050a000005000500050a050000000a000500050a0000050005000500000a050a000a000a050a00000005000a000000050a000a000500050a00000⟩

private def cut6_0 : CapState :=
  ⟨true, unpackTable 6
    0x800080008000800000000000800000000000800080000000000080000000000000008000800000008000000000000000000000000000800000008000800000000000000000004000000000000000800000000000000000000000000000000000000010000000800000000000800080000000000000000000800080000000000080008000000000000000000000000000000000000000000000001000000080000000800080000000000000000000800080000000800080008000000080008000000000000000000080008000000080000000400000000000000000000000000000000000000000000000800080000000000080008000000000000000000080008000000000008000000040000000000000000000000000000000000000008000000000000000100000000000000000008000800000008000000000000000000000000000800000008000800000000000000080000000000080008000000000008000000000008000800080008⟩

private def cut6_1 : CapState :=
  ⟨false, unpackTable 6
    0x800080008000800000000000800000000000800080008000001000000000000000000040800080008000000000000000001000002040800000000000800000001000800000001020002000100010000000000000000000001020000040000000002040004000000020400000800000000040800000000000800080000000000080000000004080000000004000000000002000100000002040004000200000400000800080008000000000004000000080000000800080008000000080000000100000000000800080008000001000002000100010200000004000200000000000100000000080100000000080000000000080008000000000008010000000008000001020000000100010200000000010000020400000000000000000000040004000200020400000008000400000008000000000008010200000400000000000000000800080008010000000000000000000400000800080008000000000008000000000008000800080008⟩

private def cut6_2 : CapState :=
  ⟨true, unpackTable 6
    0x800080008000800000000000800000000000800080002000004080000000000000008010800020008000000000000000004000008010800000008000800000004000200000004080008000400040800000000000000000004080000010000000008010001000800080100000800080000010200000000000800080000000000080008000001020000000001000000000008000400000008010001000800080100000800080002000000000001000800080000000800080008000000080008000400000000000200080008000004080008000400040800000001000800000000000400000000020400000800080000000000080008000000000002040000080008000004080008000400040800000000040000080100000000000000000008010001000800080100000002000100000008000800000008040800000100000000000000000800020008040800000000000000080100000200080008000000000008000000000008000800080008⟩

private def cut6_3 : CapState :=
  ⟨false, unpackTable 6
    0x800080008000800000000000800000000000800080008000001020000000000000002040800080008000000000000000001000002040800000002000800000001000800000001020002000100010200000000000000000001020000040000000002040004000200020400000800020000040800000000000800080000000000080002000004080000000004000000000002000100000002040004000200020400000800080008000000000004000200080000000800080008000000080002000100000000000800080008000001020002000100010200000004000200000000000100000000080100000200080000000000080008000000000008010000020008000001020002000100010200000000010000020400000000000000000002040004000200020400000008000400000008000200000008010200000400000000000000000800080008010200000000000000020400000800080008000000000008000000000008000800080008⟩

section FiniteChecks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem init5 : initial 5 = cut5_0 := by decide +kernel
private theorem belt5_0 : step 5 cut5_0 = cut5_1 := by decide +kernel
private theorem belt5_1 : step 5 cut5_1 = cut5_2 := by decide +kernel
private theorem belt5_2 : step 5 cut5_2 = cut5_3 := by decide +kernel
private theorem belt5_3 : step 5 cut5_3 = cut5_4 := by decide +kernel
private theorem belt5_4 : step 5 cut5_4 = cut5_3 := by decide +kernel
private theorem realize5_0 : state 5 0 = cut5_0 := init5
private theorem realize5_1 : state 5 1 = cut5_1 :=
  (congrArg (step 5) realize5_0).trans belt5_0
private theorem realize5_2 : state 5 2 = cut5_2 :=
  (congrArg (step 5) realize5_1).trans belt5_1
private theorem realize5_3 : state 5 3 = cut5_3 :=
  (congrArg (step 5) realize5_2).trans belt5_2
private theorem realize5_4 : state 5 4 = cut5_4 :=
  (congrArg (step 5) realize5_3).trans belt5_3
theorem period5 : state 5 5 = state 5 3 :=
  ((congrArg (step 5) realize5_4).trans belt5_4).trans realize5_3.symm

private theorem init6 : initial 6 = cut6_0 := by decide +kernel
private theorem belt6_0 : step 6 cut6_0 = cut6_1 := by decide +kernel
private theorem belt6_1 : step 6 cut6_1 = cut6_2 := by decide +kernel
private theorem belt6_2 : step 6 cut6_2 = cut6_3 := by decide +kernel
private theorem belt6_3 : step 6 cut6_3 = cut6_2 := by decide +kernel
private theorem realize6_0 : state 6 0 = cut6_0 := init6
private theorem realize6_1 : state 6 1 = cut6_1 :=
  (congrArg (step 6) realize6_0).trans belt6_0
private theorem realize6_2 : state 6 2 = cut6_2 :=
  (congrArg (step 6) realize6_1).trans belt6_1
private theorem realize6_3 : state 6 3 = cut6_3 :=
  (congrArg (step 6) realize6_2).trans belt6_2
theorem period6 : state 6 4 = state 6 2 :=
  ((congrArg (step 6) realize6_3).trans belt6_3).trans realize6_2.symm

private theorem close5_3 : close 5 .all cut5_3 = evenMask := by decide +kernel
private theorem close5_4 : close 5 .all cut5_4 = oddMask := by decide +kernel
private theorem close6_1 (s : Sector) : close 6 s cut6_1 = sixExpected true s := by
  cases s <;> decide +kernel
private theorem close6_2 (s : Sector) : close 6 s cut6_2 = sixExpected false s := by
  cases s <;> decide +kernel
private theorem close6_3 (s : Sector) : close 6 s cut6_3 = sixExpected true s := by
  cases s <;> decide +kernel
private theorem cap5_3 : wordTest 5 fiveAdmissible Mask.isParityPair cut5_3 = true := by decide +kernel
private theorem cap5_4 : wordTest 5 fiveAdmissible Mask.isParityPair cut5_4 = true := by decide +kernel
private theorem cap6_2 : wordTest 6 Sector.balanced.accepts Mask.isSingleton cut6_2 = true := by decide +kernel
private theorem cap6_3 : wordTest 6 Sector.balanced.accepts Mask.isSingleton cut6_3 = true := by decide +kernel
end FiniteChecks

private theorem phase5 (L : Nat) (hL : 3 ≤ L) :
    state 5 L = if L % 2 = 1 then cut5_3 else cut5_4 := by
  have hp := state_after (base := 3) period5 hL
  by_cases h : L % 2 = 1
  · simp only [ite_eq_left h]
    rw [show 3 + (L - 3) % 2 = 3 by omega] at hp
    exact hp.trans realize5_3
  · simp only [ite_eq_right h]
    rw [show 3 + (L - 3) % 2 = 4 by omega] at hp
    exact hp.trans realize5_4

private theorem phase6 (L : Nat) (hL : 2 ≤ L) :
    state 6 L = if L % 2 = 0 then cut6_2 else cut6_3 := by
  have hp := state_after (base := 2) period6 hL
  by_cases h : L % 2 = 0
  · simp only [ite_eq_left h]
    rw [show 2 + (L - 2) % 2 = 2 by omega] at hp
    exact hp.trans realize6_2
  · simp only [ite_eq_right h]
    rw [show 2 + (L - 2) % 2 = 3 by omega] at hp
    exact hp.trans realize6_3

/-- For k ≥ 4 the fivefold tube realizes both residues of the parity of k. -/
theorem five_closed (k : Nat) (hk : 4 ≤ k) :
    closed 5 (k - 1) .all = if k % 2 = 0 then evenMask else oddMask := by
  unfold closed
  rw [phase5 _ (by omega)]
  by_cases h : k % 2 = 0
  · simp only [ite_eq_left h, ite_eq_left (show (k - 1) % 2 = 1 by omega)]
    exact close5_3
  · simp only [ite_eq_right h, ite_eq_right (show ¬(k - 1) % 2 = 1 by omega)]
    exact close5_4

/-- For all k ≥ 2, mono- and two-color sectors have residue 2. The balanced
sector has residue 0 for even k and residue 2 for odd k. -/
theorem six_closed (k : Nat) (hk : 2 ≤ k) (s : Sector) :
    closed 6 (k - 1) s = sixExpected (k % 2 == 0) s := by
  by_cases h2 : k = 2
  · subst k
    exact (congrArg (close 6 s) realize6_1).trans (close6_1 s)
  unfold closed
  rw [phase6 _ (by omega)]
  by_cases h : k % 2 = 0
  · simp only [h, BEq.rfl, ite_eq_right (show ¬ (k - 1) % 2 = 0 by omega)]
    exact close6_3 s
  · simp only [show k % 2 = 1 by omega, ite_eq_left (show (k - 1) % 2 = 0 by omega)]
    exact close6_2 s

private theorem maskEven : ∀ a : Residue, evenMask.has a = true ↔ a.val % 2 = 0 := by decide
private theorem maskOdd : ∀ a : Residue, oddMask.has a = true ↔ a.val % 2 = 1 := by decide
private theorem maskZero : ∀ a : Residue, zeroOnly.has a = true ↔ a = 0 := by decide
private theorem maskTwo : ∀ a : Residue, twoOnly.has a = true ↔ a = 2 := by decide

theorem fivefold_parity (k : Nat) (hk : 4 ≤ k) (r : Residue) :
    ClosedFilling 5 (k - 1) .all r ↔ r.val % 2 = k % 2 := by
  rw [← closed_spec, five_closed k hk]
  by_cases h : k % 2 = 0
  · simpa [h] using maskEven r
  · simpa [show k % 2 = 1 by omega] using maskOdd r

theorem sixfold_balanced_parity (k : Nat) (hk : 2 ≤ k) (r : Residue) :
    ClosedFilling 6 (k - 1) .balanced r ↔ r = if k % 2 = 0 then 0 else 2 := by
  rw [← closed_spec, six_closed k hk]
  by_cases h : k % 2 = 0
  · simpa [h, sixExpected] using maskZero r
  · simpa [show k % 2 = 1 by omega, sixExpected] using maskTwo r

theorem sixfold_other_parity (k : Nat) (hk : 2 ≤ k) (s : Sector)
    (hs : s = .monochromatic ∨ s = .twoColors) (r : Residue) :
    ClosedFilling 6 (k - 1) s r ↔ r = 2 := by
  rw [← closed_spec, six_closed k hk]
  rcases hs with rfl | rfl <;> exact maskTwo r

theorem sixfold_parity (k : Nat) (hk : 2 ≤ k) (r : Residue) :
    ClosedFilling 6 (k - 1) .all r ↔ r = 2 ∨ (k % 2 = 0 ∧ r = 0) := by
  rw [← closed_spec, six_closed k hk]
  by_cases h : k % 2 = 0
  · simp only [h, BEq.rfl, sixExpected, ite_true, true_and]
    exact (by decide : ∀ a : Residue, evenMask.has a = true ↔ a = 2 ∨ a = 0) r
  · simp [show k % 2 = 1 by omega, sixExpected, maskTwo]

/-- At any admissible labelled fivefold cap boundary and L ≥ 3, exactly two
residues occur, of one congruence class modulo 2. -/
theorem fivefold_cap_parities (L : Nat) (hL : 3 ≤ L) (v : Word) (hv : v.length = 5)
    (hadm : fiveAdmissible v = true) :
    ∃ p : Nat, p < 2 ∧ ∀ r : Residue, CapFilling 5 L v r ↔ r.val % 2 = p := by
  have htest : wordTest 5 fiveAdmissible Mask.isParityPair (state 5 L) = true := by
    rw [phase5 L hL]
    split
    · exact cap5_3
    · exact cap5_4
  have hm := wordTest_spec htest v hv hadm
  simp only [Mask.isParityPair, decide_eq_true_eq] at hm
  rcases hm with h | h
  · refine ⟨0, by decide, fun r => ?_⟩
    rw [← state_spec _ _ _ _ hv, h]
    exact maskEven _
  · refine ⟨1, by decide, fun r => ?_⟩
    rw [← state_spec _ _ _ _ hv, h]
    exact maskOdd _

/-- Every labelled (2,2,2) sixfold boundary supports exactly one internal
residue for L ≥ 2. The residue is allowed to depend on the labelled boundary. -/
theorem sixfold_cap_parity (L : Nat) (hL : 2 ≤ L) (v : Word) (hv : v.length = 6)
    (hadm : Sector.balanced.accepts v = true) :
    ∃ r : Residue, ∀ a : Residue, CapFilling 6 L v a ↔ a = r := by
  have htest : wordTest 6 Sector.balanced.accepts Mask.isSingleton (state 6 L) = true := by
    rw [phase6 L hL]
    split
    · exact cap6_2
    · exact cap6_3
  obtain ⟨r, hr⟩ := Mask.singleton_spec _ (wordTest_spec htest v hv hadm)
  exact ⟨r, fun a => (state_spec _ _ _ _ hv).symm.trans (hr a)⟩

end Tait.Nanotube
