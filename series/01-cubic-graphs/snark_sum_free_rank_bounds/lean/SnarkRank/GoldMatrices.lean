import SnarkRank.GoldWalk

/-!
Section 4 numerical certificate for the Goldberg transfer matrices.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026.

The local incidence predicate is the one used by the direct walk proof.
This module separately verifies the counts and the two finite closures
by kernel reduction. The direct theorem Gold.goldWalk does not use them.
-/

namespace Gold.Matrices

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-! Local matching data. Each triple gives the two 3-bit masks and the
9 internal bits of a matching. Taking the complement gives the incoming
mask and 12-bit 2-factor cell tested by Gold.cellOK. -/

structure Matching where
  left : Nat
  right : Nat
  inside : Nat
  deriving DecidableEq

private def internalOK (i : Nat) : Bool :=
  let x := 4095 ^^^ i
  decide (bit x 0 + bit x 4 + bit x 6 = 2 ∧
    bit x 2 + bit x 4 + bit x 5 = 2 ∧ bit x 3 + bit x 6 + bit x 7 = 2)

private def candidates : List Nat :=
  (List.range 8).flatMap fun r =>
    ((List.range 512).filter internalOK).map fun i => 512 * r + i

def matchings : List Matching :=
  (List.range 8).flatMap fun a =>
    candidates.filterMap fun c =>
      if cellOK (7 ^^^ a) (4095 ^^^ c) then
        some ⟨a, c >>> 9, c &&& 511⟩
      else none

private theorem cutBit (c i : Nat) (hi : i < 9) :
    bit (4095 ^^^ (c % 512)) i = bit (4095 ^^^ c) i := by
  have aux (x : Nat) : bit x i = (x.testBit i).toNat := by
    simp only [bit, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
    have : (x >>> i) % 2 = 0 ∨ (x >>> i) % 2 = 1 := by omega
    rcases this with h|h <;> rw [h] <;> decide
  rw [aux,aux, Nat.testBit_xor, Nat.testBit_xor]
  change (_ ^^ (c % 2^9).testBit i).toNat = _
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

/-- The three internal equations are only a prefilter. The list is
exactly the exhaustive set for all incoming and 12-bit matching masks. -/
theorem mem_matchings (m : Matching) :
    m ∈ matchings ↔ ∃ a < 8, ∃ c < 4096,
      cellOK (7 ^^^ a) (4095 ^^^ c) = true ∧ m = ⟨a, c >>> 9, c &&& 511⟩ := by
  simp only [matchings,List.mem_flatMap,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨a,ha,c,hc,eq⟩
    split at eq
    · rename_i ok
      refine ⟨a,ha,c,?_,ok,(Option.some.inj eq).symm⟩
      simp only [candidates,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter] at hc
      obtain ⟨r,hr,i,⟨hi,_⟩,rfl⟩ := hc
      omega
    · contradiction
  · rintro ⟨a,ha,c,hc,ok,rfl⟩
    refine ⟨a,ha,c,?_,by rw [ite_eq_left ok]⟩
    simp only [candidates,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter]
    refine ⟨c / 512,by omega,c % 512,⟨by omega,?_⟩,Nat.div_add_mod _ _⟩
    simp only [internalOK,decide_eq_true_eq,cutBit c 0 (by decide),cutBit c 2 (by decide),
      cutBit c 3 (by decide),cutBit c 4 (by decide),cutBit c 5 (by decide),cutBit c 6 (by decide),
      cutBit c 7 (by decide)]
    simp only [cellOK,decide_eq_true_eq] at ok
    exact ⟨ok.2.2.2.1,ok.2.2.2.2.2.2.1,ok.2.2.2.2.2.2.2.1⟩

def parity (s : Nat) := (bit s 0 + bit s 1 + bit s 2) % 2

def evenM := matchings.filter fun m => parity m.left == 0
def oddM := matchings.filter fun m => parity m.left == 1

def pairs := (matchings.map fun m => (m.left, m.right)).eraseDups

def states : List State :=
  let even := (List.range 8).filter fun s => parity s == 0
  let odd := (List.range 8).filter fun s => parity s == 1
  even.flatMap fun x => even.flatMap fun y => odd.map fun z => (x, y, z)

def legal (s : State) : Bool := (s.1 ^^^ s.2.1 ^^^ s.2.2) == 7

/-- Keep a transition if some ordered triple witnesses it. The internal
matching XOR is the complement of the desired internal 2-factor XOR. -/
def transitions (b : Bool) : List (State × State) :=
  evenM.flatMap fun x => evenM.flatMap fun y => oddM.filterMap fun z =>
    let l := (x.left, y.left, z.left)
    let r := (x.right, y.right, z.right)
    if legal l && legal r &&
        ((x.inside ^^^ y.inside ^^^ z.inside) == (511 ^^^ (if b then 430 else 0))) then
      some (l, r)
    else none

/-- A 64 by 64 Boolean matrix, packed in row-major order with column 0 low. -/
structure Matrix where
  data : BitVec 4096
  deriving DecidableEq

def pack (x : Nat) : Matrix := ⟨BitVec.ofNat 4096 x⟩
def Matrix.bits (a : Matrix) := a.data.toNat
def Matrix.size (_ : Matrix) := 64
def Matrix.entry (a : Matrix) (i j : Nat) := a.bits.testBit (64*i+j)

/-- In each parity class, division by two is its increasing rank. -/
def stateIndex (s : State) := 16 * (s.1 / 2) + 4 * (s.2.1 / 2) + s.2.2 / 2

theorem index_ok : states.map stateIndex = List.range 64 := by decide +kernel

def fromTransitions (ts : List (State × State)) : Matrix :=
  pack (ts.foldl (fun acc p => acc ||| (1 <<< (64 * stateIndex p.1 + stateIndex p.2))) 0)

def M0 := fromTransitions (transitions false)
def M1 := fromTransitions (transitions true)
def mat (b : Bool) := if b then M1 else M0

private def column := (2^4096 - 1) / (2^64 - 1)
def identity : Matrix :=
  pack ((List.range 64).foldl (fun n i => n ||| (1 <<< (64*i+i))) 0)

def mul (a b : Matrix) : Matrix :=
  pack ((List.range 64).foldl (fun p i =>
    p ||| (((a.bits >>> i) &&& column) * ((b.bits >>> (64*i)) &&& (2^64-1)))) 0)

def nnz (a : Matrix) := ((List.range 4096).filter a.bits.testBit).length
def positiveTrace (a : Matrix) : Bool := (List.range 64).any fun i => a.entry i i


/-! The mask `column` has a one at the start of each row. At each
middle index k, multiplying the selected column by a 64-bit row places
an entire copy of that row at each selected position. The following
lemmas verify that the product has no carries between rows. -/

set_option exponentiation.threshold 5000 in
private theorem pack_entry (z i j : Nat) (hi : i < 64) (hj : j < 64) :
    (pack z).entry i j = z.testBit (64*i+j) := by
  change (z % 2^4096).testBit _ = _
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : 64*i+j < 4096),Bool.true_and]

private theorem columnDigit (x i : Nat) (hi : i < 64) :
    ((x &&& column) / 2^(64*i)) % 2^64 = (x.testBit (64*i)).toNat := by
  have ones : ∀ r : Fin 64, column / 2^(64*r.val) % 2^64 = 1 := by decide +kernel
  rw [Nat.and_div_two_pow,Nat.and_mod_two_pow,ones ⟨i,hi⟩,Nat.and_one_is_mod,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  rw [← Nat.zero_add (64*i),Nat.testBit_add,Nat.testBit_zero]
  have ht : (x / 2^(64*i))%2 = 0 ∨ (x / 2^(64*i))%2 = 1 := by omega
  rcases ht with h|h <;> simp [h]

private theorem noCarry (x y i : Nat) (hi : i < 64) (hy : y < 2^64) :
    (x &&& column) * y / 2^(64*i) = ((x &&& column) / 2^(64*i)) * y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,Nat.pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        ih (by omega)]
    let q := (x &&& column) / 2^(64*i)
    have lo : q % 2^64 * y < 2^64 := by
      rw [show q % 2^64 = (x.testBit (64*i)).toNat from columnDigit x i (by omega)]
      cases x.testBit (64*i) <;> simp [hy]
    change q*y/2^64 = q/2^64*y
    calc
      _ = (2^64 * (q/2^64) + q%2^64)*y/2^64 := by rw [Nat.div_add_mod]
      _ = _ := by
        rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_add_div (by decide : 0 < 2^64),
          Nat.div_eq_of_lt lo,Nat.add_zero]

private theorem outerBit (x y i j : Nat) (hi : i < 64) (hj : j < 64) :
    ((x &&& column) * (y &&& (2^64-1))).testBit (64*i+j) =
      (x.testBit (64*i) && y.testBit j) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm, Nat.testBit_add,
    noCarry _ _ _ hi (Nat.mod_lt _ (by decide))]
  have low (z : Nat) : (z % 2^64).testBit j = z.testBit j := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
  rw [← low (_ * _),Nat.mul_mod,columnDigit _ _ hi]
  cases x.testBit (64*i) <;> simp [low]

private theorem orBits {α : Type} (f : α → Nat) (j : Nat) (l : List α) (acc : Nat) :
    (l.foldl (fun p i => p ||| f i) acc).testBit j = true ↔
      acc.testBit j = true ∨ ∃ i ∈ l, (f i).testBit j = true := by
  induction l generalizing acc with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true,or_assoc]
    simp [List.mem_cons,or_and_right,exists_or]

/-- Pointwise Boolean matrix multiplication on all 64 rows and columns. -/
theorem mul_entry (a b : Matrix) (i j : Nat) (hi : i < 64) (hj : j < 64) :
    (mul a b).entry i j = true ↔
      ∃ k < 64, a.entry i k = true ∧ b.entry k j = true := by
  rw [mul,pack_entry _ _ _ hi hj]
  let f := fun k => ((a.bits >>> k) &&& column) * ((b.bits >>> (64*k)) &&& (2^64-1))
  rw [orBits f]
  simp only [f,Nat.zero_testBit,Bool.false_eq_true,false_or,List.mem_range,
    outerBit _ _ _ _ hi hj, Nat.testBit_shiftRight, Bool.and_eq_true, Matrix.entry]
  simp only [Nat.add_comm _ (64*i)]

private theorem accum {α : Type} (f : α → Nat) (l : List α)
    (i j : Nat) (hi : i < 64) (hj : j < 64) :
    (pack (l.foldl (fun n t => n ||| (1 <<< f t)) 0)).entry i j = true ↔
    ∃ t ∈ l, f t = 64*i+j := by
  rw [pack_entry _ _ _ hi hj,orBits (fun t => 1 <<< f t)]
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,Nat.shiftLeft_eq,
    Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]

theorem identity_entry (i j : Nat) (hi : i < 64) (hj : j < 64) :
    identity.entry i j = true ↔ i = j := by
  rw [identity,accum (fun t => 64*t+t) _ _ _ hi hj]
  simp only [List.mem_range]
  constructor
  · rintro ⟨t,ht,eq⟩
    omega
  · rintro rfl
    exact ⟨i,hi,rfl⟩

theorem fromTransitions_entry (ts : List (State × State)) (i j : Nat)
    (hi : i < 64) (hj : j < 64) :
    (fromTransitions ts).entry i j = true ↔
      ∃ t ∈ ts, 64 * stateIndex t.1 + stateIndex t.2 = 64*i+j :=
  accum _ _ _ _ hi hj

private theorem inRange : ∀ b : Bool, ∀ t ∈ transitions b,
    stateIndex t.1 < 64 ∧ stateIndex t.2 < 64 := by decide +kernel

theorem mat_entry (b : Bool) (i j : Nat) (hi : i < 64) (hj : j < 64) :
    (mat b).entry i j = true ↔
      ∃ t ∈ transitions b, stateIndex t.1 = i ∧ stateIndex t.2 = j := by
  have eq : mat b = fromTransitions (transitions b) := by cases b <;> rfl
  rw [eq,fromTransitions_entry _ _ _ hi hj]
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨_,hr⟩ := inRange b t ht
    exact ⟨t,ht,by omega,by omega⟩
  · rintro ⟨t,ht,rfl,rfl⟩
    exact ⟨t,ht,rfl⟩

theorem trace_iff (a : Matrix) :
    positiveTrace a = true ↔ ∃ i < 64, a.entry i i = true := by
  simp only [positiveTrace,List.any_eq_true,List.mem_range]

def product (w : List Bool) : Matrix :=
  w.foldl (fun p b => mul p (mat b)) identity

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [false :: w, true :: w]

/-! Finite right closures. A bound on the number of rounds is only an
implementation choice. Equality with the next round certifies closure,
and the inductive argument below proves the exact reachability property. -/

def rounds {α : Type} [BEq α] (seeds : List α) (next : α → List α) : Nat → List α
  | 0 => seeds.eraseDups
  | n + 1 =>
    let prev := rounds seeds next n
    (prev ++ prev.flatMap next).eraseDups

inductive Reaches {α : Type} (seeds : List α) (next : α → List α) : α → Prop where
  | start {x} (h : x ∈ seeds) : Reaches seeds next x
  | step {x y} (h : Reaches seeds next x) (e : y ∈ next x) : Reaches seeds next y

section
variable {α : Type} [BEq α] [LawfulBEq α] {seeds : List α} {next : α → List α}

private theorem inRounds {x : α} (h : x ∈ seeds) (n : Nat) :
    x ∈ rounds seeds next n := by
  induction n with
  | zero => exact List.mem_eraseDups.mpr h
  | succ n ih => exact List.mem_eraseDups.mpr (List.mem_append.mpr (.inl ih))

theorem exactReach {n : Nat} (fixed : rounds seeds next (n + 1) = rounds seeds next n)
    (x : α) : x ∈ rounds seeds next n ↔ Reaches seeds next x := by
  constructor
  · clear fixed
    induction n generalizing x with
    | zero => exact fun h => .start (List.mem_eraseDups.mp h)
    | succ n ih =>
      intro h
      rcases List.mem_append.mp (List.mem_eraseDups.mp h) with hx | hx
      · exact ih _ hx
      · obtain ⟨y, hy, he⟩ := List.mem_flatMap.mp hx
        exact .step (ih _ hy) he
  · intro h
    induction h with
    | start hs => exact inRounds hs n
    | @step x y _ he ih =>
      rw [← fixed]
      exact List.mem_eraseDups.mpr (List.mem_append.mpr
        (.inr (List.mem_flatMap.mpr ⟨x, ih, he⟩)))
end

/-- Method A starts at all nonzero words of length five, then extends
on the right by any of the four two-letter products. -/
def nonzeroSeeds := (words 5).filter fun w => w.contains true
def seedA := nonzeroSeeds.map product
def two := (words 2).map product
def nextA (p : Matrix) := two.map (mul p)
def reachedA := rounds seedA nextA 4

/-- Method B starts at all words of length five, including the zero word.
The extra two bits track odd length and occurrence of a one. -/
abbrev Tagged := Matrix × Bool × Bool
def tag (w : List Bool) : Tagged := (product w, w.length % 2 == 1, w.contains true)
def seedB := (words 5).map tag
def extendTag (t : Tagged) (b : Bool) : Tagged :=
  (mul t.1 (mat b), !t.2.1, t.2.2 || b)
def nextB (t : Tagged) := [extendTag t false, extendTag t true]
def reachedB := rounds seedB nextB 6
def oddNonzeroB := (reachedB.filter fun t => t.2.1 && t.2.2).map Prod.fst

def pairProducts := reachedA.flatMap fun a => reachedA.map (mul a)
def outside := pairProducts.filter fun p => !(reachedA.contains p)

theorem localCounts :
    matchings.length = 22 ∧ matchings.Nodup ∧ evenM.length = 12 ∧ oddM.length = 10 ∧
    pairs.length = 21 ∧ pairs.Nodup ∧
    (matchings.all fun m => parity m.left == parity m.right) = true ∧
    states.length = 64 ∧ states.Nodup ∧ (states.filter legal).length = 16 ∧
    M0.size = 64 ∧ M1.size = 64 ∧ nnz M0 = 24 ∧ nnz M1 = 32 := by
  decide +kernel

theorem closureA :
    nonzeroSeeds.length = 31 ∧ two.length = 4 ∧
    rounds seedA nextA (4 + 1) = reachedA ∧ reachedA.Nodup ∧
    reachedA.length = 10 ∧ reachedA.all positiveTrace = true := by
  decide +kernel

theorem closureB :
    seedB.length = 32 ∧ rounds seedB nextB (6 + 1) = reachedB ∧
    oddNonzeroB.Perm reachedA := by
  decide +kernel

theorem failsMultiplicativeClosure :
    pairProducts.length = 100 ∧ outside.length = 9 := by
  decide +kernel

/-! The fixed points found by the two checks describe *exactly* the
inductively reachable objects. Method B also characterizes the set of
products without imposing a condition on the first five letters. -/

theorem memReachA (p : Matrix) :
    p ∈ reachedA ↔ Reaches seedA nextA p :=
  exactReach (n := 4) closureA.2.2.1 p

theorem memReachB (t : Tagged) :
    t ∈ reachedB ↔ Reaches seedB nextB t :=
  exactReach (n := 6) closureB.2.1 t

theorem memWords (w : List Bool) (n : Nat) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words, List.mem_flatMap]
    | cons b w =>
      cases b <;> simp [words, List.mem_flatMap, ih]

private theorem tagAppend (w : List Bool) (b : Bool) :
    tag (w ++ [b]) = extendTag (tag w) b := by
  have hpar : ((w.length + 1) % 2 == 1) = !(w.length % 2 == 1) := by
    rw [Bool.eq_iff_iff]
    simp
    omega
  simp only [tag, extendTag, product, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.length_append, List.length_cons, List.length_nil,
    List.contains_append, hpar]
  cases b <;> simp

private theorem reachAppend (w : List Bool) (h : Reaches seedB nextB (tag w))
    (v : List Bool) : Reaches seedB nextB (tag (w ++ v)) := by
  induction v generalizing w with
  | nil => simpa using h
  | cons b v ih =>
    have step : Reaches seedB nextB (tag (w ++ [b])) := by
      rw [tagAppend]
      exact .step h (by cases b <;> simp [nextB])
    simpa using ih (w ++ [b]) step

theorem tagReach (t : Tagged) :
    t ∈ reachedB ↔ ∃ w : List Bool, 5 ≤ w.length ∧ tag w = t := by
  rw [memReachB]
  constructor
  · intro h
    induction h with
    | start hs =>
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
      exact ⟨w, Nat.le_of_eq ((memWords w 5).mp hw).symm, rfl⟩
    | step _ he ih =>
      obtain ⟨w, hw, rfl⟩ := ih
      simp [nextB] at he
      rcases he with rfl | rfl
      · exact ⟨w ++ [false], by simp; omega, tagAppend w false⟩
      · exact ⟨w ++ [true], by simp; omega, tagAppend w true⟩
  · rintro ⟨w, hw, rfl⟩
    have h : Reaches seedB nextB (tag (w.take 5)) := by
      apply Reaches.start
      refine List.mem_map.mpr ⟨w.take 5, (memWords _ 5).mpr ?_, rfl⟩
      rw [List.length_take, Nat.min_eq_left hw]
    simpa using reachAppend _ h (w.drop 5)

theorem productsExact (p : Matrix) :
    p ∈ reachedA ↔ ∃ w : List Bool, 5 ≤ w.length ∧ w.length % 2 = 1 ∧
      true ∈ w ∧ product w = p := by
  rw [← closureB.2.2.mem_iff]
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    obtain ⟨hr, hv⟩ := List.mem_filter.mp ht
    obtain ⟨w, hw, rfl⟩ := (tagReach t).mp hr
    simp only [tag, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hv
    exact ⟨w, hw, hv.1, hv.2, rfl⟩
  · rintro ⟨w, hw, ho, hn, rfl⟩
    refine List.mem_map.mpr ⟨tag w, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact (tagReach _).mpr ⟨w, hw, rfl⟩
    · simp [tag, ho, hn]

/-- Every nonzero word of odd length at least five has a diagonal one
in its Boolean product. This is separate from the three-state proof. -/
theorem traceForAll (w : List Bool) (hsize : 5 ≤ w.length)
    (hodd : w.length % 2 = 1) (hone : true ∈ w) :
    positiveTrace (product w) = true :=
  List.all_eq_true.mp closureA.2.2.2.2.2 _ ((productsExact _).mpr
    ⟨w, hsize, hodd, hone, rfl⟩)

end Gold.Matrices
