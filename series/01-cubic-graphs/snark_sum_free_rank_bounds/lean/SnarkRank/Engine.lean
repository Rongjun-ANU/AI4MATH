import SnarkRank.Dense
/-! Verified enumeration of all kernels that admit a quotient into at most r bits.
The output retains one labelled map per kernel and witnesses for separation.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026. -/
namespace SnarkRank.Search
abbrev Code := List (Nat × Nat)

def act : Code → Nat → Nat
  | [], _ => 0
  | (j,v)::cs, x => (if x.testBit j then v else 0) ^^^ act cs x

def Linear (g : Nat → Nat) := ∀ a b, g (a ^^^ b) = g a ^^^ g b
def Bounded (g : Nat → Nat) (r : Nat) := ∀ x, g x < 2^r
def Free (xs : List Nat) (g : Nat → Nat) :=
  ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, g a ^^^ g b ^^^ g c ≠ 0
def Same (d : Nat) (g h : Nat → Nat) :=
  ∀ x, x < 2^d → (g x = 0 ↔ h x = 0)

structure Entry where
  code : Code
  reps : List Nat
  kills : List Nat

def extend (xs : List Nat) (v : Nat) := xs ++ xs.map (v ^^^ ·)

/-- No assumption about where the first success occurs. The independent
branch is permitted up to rank r. Every dependent branch tests every
point in its new kernel coset before recursing. -/
def visit (bad : Array Bool) (r : Nat) :
    Nat → Nat → Nat → List Nat → List Nat → Code → List Nat → List Entry
  | 0, _, _, _, rp, cs, w => [⟨cs,rp,w⟩]
  | left+1, i, rank, ker, rp, cs, w =>
    let b := 2^i
    let extra :=
      if rank < r then
        visit bad r left (i+1) (rank+1) ker (extend rp b) ((i,2^rank)::cs) w
      else []
    extra ++ rp.flatMap fun t =>
      let v := b ^^^ t
      if ker.any (fun k => bad[v ^^^ k]!) then []
      else visit bad r left (i+1) rank (extend ker v) rp
        ((i,act cs t)::cs) (v::w)

def run (d r : Nat) (bad : Array Bool) := visit bad r d 0 0 [0] [0] [] []

def unique (xs : List Nat) := (Std.HashSet.ofList xs).toList
def images (xs : List Nat) (g : Nat → Nat) := unique (xs.map g)

def label (a : Entry) := act a.code
def sound (xs : List Nat) (d r : Nat) (a : Entry) : Bool :=
  let ys := images xs (label a)
  a.code.all (fun p => p.2 < 2^r) &&
    a.reps.all (· < 2^d) &&
    (images a.reps (label a)).length == 2^r &&
    ys.all (fun x => ys.all fun y => !ys.contains (x ^^^ y))

def different (d : Nat) (a b : Entry) : Bool :=
  a.kills.any fun w => w < 2^d && label a w == 0 && label b w != 0

def separate (d : Nat) : List Entry → Bool
  | [] => true
  | a :: as => as.all (different d a) && separate d as

def sizes (xs : List Nat) (es : List Entry) :=
  es.map fun a => (images xs (label a)).length

def hist (ns : List Nat) := (ns.eraseDups.mergeSort).map fun n => (n,ns.count n)

def test (d r : Nat) (xs : List Nat) (es : List Entry) : Bool :=
  !es.isEmpty && es.all (sound xs d r) && separate d es
end SnarkRank.Search
