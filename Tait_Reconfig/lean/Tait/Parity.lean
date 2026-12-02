import Tait.Core

namespace Tait

/-- A closed cubic incidence list. The permutation is the incidence axiom that each
edge has exactly two ends, including for a multigraph. -/
structure CubicIncidence (E : Type) where
  vertices : List (Triple E)
  edges : List E
  incidence : (vertices.flatMap (fun t => [t.a,t.b,t.c])).Perm (edges.flatMap (fun e => [e,e]))

def readStar (c : E → Color) (v : Triple E) : Triple Color := ⟨c v.a,c v.b,c v.c⟩

def IsProper (G : CubicIncidence E) (c : E → Color) := ∀ v ∈ G.vertices,
  colors (frame (readStar c v)) = readStar c v

def n₃ (G : CubicIncidence E) (c d : E → Color) :=
  (G.vertices.map fun v => branch (frame (readStar c v)) (frame (readStar d v))).sum

private theorem row_parity : ∀ p q, degree p q % 2 = branch p q := by decide

/-- Handshaking on the actual edges proves even branching for every pair of Tait colorings. -/
theorem even_branching (G : CubicIncidence E) (c d : E → Color)
    (hc : IsProper G c) (hd : IsProper G d) : n₃ G c d % 2 = 0 := by
  let diff := fun e => different (c e) (d e)
  let bs := fun v => branch (frame (readStar c v)) (frame (readStar d v))
  have row (v) (hv : v ∈ G.vertices) : (diff v.a + diff v.b + diff v.c) % 2 = bs v := by
    have eq := row_parity (frame (readStar c v)) (frame (readStar d v))
    unfold degree at eq
    rw [hc v hv, hd v hv] at eq
    exact eq
  have rows (vs : List (Triple E)) (h : ∀ v ∈ vs, v ∈ G.vertices) :
      ((vs.flatMap (fun t => [t.a,t.b,t.c])).map diff).sum % 2 = (vs.map bs).sum % 2 := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      have h1 := row v (h _ (by simp))
      have h2 := ih (by intro u hmem; exact h _ (by simp [hmem]))
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.sum_cons]
      omega
  have edges (es : List E) : ((es.flatMap (fun e => [e,e])).map diff).sum % 2 = 0 := by
    induction es with
    | nil => rfl
    | cons _ es ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.sum_cons]
      omega
  have sumPerm {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ h1 h2 => exact h1.trans h2
  have hp := sumPerm (G.incidence.map diff)
  have hv := rows G.vertices (by simp)
  unfold n₃
  change (G.vertices.map bs).sum % 2 = 0
  rw [← hv,hp, edges]

namespace Parity

/-- Along an alternating path the incident edge colors alternate. The side of the
third edge therefore determines the sign once the first phase is chosen. 3 encodes -1 mod 4. -/
def signs (phase : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (phase == b) :: signs (!phase) bs

def signedSum (xs : List Bool) : Nat := (xs.map (fun p => if p then 1 else 3)).sum
def positives (xs : List Bool) := xs.count true
def negatives (xs : List Bool) := xs.count false

private theorem two_signs : ∀ (p a b : Bool),
    ((if p == a then 1 else 3) + (if (!p) == b then 1 else 3)) % 4 =
    (2 * (a.toNat + b.toNat)) % 4 := by decide

theorem alternating_path (p : Bool) (xs : List Bool) (h : xs.length % 2 = 0) :
    signedSum (signs p xs) % 4 = 2 * xs.count true % 4 := by
  match xs with
  | [] => rfl
  | [_] => simp at h
  | a::b::rest =>
    have hr : rest.length % 2 = 0 := by simp only [List.length_cons] at h; omega
    have ih := alternating_path p rest hr
    have ab := two_signs p a b
    cases a <;> cases b <;> cases p <;>
      simp [signedSum, signs] at ih ab ⊢ <;> omega

/-- Count incidences of each of the three colors in one side of a Jordan curve.
Each count is internal vertices plus boundary half-edges and counts full edges twice. -/
structure RegionCounts where
  inside : Nat
  hang : Triple Nat
  edges : Triple Nat
  counts : ∀ i, inside + hang.get i = 2 * edges.get i

theorem even_hanging (r : RegionCounts) {absent : Port} (h : r.hang.get absent = 0) (i : Port) :
    r.hang.get i % 2 = 0 := by have := r.counts absent; have := r.counts i; omega

theorem alternating_disk (p : Bool) (sides : List Bool) (size : sides.length % 2 = 0)
    (r : RegionCounts) (i j : Port) (h : r.hang.get j = 0)
    (sideCount : sides.count true = r.hang.get i) : signedSum (signs p sides) % 4 = 0 := by
  rw [alternating_path _ _ size, sideCount]
  have := even_hanging r h i
  omega

theorem residue_of_signed_sum (xs : List Bool) :
    signedSum xs % 4 = 0 → positives xs % 4 = negatives xs % 4 := by
  have e : signedSum xs = positives xs + 3 * negatives xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp [signedSum, positives, negatives] at * <;> omega
  omega

theorem add_signed (xs ys : List Bool) :
    signedSum (xs ++ ys) = signedSum xs + signedSum ys := by simp [signedSum]

theorem zero_blocks (blocks : List (List Bool)) (h : ∀ b ∈ blocks, signedSum b % 4 = 0) :
    signedSum blocks.flatten % 4 = 0 := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    have hr := ih (by intro a ha; exact h a (by simp [ha]))
    rw [List.flatten_cons, add_signed]; omega

/-- Cycle-cover conclusion once the separating disks and alternating signs are supplied. -/
theorem cycle_cover (blocks : List (List Bool)) (h : ∀ b ∈ blocks, signedSum b % 4 = 0) :
    positives blocks.flatten % 4 = negatives blocks.flatten % 4 :=
  residue_of_signed_sum _ (zero_blocks _ h)

theorem signs_and_order (xs : List Bool) (h : positives xs % 4 = negatives xs % 4) :
    positives xs % 2 = (xs.length / 2) % 2 := by
  have e : positives xs + negatives xs = xs.length := by
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [positives, negatives] at * <;> omega
  omega

/-- Flip signs on a disjoint family of cycle interiors or theta branches. -/
theorem flip_blocks (fixed : List Bool) (blocks : List (List Bool))
    (h : ∀ b ∈ blocks, signedSum b % 4 = 0) :
    (positives fixed + positives blocks.flatten) % 4 =
    (positives fixed + negatives blocks.flatten) % 4 := by have := cycle_cover blocks h; omega

end Parity
end Tait
