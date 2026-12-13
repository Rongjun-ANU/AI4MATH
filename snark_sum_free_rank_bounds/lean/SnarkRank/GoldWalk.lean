import Std

/-!
Goldberg snarks: a three-state certificate for every nonempty sum of the
internal six-cycles, at odd lengths at least three.

Gemini 4 Neon, GPT 6.3 Astra and Igniz
-/

namespace Gold

/-- The three incoming 2-factor masks, each in low-bit-first order s,x,u. -/
abbrev State := Nat × Nat × Nat

def bit (x i : Nat) : Nat := (x >>> i) &&& 1

/-- A cell stores uv, xy, xz, yw, zv, zt, vw, ws, st in bits 0..8 and
the three outgoing edges from t,y,u in bits 9..11. The incoming edges
at s,x,u are the preceding cell's bits 9..11. The equations are ordered
by vertex u,v,x,y,z,w,s,t. -/
def cellOK (incoming c : Nat) : Bool :=
  decide (incoming < 8 ∧ c < 4096 ∧
    bit c 0 + bit incoming 2 + bit c 11 = 2 ∧
    bit c 0 + bit c 4 + bit c 6 = 2 ∧
    bit c 1 + bit c 2 + bit incoming 1 = 2 ∧
    bit c 1 + bit c 3 + bit c 10 = 2 ∧
    bit c 2 + bit c 4 + bit c 5 = 2 ∧
    bit c 3 + bit c 6 + bit c 7 = 2 ∧
    bit c 7 + bit c 8 + bit incoming 0 = 2 ∧
    bit c 5 + bit c 8 + bit c 9 = 2)

/-- The XOR mask 430 uses exactly xy, xz, yw, zt, ws, st, with no link
edges. The successor state enforces agreement on each shared link. -/
inductive Walk : State → List Bool → State → Prop where
  | nil (s : State) : Walk s [] s
  | cons {s e : State} {b : Bool} {w : List Bool} {x y z : Nat}
      (hx : cellOK s.1 x = true)
      (hy : cellOK s.2.1 y = true)
      (hz : cellOK s.2.2 z = true)
      (hxor : x ^^^ y ^^^ z = if b then 430 else 0)
      (tail : Walk (x >>> 9, y >>> 9, z >>> 9) w e) :
      Walk s (b :: w) e

theorem Walk.append {s m e : State} {u v : List Bool}
    (p : Walk s u m) (q : Walk m v e) : Walk s (u ++ v) e := by
  induction p with
  | nil => exact q
  | cons hx hy hz hxor _ ih => exact .cons hx hy hz hxor (ih q)

theorem Walk.split {s e : State} (u v : List Bool)
    (p : Walk s (u ++ v) e) : ∃ m, Walk s u m ∧ Walk m v e := by
  induction u generalizing s with
  | nil => exact ⟨s, .nil _, p⟩
  | cons b u ih =>
    cases p with
    | cons hx hy hz hxor tail =>
      obtain ⟨m, l, r⟩ := ih tail
      exact ⟨m, .cons hx hy hz hxor l, r⟩

private def A : State := (1, 7, 6)
private def B : State := (7, 1, 6)
private def C : State := (7, 7, 0)

/- These seven cell triples are the entire finite certificate. Each
degree constraint and XOR is reduced directly by Lean's kernel. -/
private theorem stepAB {w e} (h : Walk B w e) : Walk A (true :: w) e :=
  .cons (x := 3815) (y := 699) (z := 3570)
    (by decide) (by decide) (by decide) (by decide) h

private theorem stepBC (b : Bool) {w e} (h : Walk C w e) : Walk B (b :: w) e := by
  cases b
  · exact .cons (x := 3932) (y := 3815) (z := 443)
      (by decide) (by decide) (by decide) (by decide) h
  · exact .cons (x := 3826) (y := 3815) (z := 443)
      (by decide) (by decide) (by decide) (by decide) h

private theorem stepCA (b : Bool) {w e} (h : Walk A w e) : Walk C (b :: w) e := by
  cases b
  · exact .cons (x := 699) (y := 3932) (z := 3559)
      (by decide) (by decide) (by decide) (by decide) h
  · exact .cons (x := 699) (y := 3826) (z := 3559)
      (by decide) (by decide) (by decide) (by decide) h

private theorem stepAC (b : Bool) {w e} (h : Walk C w e) : Walk A (b :: w) e := by
  cases b
  · exact .cons (x := 3815) (y := 3932) (z := 443)
      (by decide) (by decide) (by decide) (by decide) h
  · exact .cons (x := 3815) (y := 3826) (z := 443)
      (by decide) (by decide) (by decide) (by decide) h

/-- Each pair of bits can be read on A → C → A. -/
private theorem evenWalk : ∀ w : List Bool, w.length % 2 = 0 → Walk A w A
  | [], _ => .nil _
  | [_], h => by simp at h
  | x :: y :: w, h =>
      stepAC x (stepCA y (evenWalk w (by simp only [List.length_cons] at h; omega)))

/-- Read 1 and two arbitrary bits on A → B → C → A, then pairs of bits. -/
private theorem startsTrue (w : List Bool) (hsize : 2 ≤ w.length)
    (heven : w.length % 2 = 0) : Walk A (true :: w) A := by
  match w with
  | [] | [_] => simp at hsize
  | x :: y :: rest =>
    exact stepAB (stepBC x (stepCA y (evenWalk rest
      (by simp only [List.length_cons] at heven; omega))))

/-- Every nonzero word of odd length at least three admits a closed walk
whose three 2-factors have the prescribed XOR. Start at a marked block,
then return to the original starting point by splicing the walk. -/
theorem goldWalk (w : List Bool) (hsize : 3 ≤ w.length)
    (hodd : w.length % 2 = 1) (hone : true ∈ w) : ∃ s, Walk s w s := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hone
  simp only [List.length_append, List.length_cons] at hsize hodd
  have p := startsTrue (v ++ u) (by rw [List.length_append]; omega)
    (by rw [List.length_append]; omega)
  obtain ⟨s, l, r⟩ := Walk.split (true :: v) u p
  exact ⟨s, r.append l⟩

end Gold
