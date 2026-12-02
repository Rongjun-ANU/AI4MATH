import Tait.Core

namespace Tait
namespace Truncation

/-- Ports on a triangle vertex are ordered external, next triangle edge, previous edge. -/
inductive Cell where
  | star : Frame → Cell
  | triangle : Frame → Frame → Frame → Cell
  deriving DecidableEq, Repr

def outer : Cell → Triple Color
  | .star f => colors f
  | .triangle a b c => ⟨(colors a).a, (colors b).a, (colors c).a⟩

def Compatible (a b c : Frame) : Prop :=
  (colors a).b = (colors b).c ∧ (colors b).b = (colors c).c ∧ (colors c).b = (colors a).c
instance (a b c : Frame) : Decidable (Compatible a b c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def Fits : Bool → Cell → Prop
  | false, .star _ => True
  | true, .triangle a b c => Compatible a b c
  | _, _ => False

def insert (expand : Bool) (f : Frame) : Cell :=
  if expand then
    let t := colors f
    .triangle (frame ⟨t.a,t.c,t.b⟩) (frame ⟨t.b,t.a,t.c⟩) (frame ⟨t.c,t.b,t.a⟩)
  else .star f

theorem external_insert : ∀ s f, outer (insert s f) = colors f := by decide
theorem insert_fits (s : Bool) (f : Frame) : Fits s (insert s f) := by
  cases s
  · trivial
  · exact (by decide : ∀ g, Compatible (frame ⟨(colors g).a,(colors g).c,(colors g).b⟩)
        (frame ⟨(colors g).b,(colors g).a,(colors g).c⟩)
        (frame ⟨(colors g).c,(colors g).b,(colors g).a⟩)) f

theorem unique_lift {s t} (h : Fits s t) : insert s (frame (outer t)) = t := by
  cases s <;> cases t with
  | star f => first | exact False.elim h | simp [insert, outer, frame_colors]
  | triangle a b c =>
    first | exact False.elim h
          | exact (by decide : ∀ a b c, Compatible a b c →
                insert true (frame (outer (.triangle a b c))) = .triangle a b c) a b c h

def cellCost : Cell → Cell → Nat
  | .star a, .star b => branch a b
  | .triangle a b c, .triangle u v w => branch a u + branch b v + branch c w
  | _, _ => 0

theorem cell_cost : ∀ s p q, cellCost (insert s p) (insert s q) =
    (if s then 3 else 1) * branch p q := by decide

/-- Local stars are assembled by identifying colors on the two ports of each external edge.
The vertex list enumerates the vertices exactly once. -/
structure Graph (V : Type) where
  vertices : List V
  nodup : vertices.Nodup
  allVertices : ∀ v, v ∈ vertices
  join : V → Port → V → Port → Prop

def Agrees (G : Graph V) (p : V → Triple Color) :=
  ∀ v i w j, G.join v i w j → (p v).get i = (p w).get j

abbrev Coloring (G : Graph V) := { f : V → Frame // Agrees G (fun v => colors (f v)) }
abbrev Expanded (G : Graph V) (s : V → Bool) :=
  { f : V → Cell // (∀ v, Fits (s v) (f v)) ∧ Agrees G (fun v => outer (f v)) }

def lift (G : Graph V) (s : V → Bool) (x : Coloring G) : Expanded G s :=
  ⟨fun v => insert (s v) (x.val v), fun v => insert_fits _ _, by
    simpa only [external_insert] using x.property⟩

def contract (G : Graph V) (s : V → Bool) (y : Expanded G s) : Coloring G :=
  ⟨fun v => frame (outer (y.val v)), by
    have h (v : V) : colors (frame (outer (y.val v))) = outer (y.val v) := by
      rw [← external_insert (s v), unique_lift (y.property.1 v)]
    simpa only [h] using y.property.2⟩

@[simp] theorem contract_lift (G : Graph V) (s : V → Bool) (x : Coloring G) :
    contract G s (lift G s x) = x := by
  apply Subtype.ext; funext v
  exact (congrArg frame (external_insert (s v) (x.val v))).trans (frame_colors _)

@[simp] theorem lift_contract (G : Graph V) (s : V → Bool) (y : Expanded G s) :
    lift G s (contract G s y) = y := by
  apply Subtype.ext; funext v
  exact unique_lift (y.property.1 v)

def cost (G : Graph V) (x y : Coloring G) :=
  (G.vertices.map fun v => branch (x.val v) (y.val v)).sum

def expandedCost (G : Graph V) {s} (x y : Expanded G s) :=
  (G.vertices.map fun v => cellCost (x.val v) (y.val v)).sum

private theorem weight_sum (vs : List V) (s : V → Bool) (x y : V → Frame) :
    (vs.map fun v => cellCost (insert (s v) (x v)) (insert (s v) (y v))).sum =
    (vs.map fun v => branch (x v) (y v)).sum +
      2 * ((vs.filter s).map fun v => branch (x v) (y v)).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases h : s v <;> simp [cell_cost] <;> omega

theorem insertion_cost (G : Graph V) (s : V → Bool) (x y : Coloring G) :
    expandedCost G (lift G s x) (lift G s y) = cost G x y +
       2 * ((G.vertices.filter s).map fun v => branch (x.val v) (y.val v)).sum :=
  weight_sum _ _ _ _

private theorem filter_single [DecidableEq V] (vs : List V) (v : V) (h : vs.Nodup) :
    vs.filter (fun w => decide (w = v)) = if v ∈ vs then [v] else [] := by
  induction vs with
  | nil => simp
  | cons a vs ih =>
    have hr := List.nodup_cons.mp h
    by_cases e : a = v
    · subst a; simp [ih hr.2, hr.1]
    · simp [e, Ne.symm e, ih hr.2]

theorem single_insertion [DecidableEq V] (G : Graph V) (v : V) (x y : Coloring G) :
    let s := fun w => decide (w = v)
    expandedCost G (lift G s x) (lift G s y) = cost G x y + 2 * branch (x.val v) (y.val v) := by
  dsimp only
  rw [insertion_cost, filter_single _ _ G.nodup]
  simp [G.allVertices v]

abbrev full {V : Type} := fun (_ : V) => true

theorem full_cost (G : Graph V) (x y : Coloring G) :
    expandedCost G (lift G full x) (lift G full y) = 3 * cost G x y := by
  rw [insertion_cost]
  have h : ∀ vs : List V, vs.filter full = vs := by
    intro vs; induction vs with
    | nil => rfl
    | cons v vs ih => simp [full, ih]
  rw [h]; unfold cost; omega

theorem full_walk (G : Graph V) (k : Nat) (x y : Coloring G) :
    Walk (expandedCost G) k (lift G full x) (lift G full y) ↔ Walk (cost G) (k / 3) x y := by
  constructor
  · intro p
    have h := p.map (contract G full) (j := k / 3) (b := cost G) (by
      intro a b edge
      have e := full_cost G (contract G full a) (contract G full b)
      rw [lift_contract, lift_contract] at e
      omega)
    simpa using h
  · intro p
    exact p.map (lift G full) (by intro a b edge; rw [full_cost]; omega)

theorem full_connected (G : Graph V) (k : Nat) :
    ConnectedAt (expandedCost G (s := full)) k ↔ ConnectedAt (cost G) (k / 3) := by
  constructor
  · intro h x y; exact (full_walk G k x y).1 (h _ _)
  · intro h x y
    simpa using (full_walk G k _ _).2 (h (contract G full x) (contract G full y))

theorem full_cross (G : Graph V) (k : Nat) :
    CrossAt (expandedCost G (s := full)) k ↔ CrossAt (cost G) (k / 3) := by
  constructor
  · rintro (h | ⟨x,y,ne,edge⟩)
    · exact Or.inl ((full_connected G 0).1 h)
    · refine Or.inr ⟨contract G full x, contract G full y, ?_, ?_⟩
      · intro w; apply ne; simpa using (full_walk G 0 _ _).2 w
      · have e := full_cost G (contract G full x) (contract G full y)
        rw [lift_contract, lift_contract] at e
        omega
  · rintro (h | ⟨x,y,ne,edge⟩)
    · exact Or.inl ((full_connected G 0).2 h)
    · refine Or.inr ⟨lift G full x, lift G full y, ?_, ?_⟩
      · intro w; exact ne ((full_walk G 0 _ _).1 w)
      · rw [full_cost]; omega

private theorem least_scaled {P Q : Nat → Prop} (h : ∀ k, Q k ↔ P (k / 3)) {n} :
    LeastAt P n → LeastAt Q (3*n) := by
  rintro ⟨a,b⟩
  exact ⟨(h _).2 (by simpa using a), fun j hj hit => b (j/3) (by omega) ((h j).1 hit)⟩

theorem thresholds (G : Graph V) (a b : Nat)
    (ha : LeastAt (CrossAt (cost G)) a) (hb : LeastAt (ConnectedAt (cost G)) b) :
    LeastAt (CrossAt (expandedCost G (s := full))) (3*a) ∧
    LeastAt (ConnectedAt (expandedCost G (s := full))) (3*b) :=
  ⟨least_scaled (full_cross G) ha, least_scaled (full_connected G) hb⟩

/-- The numerical induction in Corollary 2.3. -/
theorem linear_growth (n b : Nat → Nat) (n0 : n 0 = 28) (b0 : b 0 = 6)
    (ns : ∀ r, n (r+1) = 3*n r) (bs : ∀ r, b (r+1) = 3*b r) (r : Nat) :
    n r = 28*3^r ∧ b r = 6*3^r ∧ 14*b r = 3*n r := by
  induction r with
  | zero => simp [n0,b0]
  | succ r ih =>
    rw [ns,bs,ih.1,ih.2.1,Nat.pow_succ]
    omega

end Truncation
end Tait
