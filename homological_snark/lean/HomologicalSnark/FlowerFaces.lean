import HomologicalSnark.FlowerRank

/-! The mod-two face boundary and cellular homology of a Flower graph. An edge carries
its two incident faces, in either order. At a vertex the three corners make a triangle
in the dual, allowing repeated face labels and arbitrary edge twists.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.FlowerCells.Cellular

set_option maxHeartbeats 2000000

abbrev Side (F : Type) := F × F
def cut (u : F → Bool) (p : Side F) := u p.1 ^^ u p.2
def Mono (u : F → Bool) (v : Bool) (p : Side F) := u p.1 = v ∧ u p.2 = v
def SameSide (p q : Side F) := p = q ∨ p = (q.2,q.1)
def Triangle (p q r : Side F) := ∃ a b c, SameSide p (a,b) ∧ SameSide q (b,c) ∧ SameSide r (c,a)

theorem triangle_parity (u : F → Bool) {p q r} (h : Triangle p q r) :
    (cut u p ^^ cut u q ^^ cut u r) = false := by
  obtain ⟨a,b,c,hp,hq,hr⟩ := h
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> rcases hr with rfl|rfl <;>
    simp only [cut] <;> cases u a <;> cases u b <;> cases u c <;> rfl

private theorem triangle_mono (u : F → Bool) {p q r} (h : Triangle p q r)
    (eqQ : cut u q = false) (eqR : cut u r = false) :
    Mono u (u r.1) p ∧ Mono u (u r.1) q ∧ Mono u (u r.1) r := by
  have eq : ∀ a b : Bool, (a ^^ b) = false ↔ a = b := by decide
  obtain ⟨a,b,c,hp,hq,hr⟩ := h
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> rcases hr with rfl|rfl <;>
    simp only [cut,Mono,eq] at * <;> grind

structure Sides (F : Type) where
  b : Side F
  c : Side F
  d : Side F

structure Petal (F : Type) where
  link : Sides F
  spoke : Sides F

def pack (b c d : Bool) : Link := BitVec.ofBoolListLE [d,c,b]
def Sides.eval (s : Sides F) (u : F → Bool) := pack (cut u s.b) (cut u s.c) (cut u s.d)
def Sides.swap (s : Sides F) : Sides F := ⟨s.b,s.d,s.c⟩
def Petal.eval (p : Petal F) (u : F → Bool) : Cell := ⟨p.link.eval u,p.spoke.eval u⟩
def Petal.labels (p : Petal F) : List F :=
  [p.link.b,p.link.c,p.link.d,p.spoke.b,p.spoke.c,p.spoke.d].flatMap (fun e => [e.1,e.2])

structure Corners (s : Sides F) (p : Petal F) : Prop where
  centre : Triangle p.spoke.b p.spoke.c p.spoke.d
  b : Triangle s.b p.link.b p.spoke.b
  c : Triangle s.c p.link.c p.spoke.c
  d : Triangle s.d p.link.d p.spoke.d

def Glued (s : Sides F) : List (Petal F) → Sides F → Prop
  | [], t => s = t
  | p :: ps, t => Corners s p ∧ Glued p.link ps t

structure FaceMap (k : Nat) (F : Type) where
  petals : List (Petal F)
  count : petals.length = k
  start : Sides F
  vertices : Glued start petals start.swap
  covers : ∀ f, ∃ p ∈ petals, f ∈ p.labels

private theorem local_cycle {s : Sides F} {p : Petal F} (h : Corners s p) (u : F → Bool) :
    cycleAt (s.eval u) (p.eval u) := by
  have rule : ∀ a b c d e f g h i : Bool, (g ^^ h ^^ i) = false →
      (a ^^ d ^^ g) = false → (b ^^ e ^^ h) = false → (c ^^ f ^^ i) = false →
      cycleAt (pack a b c) ⟨pack d e f,pack g h i⟩ := by unfold cycleAt; decide
  exact rule _ _ _ _ _ _ _ _ _ (triangle_parity u h.centre)
    (triangle_parity u h.b) (triangle_parity u h.c) (triangle_parity u h.d)

def FaceMap.boundary (M : FaceMap k F) (u : F → Bool) :=
  M.petals.map (fun p => p.eval u)

theorem boundary_cycle (M : FaceMap k F) (u : F → Bool) : Cycle (M.boundary u) := by
  have path {s t : Sides F} {ps : List (Petal F)} (h : Glued s ps t) :
      Trail cycleAt (s.eval u) (ps.map (fun p => p.eval u)) (t.eval u) := by
    induction ps generalizing s with
    | nil => exact congrArg (fun v : Sides F => v.eval u) h
    | cons p ps ih => exact ⟨local_cycle h.1 u,ih h.2⟩
  have swap : ∀ b c d : Bool, pack b d c = seam (pack b c d) := by decide
  exact ⟨M.start.eval u, (swap _ _ _) ▸ path M.vertices⟩

private theorem pack_zero : ∀ b c d, pack b c d = 0 ↔ b = false ∧ c = false ∧ d = false := by decide

private theorem monochromatic {s : Sides F} {p : Petal F} (h : Corners s p) (u : F → Bool)
    (link : p.link.eval u = 0) (spoke : p.spoke.eval u = 0) :
    u p.link.b.1 = u s.b.1 ∧ ∀ f ∈ p.labels, u f = u s.b.1 := by
  obtain ⟨lb,lc,ld⟩ := (pack_zero _ _ _).mp link
  obtain ⟨sb,sc,sd⟩ := (pack_zero _ _ _).mp spoke
  obtain ⟨cb,cc,cd⟩ := triangle_mono u h.centre sc sd
  obtain ⟨ib,ob,bs⟩ := triangle_mono u h.b lb sb
  obtain ⟨_,oc,cs⟩ := triangle_mono u h.c lc sc
  obtain ⟨_,od,ds⟩ := triangle_mono u h.d ld sd
  simp only [Mono] at *
  refine ⟨ob.1.trans ib.1.symm,?_⟩
  intro f hf
  simp [Petal.labels] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h <;> subst f <;> grind

/-- The kernel of the face boundary consists exactly of constant face coefficients.
Connectivity follows from the corner triangles and the chain of b-links. -/
theorem boundary_zero_iff_constant (M : FaceMap k F) (u : F → Bool) :
    ¬ Nonzero (M.boundary u) ↔ ∀ a b, u a = u b := by
  constructor
  · intro zero
    have path {s t : Sides F} {ps : List (Petal F)} (h : Glued s ps t)
        (z : ∀ p ∈ ps, p.link.eval u = 0 ∧ p.spoke.eval u = 0) :
        ∀ p ∈ ps, ∀ f ∈ p.labels, u f = u s.b.1 := by
      induction ps generalizing s with
      | nil => simp
      | cons p ps ih =>
        obtain ⟨zl,zs⟩ := z p (by simp)
        obtain ⟨same,all⟩ := monochromatic h.1 u zl zs
        intro q hq f hf
        rcases List.mem_cons.mp hq with rfl|ht
        · exact all f hf
        · exact (ih h.2 (fun q hq => z q (by simp [hq])) q ht f hf).trans same
    have z (p) (hp : p ∈ M.petals) : p.link.eval u = 0 ∧ p.spoke.eval u = 0 := by
      have no := fun h => zero ⟨p.eval u,List.mem_map_of_mem hp,h⟩
      exact ⟨Classical.byContradiction (fun h => no (.inl h)),Classical.byContradiction (fun h => no (.inr h))⟩
    have all (a) : u a = u M.start.b.1 := by
      obtain ⟨p,hp,ha⟩ := M.covers a
      exact path M.vertices z p hp a ha
    exact fun a b => (all a).trans (all b).symm
  · intro c
    rintro ⟨x,hx,h⟩
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    have z (p : Side F) : cut u p = false := by simp [cut,c p.1 p.2]
    have zero (s : Sides F) : s.eval u = 0 := (pack_zero _ _ _).mpr ⟨z _,z _,z _⟩
    exact h.elim (fun h => h (zero _)) (fun h => h (zero _))

private theorem cut_add (u v : F → Bool) (s : Side F) :
    cut (fun f => u f ^^ v f) s = (cut u s ^^ cut v s) := by
  simp only [cut]; cases u s.1 <;> cases v s.1 <;> cases u s.2 <;> cases v s.2 <;> rfl

theorem eval_add (u v : F → Bool) (p : Petal F) :
    p.eval (fun f => u f ^^ v f) = cellXor (p.eval u) (p.eval v) := by
  have packed : ∀ a b c d e f, pack (a ^^ d) (b ^^ e) (c ^^ f) = pack a b c ^^^ pack d e f := by decide
  simp only [Petal.eval,Sides.eval,cellXor,cut_add,packed]

theorem boundary_add (M : FaceMap k F) (u v : F → Bool) :
    M.boundary (fun f => u f ^^ v f) = edgeXor (M.boundary u) (M.boundary v) := by
  unfold FaceMap.boundary
  induction M.petals with
  | nil => rfl
  | cons p ps ih => exact congr (congrArg List.cons (eval_add u v p)) ih

end HomologicalSnark.FlowerCells.Cellular
