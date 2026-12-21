import Tait.Truncation
import Tait.NanotubeConnectivity

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Single bicoloured cycles and global colour orbits under partial truncation. -/

namespace ParityTunneling.Truncation
open Tait Tait.Truncation
open Tait.Nanotube.Connectivity (Path)

def localFrame (cell : Cell) (i : Port) : Frame :=
  match cell with
  | .star f => f
  | .triangle a b c => (⟨a,b,c⟩ : Triple Frame).get i

def rot (s : Bool) (i : Port) (f : Frame) := localFrame (insert s f) i

private theorem rot_relabel : ∀ s i σ f, rot s i (permute σ f) = permute σ (rot s i f) := by decide
private theorem rot_injective : ∀ s i f g, rot s i f = rot s i g → f = g := by decide

/-- A retained vertex has index zero. An expanded vertex has three distinct
corners numbered by the corresponding external edge port. -/
abbrev Point {V : Type} (s : V → Bool) := (v : V) × {i : Port // s v = true ∨ i = 0}

def attach (s : V → Bool) (v : V) (i : Port) : Point s :=
  if h : s v = true then ⟨v,i,Or.inl h⟩ else ⟨v,0,Or.inr rfl⟩

theorem attach_fst (s : V → Bool) (v : V) (i : Port) : (attach s v i).1 = v := by
  unfold attach; split <;> rfl

theorem attach_self {s : V → Bool} (p : Point s) : attach s p.1 p.2.val = p := by
  obtain ⟨v,i,h⟩ := p
  by_cases hv : s v = true
  · simp [attach, hv]
  · obtain eq := h.resolve_left hv
    subst i
    simp [attach,hv]

def baseEdge (G : Graph V) (x : V → Frame) (o : Color) (v w : V) : Prop :=
  ∃ i j, G.join v i w j ∧ (colors (x v)).get i ≠ o

def next (i : Port) : Port := i+1

/-- The edge from corner i to its successor is the second edge in the
local cyclic order at i, exactly as in the triangle insertion. -/
abbrev rim (f : Frame) (o : Color) (i j : Port) : Prop :=
  (j = next i ∧ (colors (rot true i f)).b ≠ o) ∨
  (i = next j ∧ (colors (rot true j f)).b ≠ o)

private theorem triangle_connected : ∀ (f : Frame) (o : Color) (i j : Port),
    i=j ∨ rim f o i j ∨ ∃ k : Port, rim f o i k ∧ rim f o k j := by decide

inductive expandedEdge (G : Graph V) (s : V → Bool) (x : V → Frame) (o : Color) :
    Point s → Point s → Prop
  | external {v w i j} (edge : G.join v i w j) (active : (colors (x v)).get i ≠ o) :
      expandedEdge G s x o (attach s v i) (attach s w j)
  | internal (v : V) (expanded : s v = true) {i j} (active : rim (x v) o i j) :
      expandedEdge G s x o (attach s v i) (attach s v j)

private theorem in_fibre (G : Graph V) (s : V → Bool) (x : V → Frame) (o : Color)
    (v : V) (i j : Port) : Path (expandedEdge G s x o) (attach s v i) (attach s v j) := by
  by_cases h : s v = true
  · rcases triangle_connected (x v) o i j with rfl | e | ⟨k,e,e'⟩
    · exact .refl _
    · exact .edge (.internal _ h e)
    · exact .trans (.edge (.internal _ h e)) (.edge (.internal _ h e'))
  · simp only [attach, dite_eq_right h]; exact .refl _

private theorem reach_iff (G : Graph V) (s : V → Bool) (x : V → Frame) (o : Color)
    (p q : Point s) :
    Path (expandedEdge G s x o) p q ↔ Path (baseEdge G x o) p.1 q.1 := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl _
    | edge e =>
      cases e with
      | external edge active => simp only [attach_fst]; exact .edge ⟨_,_,edge,active⟩
      | internal => simp only [attach_fst]; exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih jh => exact .trans ih jh
  · have lift_path {v w} (path : Path (baseEdge G x o) v w) :
        ∀ i j, Path (expandedEdge G s x o) (attach s v i) (attach s w j) := by
      induction path with
      | refl v => exact in_fibre G s x o v
      | @edge v w e =>
        obtain ⟨a,b,edge,active⟩ := e
        intro i j
        exact .trans (in_fibre G s x o v i a)
          (.trans (.edge (.external edge active)) (in_fibre G s x o w b j))
      | symm _ ih => exact fun i j => .symm (ih j i)
      | trans _ _ ih jh => exact fun i j => .trans (ih i 0) (jh 0 j)
    intro h
    simpa only [attach_self] using lift_path h p.2.val q.2.val

/-- Swapping the two colours other than o, in the frame numbering of Paper I. -/
private def swap (o : Color) : Frame := (⟨1,5,2⟩ : Triple Frame).get o

def Move {A : Type} (edge : Color → A → A → Prop) (x y : A → Frame) : Prop :=
  ∃ o r, (∀ v, Path (edge o) r v → y v = permute (swap o) (x v)) ∧
         (∀ v, ¬Path (edge o) r v → y v = x v)

private def field (s : V → Bool) (x : V → Frame) (p : Point s) := rot (s p.1) p.2.val (x p.1)

private theorem move_iff (G : Graph V) (s : V → Bool) (x y : V → Frame) :
    Move (expandedEdge G s x) (field s x) (field s y) ↔ Move (baseEdge G x) x y := by
  constructor
  · rintro ⟨o,r,h,k⟩
    refine ⟨o,r.1,?_,?_⟩
    · intro v hv
      let p := attach s v 0
      have pv : p.1 = v := attach_fst _ _ _
      have e := h p ((reach_iff G s x o r p).2 (pv.symm ▸ hv))
      unfold field at e
      rw [←rot_relabel] at e
      simpa only [pv] using rot_injective _ _ _ _ e
    · intro v hv
      let p := attach s v 0
      have pv : p.1 = v := attach_fst _ _ _
      have e := k p (fun path => hv (pv ▸ (reach_iff G s x o r p).1 path))
      simpa only [pv] using rot_injective _ _ _ _ e
  · rintro ⟨o,r,h,k⟩
    let root := attach s r 0
    have hr : root.1 = r := attach_fst _ _ _
    refine ⟨o,root,?_,?_⟩
    · intro p hp
      have old := (reach_iff G s x o root p).1 hp
      rw [hr] at old
      simp only [field,h _ old,rot_relabel]
    · intro p hp
      have old : ¬Path (baseEdge G x o) r p.1 := fun path =>
        hp ((reach_iff G s x o root p).2 (hr.symm ▸ path))
      simp only [field,k _ old]

def SameOrbit {A : Type} (x y : A → Frame) : Prop := ∃ σ, ∀ a, y a = permute σ (x a)

private theorem orbit_iff (s : V → Bool) (x y : V → Frame) :
    SameOrbit (field s x) (field s y) ↔ SameOrbit x y := by
  constructor
  · rintro ⟨σ,h⟩
    refine ⟨σ,fun v => ?_⟩
    let p := attach s v 0
    have pv : p.1 = v := attach_fst _ _ _
    have e := h p
    unfold field at e
    rw [←rot_relabel] at e
    simpa only [pv] using rot_injective _ _ _ _ e
  · rintro ⟨σ,h⟩
    exact ⟨σ, fun p => by simp only [field, h, rot_relabel]⟩

/-- Simple Kempe adjacency on colour orbits, tested on representatives. -/
def OrbitAdjacent {A : Type} (edge : Color → A → A → Prop) (x y : A → Frame) : Prop :=
  ¬ SameOrbit x y ∧ ∃ σ, Move edge x (fun v => permute σ (y v))

def originalAdjacent (G : Graph V) (x y : Coloring G) :=
  OrbitAdjacent (baseEdge G x.val) x.val y.val

def readAt {G : Graph V} {s : V → Bool} (x : Expanded G s) (p : Point s) :=
  localFrame (x.val p.1) p.2.val

def truncatedAdjacent (G : Graph V) (s : V → Bool) (x y : Expanded G s) :=
  OrbitAdjacent (expandedEdge G s (contract G s x).val) (readAt x) (readAt y)

/-- Lemma 3.1(1). The colouring bijection is equivariant on global orbits
and preserves and reflects a single nontrivial Kempe switch. -/
theorem partial_kempe_isomorphism (G : Graph V) (s : V → Bool) :
    (∀ x, contract G s (lift G s x) = x) ∧ (∀ y, lift G s (contract G s y) = y) ∧
    ∀ x y : Coloring G,
      (SameOrbit (readAt (lift G s x)) (readAt (lift G s y)) ↔ SameOrbit x.val y.val) ∧
      (truncatedAdjacent G s (lift G s x) (lift G s y) ↔ originalAdjacent G x y) := by
  refine ⟨contract_lift G s,lift_contract G s,fun x y => ⟨orbit_iff s x.val y.val,?_⟩⟩
  simp only [truncatedAdjacent,contract_lift,originalAdjacent,OrbitAdjacent]
  change (¬SameOrbit (field s x.val) (field s y.val) ∧ _) ↔ _
  rw [orbit_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro σ
  have eq : (fun p => permute σ (field s y.val p)) = field s (fun v => permute σ (y.val v)) := by
    funext p; exact (rot_relabel _ _ _ _).symm
  change Move (expandedEdge G s x.val) (field s x.val) (fun p => permute σ (field s y.val p)) ↔ _
  rw [eq]
  exact move_iff _ _ _ _

def positiveVertices : Cell → Nat
  | .star f => (positive f).toNat
  | .triangle a b c => (positive a).toNat + (positive b).toNat + (positive c).toNat

private theorem cell_sign : ∀ (b : Bool) (f : Frame),
    (positiveVertices (insert b f) + b.toNat) % 4 = (positive f).toNat % 4 := by decide

private theorem signs_sum (vs : List V) (s : V → Bool) (x : V → Frame) :
    ((vs.map (fun v => positiveVertices (insert (s v) (x v)))).sum + (vs.filter s).length) % 4 =
    (vs.map (fun v => (positive (x v)).toNat)).sum % 4 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h := cell_sign (s v) (x v)
    cases e : s v <;> simp [e] at h ⊢ <;> omega

/-- Lemma 3.1(2,3), including the parity shift when an arbitrary subset of
vertices is expanded. Both sides count the positive local rotations. -/
theorem parity_and_branching (G : Graph V) (s : V → Bool) (x y : Coloring G) :
    ((G.vertices.map fun v => positiveVertices ((lift G s x).val v)).sum +
        (G.vertices.filter s).length) % 4 =
      (G.vertices.map fun v => (positive (x.val v)).toNat).sum % 4 ∧
    expandedCost G (lift G s x) (lift G s y) = cost G x y +
      2 * ((G.vertices.filter s).map fun v => branch (x.val v) (y.val v)).sum :=
  ⟨signs_sum _ _ _,insertion_cost G s x y⟩

end ParityTunneling.Truncation
