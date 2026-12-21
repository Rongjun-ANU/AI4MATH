/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.MarkedSquares

/-! Enter an arbitrary additional half-foam by its stratified cellular
presentation. Each regular cell is labelled by its connected component.
Singular cells lie in every two-color surface. No basis, evaluation
vector, list of extensions or degree is input to this construction. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary
noncomputable section
open Set Topology Rays Radial Roots

namespace Tester
variable {α : Type}

/-- Count cells with multiplicity. A singular arc or vertex has value
`none`. Every two-cell belongs to a facet. -/
structure Cells (α : Type) where
  vertices : List (Option α)
  arcs : List (Option α)
  faces : List α

def leftIn (f : α → ℕ) (i : ℕ) : Option α → Bool
  | none => true
  | some a => f a != i

def count (l : List (Option α)) (f : α → ℕ) (i : ℕ) : ℤ := l.countP (leftIn f i)
def special (l : List (Option α)) : ℤ := l.countP Option.isNone

theorem total (l : List (Option α)) (f : α → ℕ) (ok : ∀ x, f x < 3) :
    count l f 0 + count l f 1 + count l f 2 = 2 * (l.length : ℤ) + special l := by
  induction l with
  | nil => simp [count,special]
  | cons a l ih =>
    unfold count special at *
    cases a with
    | none =>
      simp only [List.length_cons,List.countP_cons,leftIn,Option.isNone_none,↓reduceIte]
      omega
    | some x =>
      have col : f x = 0 ∨ f x = 1 ∨ f x = 2 := by have := ok x; omega
      rcases col with h|h|h <;> simp [leftIn,h] <;> omega

namespace Cells
variable (G : Cells α)

def chi : ℤ := (G.vertices.length : ℤ) - G.arcs.length + G.faces.length
def singular : ℤ := special G.vertices - special G.arcs
def retain (f : α → ℕ) (i : ℕ) :=
  count G.vertices f i - count G.arcs f i + count (G.faces.map some) f i

theorem degree (f : α → ℕ) (ok : ∀ x, f x < 3) :
    G.retain f 0 + G.retain f 1 + G.retain f 2 = 2 * G.chi + G.singular := by
  have a := total G.vertices f ok
  have b := total G.arcs f ok
  have c := total (G.faces.map some) f ok
  have empty : special (G.faces.map some) = 0 := by
    simp [special,List.countP_map,Function.comp_def]
  rw [empty,List.length_map] at c
  unfold retain chi singular
  omega

end Cells
end Tester

variable {w : Web} {V : View w}

structure Tester (V : View w) where
  height : ℝ
  positive : 0 < height
  support : Set XYZ
  compact : IsCompact support
  polyhedral : PL.Polyhedral support
  limits : ∀ x ∈ support, 0 < PL.up x ∧ PL.up x ≤ height + 1
  product : ∀ u z, height ≤ z → z ≤ height + 1 →
    (PL.atLevel u z ∈ support ↔ u ∈ V.diagram)
  regular : Set XYZ
  subset : regular ⊆ support
  finite : Finite (Components regular)
  openEdge : ∀ u z, height < z → z ≤ height + 1 →
    (PL.atLevel u z ∈ regular ↔ ∃ e ∈ edges w, rim V e u)
  marks : List (↥regular)
  distinct : marks.Nodup
  interior : ∀ x ∈ marks, PL.up x.val < height + 1
  seams : Set (Components regular × Components regular × Components regular)
  cells : Tester.Cells (Components regular)

namespace Tester
variable (D : Tester V)

def Legal (c : Paint) (f : Components D.regular → ℕ) :=
  (∀ i, f i < 3) ∧
  (∀ t ∈ D.seams, (f t.1,f t.2.1,f t.2.2) ∈ permutations3) ∧
  ∀ e ∈ edges w, ∀ u, rim V e u → ∀ m : PL.atLevel u (D.height + 1) ∈ D.regular,
    f (atom m) = hue c e

def colorings (c : Paint) : Σ n, Fin n ≃ {f // D.Legal c f} := by
  classical
  let _ := D.finite
  let code : {f // D.Legal c f} → Components D.regular → Fin 3 :=
    fun f i => ⟨f.val i,f.property.1 i⟩
  have h : Function.Injective code := by
    intro f g eq
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun eq i))
  let _ := Finite.of_injective code h
  let _ := Fintype.ofFinite {f // D.Legal c f}
  exact ⟨_,(Fintype.equivFin _).symm⟩

def body : Body V where
  height := D.height
  positive := D.positive
  support := D.support
  compact := D.compact
  polyhedral := D.polyhedral
  limits := D.limits
  product := D.product
  regular := D.regular
  subset := D.subset
  finite := D.finite
  marks := D.marks
  distinct := D.distinct
  interior := D.interior
  groups f := D.marks.map fun x => (f (atom x.property),1)
  grouped f := by
    induction D.marks with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons,List.flatMap_cons,← ih]; rfl
  legal := D.Legal
  count _ f := D.cells.retain f.val
  labels c _ := D.colorings c
  degree := 2 * (D.marks.length : ℤ) - 2 * D.cells.chi - D.cells.singular

theorem graded : D.body.Graded := by
  intro i hi a ha
  rw [Body.entries,dite_eq_left hi,Body.over] at ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  generalize (D.body.labels _ _).2 j = F
  have m := congrArg List.length (D.body.expanded F)
  simp only [List.length_map,List.length_flatMap,List.length_replicate] at m
  have count : (D.body.term F).mass = D.marks.length := m.symm
  rw [Term.weight,count]
  change 2 * (D.marks.length : ℤ) - (D.cells.retain F.val 0 + D.cells.retain F.val 1 +
    D.cells.retain F.val 2) = 2 * (D.marks.length : ℤ) - 2 * D.cells.chi - D.cells.singular
  rw [D.cells.degree F.val F.property.1]
  ring

theorem trace (h : AtRim V) : D.body.Traced where
  top u := D.openEdge u (D.height + 1) (by linarith) le_rfl
  nonempty := h.2.1
  agrees F := F.property.2.2
  three F := F.property.1

def place (h : AtRim V) : Body.Markable V := by
  refine ⟨D.body,D.trace h,D.graded,?_⟩
  obtain ⟨e,he⟩ := h.1
  obtain ⟨u,p⟩ := h.2.1 e he
  exact ⟨u,fun t lo hi => (D.openEdge u (D.height + t) (by linarith) (by linarith)).mpr ⟨e,he,p⟩⟩

end Tester
end
end JFlat.Disk.Spherical.Fixed.Ordinary
