/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PLFacets
import JFlat.RefinementLaw
import JFlat.RetainedCut

/-! A collared support with its polygonal singular set and dots.
The datatype also admits nonordinary singularities. The geometric
selection in the application is kept separate from registration. -/
namespace JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
noncomputable section
open Set Topology MarkedInput
open Rays (XYZ)
open scoped Classical
variable {w : Web} {V : View w}

structure Carrier (V : View w) where
  level : ℝ
  positive : 0 < level
  support : Piece
  poly : PL.Polyhedral support
  singular : Piece
  graph : Sweep.Wires singular
  inside : singular ⊆ support
  bounds : ∀ x ∈ support, 0 < PL.up x ∧ PL.up x ≤ level + 1
  product : ∀ u z, level ≤ z → z ≤ level + 1 →
    (PL.atLevel u z ∈ support ↔ u ∈ V.diagram)
  edge : ∀ u z, level < z → z ≤ level + 1 →
    (PL.atLevel u z ∈ support \ singular ↔ ∃ e ∈ edges w, rim V e u)
  dots : List (↥(support \ singular))
  distinct : dots.Nodup
  interior : ∀ x ∈ dots, PL.up x.val < level + 1

namespace Carrier
variable (A : Carrier V)

abbrev regular := A.support \ A.singular
theorem finite : Finite (Components A.regular) := Sweep.facets (Sweep.away A.poly A.graph)

def Legal (c : Paint) (f : Components A.regular → ℕ) :=
  (∀ i, f i < 3) ∧ (∀ x ∈ A.singular, ∀ k < 3, x ∈ nearColor f k) ∧
    ∀ e ∈ edges w, ∀ u, rim V e u → ∀ m : PL.atLevel u (A.level+1) ∈ A.regular,
      f (atom m) = hue c e

def enumerateLegal (c : Paint) : Σ n, Fin n ≃ {f // A.Legal c f} := by
  let _ := A.finite
  let label : {f // A.Legal c f} → Components A.regular → Fin 3 :=
    fun f i => ⟨f.val i,f.property.1 i⟩
  have inj : Function.Injective label :=
    fun _ _ e => Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))
  let _ := Finite.of_injective _ inj
  let _ := Fintype.ofFinite {f // A.Legal c f}
  exact ⟨_,(Fintype.equivFin _).symm⟩

def degree := 2 * (A.dots.length : ℤ) - 2 * Sweep.euler A.support - Sweep.euler A.singular

def body : Body V where
  height := A.level
  positive := A.positive
  support := A.support
  compact := (PL.Cone.uniform A.poly 0).1
  polyhedral := A.poly
  limits := A.bounds
  product := A.product
  regular := A.regular
  subset := sdiff_subset
  finite := A.finite
  marks := A.dots
  distinct := A.distinct
  interior := A.interior
  groups f := A.dots.map fun x => (f (atom x.property),1)
  grouped f := by
    induction A.dots with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons,List.flatMap_cons,← ih]; rfl
  legal := A.Legal
  count _ f k := Sweep.euler (band f.val (· ≠ k))
  labels c _ := A.enumerateLegal c
  degree := A.degree

theorem counted {c : Paint} (f : A.body.Color c) (k : ℕ) :
    Sweep.Measure 3 (Sweep.char (A.body.retained f k)) (A.body.count c f k) :=
  (Sweep.retained A.poly A.graph f.val k).count

theorem graded : A.body.Graded := by
  intro i hi a ha
  rw [Body.entries,dite_eq_left hi,Body.over] at ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  generalize (A.body.labels _ _).2 j = F
  have m := congrArg List.length (A.body.expanded F)
  simp only [List.length_map,List.length_flatMap,List.length_replicate] at m
  have r : (A.body.term F).mass = A.dots.length := m.symm
  rw [Roots.Term.weight,r]
  change 2 * (A.dots.length : ℤ) - (Sweep.euler (band F.val (· ≠ 0)) +
    Sweep.euler (band F.val (· ≠ 1)) + Sweep.euler (band F.val (· ≠ 2))) = A.degree
  erw [Sweep.triple A.poly A.graph A.inside F.val F.property.1 F.property.2.1,degree]
  ring

theorem trace (h : AtRim V) : A.body.Traced where
  top u := A.edge u (A.level+1) (by linarith) le_rfl
  nonempty := h.2.1
  agrees F := F.property.2.2
  three F := F.property.1

theorem collar : A.body.Collared := A.edge

def admitAt (h : AtRim V) : Body.Markable V := by
  refine ⟨A.body,A.trace h,A.graded,?_⟩
  obtain ⟨e,he⟩ := h.1
  obtain ⟨u,p⟩ := h.2.1 e he
  exact ⟨u,fun t lo hi => (A.edge u (A.level+t) (by linarith) (by linarith)).mpr ⟨e,he,p⟩⟩

end Carrier

structure Class where
  accepts : ∀ {w : Web} {V : View w}, Carrier V → Prop

def start (C : Class) : Testers := fun D => ∃ A : Carrier _, C.accepts A ∧ A.body = D.val

variable {a : Input} (G : Geometry a) {C : Class}

theorem enters (A : Carrier V) (h : C.accepts A) (k : AtRim V) :
    Registered (G.sources (start C)) A.body :=
  .initial (A.admitAt k) ⟨_,h,rfl⟩

theorem collared {D : Body V} (r : Registered (G.sources (start C)) D) : D.Collared := by
  induction r with
  | initial B m =>
    obtain ⟨A,_,e⟩ := m
    exact e ▸ A.collar
  | disk P u => exact fun s z lo hi => (disk_chart P _ u).collar z s lo.le hi
  | mark _ _ ih => exact ih
  | join P _ _ o _ h _ _ => exact P.collared o _ h

end
end JFlat.Disk.Spherical.Fixed.Ordinary.Cellular.Intrinsic
