/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PathIncidence
import JFlat.PathTransfer
import JFlat.PathSections
import JFlat.Embedded

/-! Proposition 5.1 at the level of page incidence. Count components
from the contacts of separately indexed page occurrences, index the
entries of the cell loop by compatible colorings, and evaluate them.
No finiteness restriction on the boundary labels is used. -/
namespace JFlat.Disk.Unbounded
noncomputable section
open Exhaust Cells Roots Topology

variable {w : Web} {b : Bool} {p : Path} {c : Paint} {K : Type} [Field K]

def Follows (w : Web) (p : Path) (c : Paint) (g : Piece w p → ℕ) :=
  ∀ i : Label w, g (outer p i) = hue c i.val

abbrev Coloring (w : Web) (p : Path) (c : Paint) := {g // Follows w p c g}

namespace Complete
variable (a : Complete w b p) (t : Tait w (hue c))

include a in
theorem page_color (g : Coloring w p c) (j : Page p) :
    g.val (inner w j) = hue c (band j).first := by
  have h : outer p (a.first j) = inner w j :=
    Quot.sound (Touches.attached (a.first j) j (List.mem_cons_self ..))
  rw [← h]
  exact g.property _

def restriction : Coloring w p c ≃ {g // Agrees w p c g} where
  toFun g := ⟨g.val ∘ a.pieces, g.property, by
    have ok : Passes p (hue c) := (a.page_extension t).mpr ⟨g.val,g.property,by
      intro f hf
      funext x
      obtain ⟨i,rfl⟩ := a.all_outer x
      exact (hf i).trans (g.property i).symm⟩
    exact (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ((a.accepts_iff t).mpr ok)).2)⟩
  invFun g := ⟨g.val ∘ a.pieces.symm,g.property.1⟩
  left_inv g := Subtype.ext (funext fun x => congrArg g.val (a.pieces.apply_symm_apply x))
  right_inv g := Subtype.ext (funext fun x => congrArg g.val (a.pieces.symm_apply_apply x))

/-- Each term of the actual cell traversal is indexed by one consistent
coloring of the page contact graph. -/
def index (ds : List ℕ) : Fin (record ds (readCells p c)).length ≃ Coloring w p c := by
  by_cases h : Passes p (hue c)
  · obtain ⟨g,hg,unique⟩ := Classical.indefiniteDescription _
      (show ∃ g, Follows w p c g ∧ ∀ f, Follows w p c f → f = g from (a.page_extension t).mp h)
    have one : (record ds (readCells p c)).length = 1 := by
      rw [a.read_cells t,sewn,ite_eq_left ((a.accepts_iff t).mpr h)]
      rfl
    refine ⟨fun _ => ⟨g,hg⟩,fun _ => ⟨0,by omega⟩,?_,fun y => Subtype.ext (unique _ y.property).symm⟩
    intro i
    exact Fin.ext (by simp; omega)
  · have no (x : Coloring w p c) : False :=
      (a.fails t h).1 ⟨_,(a.restriction t x).property⟩
    have empty : (record ds (readCells p c)).length = 0 := by
      rw [a.read_cells t,(a.fails t h).2]
      rfl
    have z (i : Fin (record ds (readCells p c)).length) : False :=
      Nat.not_lt_zero i.val (i.isLt.trans_eq empty)
    exact ⟨fun i => (z i).elim,fun x => (no x).elim,
      fun i => (z i).elim,fun x => (no x).elim⟩

include a t in
theorem entry (ds : List ℕ) :
    ∀ i, (record ds (readCells p c)).get i =
      ⟨euler p c 0,euler p c 1,euler p c 2,((p.flatMap dotLabels).map (hue c)).zip ds⟩ := by
  rw [a.read_cells t,sewn]
  by_cases h : accepts p c = true
  · rw [ite_eq_left h]
    intro i
    have z : i = ⟨0,by simp [record]⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    rfl
  · simp [record,h]

def incidence (ds : List ℕ) : Incidence w ⟨p,ds⟩ c (record ds (readCells p c)) where
  restriction := (a.index t ds).trans (a.restriction t)
  euler0 i := congrArg Term.c0 (a.entry t ds i)
  euler1 i := congrArg Term.c1 (a.entry t ds i)
  euler2 i := congrArg Term.c2 (a.entry t ds i)
  marks i := congrArg Term.dots (a.entry t ds i)

end Complete

def Specialization.term (s : Specialization K) (v : Term) : K :=
  s.inv 0 ^ v.c0 * s.inv 1 ^ v.c1 * s.inv 2 ^ v.c2 *
    (v.dots.map fun x => s.x x.1 ^ x.2).prod

theorem Specialization.sum_eq (s : Specialization K) (a : Complete w b p)
    (t : Tait w (hue c)) (ds : List ℕ) :
    ((record ds (readCells p c)).map s.term).sum = s.coordinate p c ds := by
  rw [a.read_cells t,Specialization.coordinate]
  cases h : sewn p c with
  | none => rfl
  | some u =>
    cases u
    rw [record,List.map_singleton,List.sum_singleton]
    rfl

/-- The same representative works for every dot word and specialization.
The local models and contact quotient are independent of the assignment. -/
theorem path_result (a : Complete w b p) :
    Nonempty (Facet w p ≃ Piece w p) ∧
    (∀ X : Piece w p, ∃ i : Label w, outer p i = X) ∧
    (∀ z ∈ p, ∃ q, model z = some q ∧ q.tile.pages ⊆ edges w ∧
      IsClosedEmbedding (PL.placement (K:=ℝ) q.tile) ∧
      PL.Polyhedral (Set.range (PL.placement (K:=ℝ) q.tile)) ∧
      ∀ x, PL.unit (PL.placement (K:=ℝ) q.tile x).2.2) ∧
    ∀ f, Tait w f → ∃ c, (∀ e ∈ edges w, hue c e = f e) ∧
      (Passes p f ↔ ∃! g, Follows w p c g) ∧
      (Passes p f ↔ ∀ z ∈ p, ∃ q, model z = some q ∧ q.fits c = true) ∧
      (Passes p f → ∀ z ∈ p, ∃ q, model z = some q ∧ ∀ k : Fin 3, Section c k q.tile) ∧
      readCells p c = sewn p c ∧
      ∀ ds ∈ dots (p.countP fun z => z.r.length == 2),
        let l := record ds (readCells p c)
        Nonempty (Fin l.length ≃ Coloring w p c) ∧
        Nonempty (Incidence w ⟨p,ds⟩ c l) ∧
        2 * (ds.sum : ℤ) - (euler p c 0 + euler p c 1 + euler p c 2) = (Word.mk p ds).deg ∧
        ∀ {K : Type} [Field K],
          (∀ r : Roots K, r.total l = r.val ((Word.mk p ds).value c)) ∧
          ∀ s : Specialization K,
            (Passes p f → (l.map s.term).sum = s.product c p ds) ∧
            (¬Passes p f → l = [] ∧ (l.map s.term).sum = 0) := by
  refine ⟨⟨a.pieces⟩,a.all_outer,a.flat_patches,?_⟩
  intro f t
  obtain ⟨c,read,tc,h⟩ := a.paint t
  refine ⟨c,read,h.trans (a.page_extension tc),h.trans (a.cells tc),
    (fun k => a.sections tc (h.mp k)),a.read_cells tc,?_⟩
  intro ds hd
  have n := (a.degree tc ds).2.trans (Spherical.Schedule.exponents hd).symm
  refine ⟨⟨a.index tc ds⟩,⟨a.incidence tc ds⟩,(a.degree tc ds).1,?_⟩
  intro K inst
  constructor
  · intro r
    rw [r.disk_sum,a.read_cells tc,r.weight]
  · intro s
    constructor
    · intro k
      exact (s.sum_eq a tc ds).trans (s.success a tc (h.mp k) ds n)
    · intro bad
      rw [a.read_cells tc,(a.fails tc (mt h.mpr bad)).2]
      exact ⟨rfl,rfl⟩

end
end JFlat.Disk.Unbounded
