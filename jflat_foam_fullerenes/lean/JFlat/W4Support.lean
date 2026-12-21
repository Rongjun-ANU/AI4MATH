/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.W4Orthogonal
import JFlat.CutSamples

/-! A nonzero observation of a *single* generator in degree −5 forces
three nonzero coordinates on that same generator. Orthogonality is
checked against sums of all the terms of each unmodified disk row. -/
namespace JFlat.Disk.MarkedInput.CutTests.Oblique
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary Spherical.Fixed.Ordinary.Sewn
open W4Index Family.ClosedLaw Scalar64 Unbounded

variable {w : Web} {V : View w} {C : Ordinary.Family V}
  (L : C.ClosedLaw roots) (x : C.Generator)

def vectorAtOne (x : C.Generator) : Points.V :=
  fun i => roots.entriesOf x.val.entries i.val

theorem observe_unit (n : (enumerate w).size = 180) (y : C.Generator) :
    dotProduct (vectorAtOne x) (vectorAtOne y) = Points.bits (unitValue (L.poly x y)) := by
  have h := unit L x y
  rw [n,Stars.dot] at h
  exact h.symm

theorem vanishing (n : (enumerate w).size = 180) (e : vectorAtOne x = 0) :
    L.boundary.classOf (L.boundary.gen x) = 0 := by
  apply L.boundary.inspect_injective
  rw [map_zero,JFlat.Boundary.inspect_class,L.boundary.close_gen x]
  funext (y : C.Generator)
  change L.poly x y 0 = 0
  have h := observe_unit L x n y
  rw [e,zero_dotProduct,← map_zero Points.bits] at h
  have z := Points.bits.injective h.symm
  rw [constant_term (L.homogeneous x y),z]
  simp

include L in
theorem off_weight (n : (enumerate w).size = 180) (y : C.Generator)
    (h : ∀ k : ℕ, x.val.degree + y.val.degree ≠ 6 * (k : ℤ)) :
    dotProduct (vectorAtOne x) (vectorAtOne y) = 0 := by
  have z : L.poly x y = 0 :=
    Finsupp.ext fun k => by
      by_contra bad
      exact h k (L.homogeneous x y k bad)
  rw [observe_unit L x n y,z]
  simp [unitValue]

variable {t s e : Frame} {z : WResult} {X : View t.input.web[0]!}
  {A : Ordinary.Family X} (R : Rows t 0 180) (inc : Contains A R)
  (law : A.ClosedLaw roots)

theorem row_sum (n : t.input.colors[0]!.size = 180) (i : Fin 180) :
    Stars.rows t i = (((law.place R inc).pieces i).map
      (fun y : A.Generator => vectorAtOne y)).sum := by
  funext j
  have l : j.val < t.input.colors[0]!.size := n.symm ▸ j.isLt
  have q : j.val < (enumerate t.input.web[0]!).size := R.colors ▸ l
  change roots.entries (t.v 0 i.val) j.val = _
  rw [R.observe,(roots.observe t 0 _).2 _ l,Roots.coordinates,Roots.valueSum,R.colors]
  conv_lhs => rw [← List.attach_map_subtype_val (t.original 0 i.val).terms,List.map_map]
  have apply_sum (l : List Points.V) :
      l.sum j = (l.map (fun y => y j)).sum := by
    induction l with
    | nil => simp
    | cons y l ih => simp [ih]
  rw [Placed.pieces,apply_sum]
  erw [List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  change roots.fieldValue u.val.dots (sewn u.val.path _) =
    roots.entriesOf ((R.supported i).exhibit X u).entries j.val
  rw [exhibit_entries _ _ _ _ _ q,cube_coordinate]
  exact (roots.weight u.val _).symm

include R inc law in
theorem row_orthogonal (n : t.input.colors[0]!.size = 180) (d : Data t z)
    (h : Stars.Facts t) (v : A.Generator) (deg : v.val.degree = -5)
    (i : Fin 180) (ne : i ≠ last) :
    dotProduct (vectorAtOne v) (Stars.rows t i) = 0 := by
  have dim : (enumerate t.input.web[0]!).size = 180 := by rwa [← R.colors]
  have all (l : List A.Generator) (wt : ∀ y ∈ l, y.val.degree = degree t 0 i) :
      dotProduct (vectorAtOne v) (l.map (fun y => vectorAtOne y)).sum = 0 := by
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.map_cons,List.sum_cons,dotProduct_add,ih (fun a u => wt a (List.mem_cons_of_mem _ u)),
        add_zero]
      exact off_weight law v dim y (by rw [deg,wt y List.mem_cons_self]; exact h.off i ne)
  rw [row_sum R inc law n]
  apply all
  intro y hy
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
  change ((R.supported i).exhibit X u).degree = (t.v 0 i.val).degree
  rw [Supported.exhibit_degree,R.observe]
  change u.val.deg = (t.original 0 i.val).deg
  rw [Expression.deg,(entry d.a i i).1]
  simpa using (valid_terms (R.supported i).valid u.property).2.2

end
end JFlat.Disk.MarkedInput.CutTests.Oblique
