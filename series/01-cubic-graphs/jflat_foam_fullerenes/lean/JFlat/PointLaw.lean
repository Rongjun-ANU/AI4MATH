/- Jflat Foam Fullerenes
   Gemini 4 Neon, GPT 6.3 Astra and Igniz -/
import JFlat.PointScalar
import JFlat.W4Evaluations
import JFlat.OrdinaryStack

/-! The common external polynomial of a closed stack is expanded as
a list of monomials over the binary field. Specialize in Lean. Only
monomials supported on E₃ survive the one-variable substitution. -/
namespace JFlat.Disk.Points
noncomputable section
open Spherical.Fixed Spherical.Fixed.Ordinary W4Index

def bits : F →+* K where
  toFun := binary
  map_zero' := by simp [binary]
  map_one' := by simp [binary]
  map_add' := by
    intro a b
    exact (Scalar64.roots.bit_sum a b).symm
  map_mul' := by
    intro a b
    rcases Integral.binary a with rfl|rfl <;> rcases Integral.binary b with rfl|rfl <;>
      simp [binary]

def project : List Vertex → (ℕ →₀ F)
  | [] => 0
  | a :: q => (if a.1 = 0 ∧ a.2.1 = 0 then Finsupp.single a.2.2 1 else 0) + project q

theorem graded {q : List Vertex} {d : ℤ} (h : ∀ a ∈ q, wt a = d) :
    Homogeneous (project q) d := by
  induction q with
  | nil => simp [Homogeneous,project]
  | cons a l ih =>
    have e := h a (List.mem_cons_self ..)
    unfold wt at e
    intro k hk
    have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) k
    by_cases t : project l k = 0
    · simp only [project,Finsupp.add_apply,t,add_zero] at hk
      split at hk
      · rw [Finsupp.single_apply] at hk
        split at hk <;> first | contradiction | omega
      · exact False.elim (hk rfl)
    · exact tail t

theorem at_unit (q : List Vertex) : bits (unitValue (project q)) = valueAt y.symm q := by
  rw [parameters.2.1]
  induction q with
  | nil => simp [project,valueAt,unitValue]
  | cons a q ih =>
    rw [project,show ∀ b c : ℕ →₀ F, unitValue (b+c) = unitValue b + unitValue c from
        fun b c => map_add _ b c,map_add,ih]
    by_cases ha : a.1 = 0 <;> by_cases hb : a.2.1 = 0 <;>
      simp [valueAt,ha,hb,unitValue,Finsupp.linearCombination_single]

theorem at_origin (q : List Vertex) : bits (project q 0) = valueAt (0,0,0) q := by
  induction q with
  | nil => simp [project,valueAt]
  | cons a q ih =>
    rw [project,Finsupp.add_apply,map_add,ih]
    by_cases ha : a.1 = 0 <;> by_cases hb : a.2.1 = 0 <;> by_cases hc : a.2.2 = 0 <;>
      simp [valueAt,ha,hb,hc]

variable {w : Web} {D : View w} (C : Ordinary.Family D)

/-- The closed-foam input of KR Theorem 2.17 and Proposition 2.20.
The same homogeneous expansion is evaluated at both regular triples.
Only closed colorings occur in this input. -/
structure Expansion where
  monomials : C.Generator → C.Generator → List Vertex
  weight : ∀ a b, ∀ u ∈ monomials a b, wt u = a.val.degree + b.val.degree
  even : ∀ a b, ∀ u ∈ C.observed a b, u.even
  value : ∀ a b, ∀ p : Point, p = x ∨ p = y →
    ((C.observed a b).map p.closed).sum = valueAt p.symm (monomials a b)

namespace Expansion
variable {C} (P : Expansion C)

def law : C.ClosedLaw Scalar64.roots where
  poly a b := project (P.monomials a b)
  parity a b f := P.even a b _ (List.mem_map.mpr ⟨f,Stack.occurs _ _ _ _ _ f,rfl⟩)
  homogeneous a b := graded (P.weight a b)
  value a b := by
    change _ = bits (unitValue (project (P.monomials a b)))
    rw [at_unit,← P.value a b y (.inr rfl)]
    rw [show y.closed = Scalar64.roots.closedTerm from funext closed_y]

def observe (C : Ordinary.Family D) (p : Point) (a : C.Generator) := vector p a.val.entries

theorem observed (dim : (enumerate w).size = 180) (a b : C.Generator)
    (p : Point) (hp : p = x ∨ p = y) :
    dotProduct (observe C p a) (observe C p b) = valueAt p.symm (P.monomials a b) := by
  have reg : p.regular := hp.elim (fun e => e.symm ▸ parameters.2.2.1)
    (fun e => e.symm ▸ parameters.2.2.2)
  rw [← P.value a b p hp]
  apply split reg _ _ _ (P.even a b)
  rw [Ordinary.Family.observed,Stack.observed_eq _ _ _ _ _ C.double,dim]

end Expansion
end
end JFlat.Disk.Points
