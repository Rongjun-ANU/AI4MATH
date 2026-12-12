import HomologicalSnark.LatticeGluing

/-! Back substitution with private edge coordinates for matching vectors.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.MatchingPivots
open Presentation CutDecomposition

abbrev Active (G : Presentation m) := {e : Fin m // incident G.stars e}
abbrev Row (G : Presentation m) := BitVec m × Active G

def indicator (G : Presentation m) (x : BitVec m) (e : Active G) : ℝ :=
  if x.getLsbD e.val.val then 1 else 0

private def columns (G : Presentation m) (rows : List (Row G)) : Set (Active G → ℝ) :=
  {v | ∃ r ∈ rows, indicator G r.1 = v}

/-- In elimination order the pivot edge belongs to its matching and is absent
from every subsequent matching. -/
def PrivatePivots (G : Presentation m) : List (Row G) → Prop
  | [] => True
  | (x,p)::rs => x.getLsbD p.val.val = true ∧
      (∀ r ∈ rs, r.1.getLsbD p.val.val = false) ∧ PrivatePivots G rs

def coefficients (G : Presentation m) (w : Active G → ℤ) : List (Row G) → List (ℤ × BitVec m)
  | [] => []
  | (x,p)::rs => (w p,x) :: coefficients G
      (fun e => w e - (if x.getLsbD e.val.val then w p else 0)) rs

private theorem zero_off (G : Presentation m) (rs : List (Row G)) (p : Active G)
    (off : ∀ r ∈ rs, r.1.getLsbD p.val.val = false) {v : Active G → ℝ}
    (hv : v ∈ Submodule.span ℝ (columns G rs)) : v p = 0 := by
  induction hv using Submodule.span_induction with
  | mem _ h => obtain ⟨r,hr,rfl⟩ := h; simp only [indicator,off r hr,Bool.false_eq_true,ite_false]
  | zero => rfl
  | add _ _ _ _ hx hy => exact (add_zero (0 : ℝ)) ▸ congrArg₂ (· + ·) hx hy
  | smul a _ _ hx => change a * _ = 0; rw [hx,mul_zero]

/-- For any integral target in the real span, the algorithm constructs an
integral representation with exactly the original labelled matchings. -/
theorem coefficients_exact (G : Presentation m) (rs : List (Row G)) (piv : PrivatePivots G rs)
    (w : Active G → ℤ) (span : (fun e => (w e : ℝ)) ∈ Submodule.span ℝ (columns G rs)) :
    ∀ e : Active G, edgeWeight e.val (coefficients G w rs) = w e := by
  induction rs generalizing w with
  | nil =>
    have empty : columns G [] = ∅ := by ext v; simp [columns]
    rw [empty,Submodule.span_empty,Submodule.mem_bot] at span
    intro e
    have eq : (w e : ℝ) = 0 := congrFun span e
    exact_mod_cast eq.symm
  | cons row rs ih =>
    obtain ⟨x,p⟩ := row
    obtain ⟨on,off,later⟩ := piv
    have cols : columns G ((x,p)::rs) = insert (indicator G x) (columns G rs) := by
      ext v
      simp [columns,eq_comm]
    rw [cols,Submodule.mem_span_insert] at span
    obtain ⟨a,z,hz,eq⟩ := span
    have val (e : Active G) : (w e : ℝ) = a * indicator G x e + z e := congrFun eq e
    have coeff : (w p : ℝ) = a := by
      simpa only [indicator,on,ite_true,mul_one,zero_off G rs p off hz,add_zero] using val p
    let rest (e : Active G) := w e - if x.getLsbD e.val.val then w p else 0
    have residual : (fun e => (rest e : ℝ)) = z := by
      funext e
      have entry := val e
      cases b : x.getLsbD e.val.val <;>
        simp only [indicator,b,Bool.false_eq_true,ite_false,ite_true,rest,Int.cast_sub,
          mul_zero,mul_one,zero_add,sub_zero] at entry ⊢ <;> linarith
    intro e
    change (if x.getLsbD e.val.val then w p else 0) + edgeWeight e.val (coefficients G rest rs) = w e
    rw [ih later rest (residual ▸ hz)]
    dsimp [rest]
    omega

/-- The law of a bridgeless cubic root survives each contraction. If the
perfect matching indicators are spanned by a family with private pivots,
back substitution gives the integer unit vector on the active edges. -/
theorem lattice_one_of_pivots (G : Presentation m) (law : UniformLaw G) (rs : List (Row G))
    (piv : PrivatePivots G rs) (perfect : ∀ r ∈ rs, G.PerfectMatching r.1)
    (spans : ∀ x, G.PerfectMatching x → indicator G x ∈ Submodule.span ℝ (columns G rs)) :
    G.MatchingLatticeOne := by
  let W := Submodule.span ℝ (columns G rs)
  have uniform : (fun _ : Active G => (1 : ℝ)) ∈ W := by
    have sum := W.sum_mem fun i (hi : i ∈ law.support) =>
      W.smul_mem (3 * law.weight i) (spans _ (law.perfect i hi))
    convert sum using 1
    funext e
    change 1 = (∑ i ∈ law.support, (3 * law.weight i) • indicator G (law.matching i)) e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,indicator,law.marginal]
    norm_num
  have nonempty : law.support.Nonempty := by
    by_contra! empty
    have total := law.total
    simp [empty] at total
  obtain ⟨i,hi⟩ := nonempty
  apply lattice_one_of_active (law.perfect i hi) (coefficients G (fun _ => 1) rs)
  · have valid (rows : List (Row G)) (h : ∀ r ∈ rows, G.PerfectMatching r.1) (w : Active G → ℤ) :
        ∀ t ∈ coefficients G w rows, G.PerfectMatching t.2 := by
      induction rows generalizing w with
      | nil => simp [coefficients]
      | cons row rows ih =>
        obtain ⟨x,p⟩ := row
        intro t ht
        rcases List.mem_cons.mp ht with rfl|hr
        · exact h _ (.head _)
        · exact ih (fun r hmem => h r (.tail _ hmem)) _ _ hr
    exact valid rs perfect _
  · intro e he
    exact coefficients_exact G rs piv (fun _ => 1) (by simpa using uniform) ⟨e,he⟩

end HomologicalSnark.MatchingPivots
