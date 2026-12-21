module
public import ParityTunneling.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Gemini 4 Neon, GPT 6.2 Astra and Igniz. December 4, 2026.
Convert counts of marked switches into normalized-Laplacian eigenvalue
bounds, accounting for simple-neighbor multiplicity and both cut volumes. -/
namespace ParityTunneling.Spectral
public section
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

@[expose] def sideSize (s : V → Bool) : Nat := ∑ v, if s v then 1 else 0
def across (s : V → Bool) (v : V) : Nat := ∑ w, if G.Adj v w ∧ s v≠s w then 1 else 0
private def arrow (s : V → Bool) (v w : V) : Nat :=
  if G.Adj v w ∧ s v=true ∧ s w=false then 1 else 0
private def leaving (s : V → Bool) : Nat := ∑ v, ∑ w, arrow G s v w

private theorem double_leaving (s : V → Bool) : crossingArcs G s = 2*leaving G s := by
  have split (v w : V) :
      (if G.Adj v w ∧ s v≠s w then 1 else 0)=arrow G s v w + arrow G s w v := by
    cases hv : s v <;> cases hw : s w <;> by_cases adj : G.Adj v w <;>
      simp [arrow,hv,hw,adj,G.adj_comm w v]
  unfold crossingArcs leaving
  simp_rw [split,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun v w => arrow G s w v),two_mul]

private theorem leaving_compl (s : V → Bool) : leaving G (fun v => !(s v))=leaving G s := by
  have swap (v w : V) : arrow G (fun u => !(s u)) v w = arrow G s w v := by
    cases hv : s v <;> cases hw : s w <;> simp [arrow,hv,hw,G.adj_comm w v]
  simp only [leaving,swap]
  exact Finset.sum_comm

private theorem leaving_le (s : V → Bool) (c : Nat) (h : ∀ v, across G s v≤c) :
    leaving G s ≤ c*sideSize s := by
  unfold leaving sideSize
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  cases hv : s v with
  | false => simp [arrow,hv]
  | true =>
    simp only [hv,ite_true,Nat.mul_one]
    refine le_trans (Finset.sum_le_sum (fun w _ => ?_)) (h v)
    cases hw : s w <;> simp [arrow,hv,hw]

theorem boundary_le_min_size (s : V → Bool) (c : Nat) (h : ∀ v, across G s v≤c) :
    boundary G s ≤ c*(min (sideSize s) (sideSize (fun v => !(s v))) : Nat) := by
  have hc (v) : across G (fun u => !(s u)) v=across G s v := by
    unfold across
    apply Finset.sum_congr rfl
    intro w _
    cases hv : s v <;> cases hw : s w <;> simp [hv,hw]
  have x := leaving_le G s c h
  have y := leaving_le G (fun v => !(s v)) c (fun v => hc v ▸ h v)
  rw [leaving_compl] at y
  have cap : leaving G s ≤ c*min (sideSize s) (sideSize (fun v => !(s v))) := by
    rcases le_total (sideSize s) (sideSize (fun v => !(s v))) with ord | ord
    · rwa [min_eq_left ord]
    · rwa [min_eq_right ord]
  have eq := twice_boundary G s
  rw [double_leaving,Nat.cast_mul,Nat.cast_ofNat] at eq
  have upper : (leaving G s : ℝ) ≤ (c:ℝ)*(min (sideSize s) (sideSize (fun v => !(s v))) : Nat) := by
    exact_mod_cast cap
  linarith

def markCount {b : Nat} (mark : V → Fin b → Bool) (v : V) := Fintype.card {j // mark v j=true}
def markTotal {b : Nat} (mark : V → Fin b → Bool) (s : V → Bool) : Nat :=
  ∑ v, if s v then markCount mark v else 0

theorem marked_volume {b : Nat} (mark : V → Fin b → Bool)
    (neighbors : ∀ v, {j // mark v j=true} ↪ G.neighborSet v) (s : V → Bool) :
    markTotal mark s ≤ volumeNat G s := by
  unfold markTotal volumeNat
  apply Finset.sum_le_sum
  intro v _
  cases h : s v with
  | false => simp [h]
  | true =>
    simp only [h,ite_true]
    exact (Fintype.card_le_of_injective (neighbors v) (neighbors v).injective).trans_eq
      (G.card_neighborSet_eq_degree v)

/-- One entry per distinct switch in a marked block suffices. The
two averages may have different numbers of colorings. -/
theorem gap_le_marked {b p q : Nat} (n : 2≤Fintype.card V) (positive : ∀ v, 0<G.degree v)
    (s : V → Bool) (mark : V → Fin b → Bool)
    (neighbors : ∀ v, {j // mark v j=true} ↪ G.neighborSet v)
    (polar : ∀ v, across G s v≤4) (left : 0<sideSize s) (right : 0<sideSize (fun v => !(s v)))
    (params : 0<b ∧ 0<p ∧ 0<q)
    (average : ∀ t : Bool, p*b*sideSize (fun v => s v == t) ≤ q*markTotal mark (fun v => s v == t)) :
    gap G n ≤ 8/((p:ℝ)*b/q) := by
  have count (u : V → Bool) (a : p*b*sideSize u≤q*markTotal mark u) :
      (p:ℝ)*b/q*(sideSize u : ℝ) ≤ volume G u := by
    have counts := a.trans (Nat.mul_le_mul_left q (marked_volume G mark neighbors u))
    have realcounts : (p:ℝ)*b*sideSize u ≤ (q:ℝ)*volumeNat G u := by exact_mod_cast counts
    rw [volume_eq_nat]
    have qpos : 0<(q:ℝ) := by exact_mod_cast params.2.2
    rw [div_mul_eq_mul_div,div_le_iff₀ qpos]
    linarith
  have l := count s (by simpa using average true)
  have r := count (fun v => !(s v)) (by simpa using average false)
  let m := min (sideSize s) (sideSize (fun v => !(s v)))
  have hm : 0 < (m:ℝ) := by exact_mod_cast lt_min left right
  have bp : 0<(b:ℝ) := by exact_mod_cast params.1
  have pp : 0<(p:ℝ) := by exact_mod_cast params.2.1
  have qp : 0<(q:ℝ) := by exact_mod_cast params.2.2
  have d : 0 < (p:ℝ)*b/q := by positivity
  apply gap_le_of_cut_estimates G n positive s m _ hm d
  · exact boundary_le_min_size G s 4 polar
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left ..)) d.le).trans l
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right ..)) d.le).trans r
end
end ParityTunneling.Spectral
