import HomologicalSnark.CutDecomposition
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Tight cuts and contraction of the uniform fractional matching law.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark.CutDecomposition
open Presentation

/-- A finite distribution on labelled perfect matchings with marginal 1/3
at each edge. A contraction keeps the same labels and the same distribution. -/
structure UniformLaw (G : Presentation m) where
  ι : Type
  support : Finset ι
  matching : ι → BitVec m
  weight : ι → ℝ
  perfect : ∀ i ∈ support, G.PerfectMatching (matching i)
  nonneg : ∀ i ∈ support, 0 ≤ weight i
  total : ∑ i ∈ support, weight i = 1
  marginal : ∀ e : Fin m,
    ∑ i ∈ support, weight i * (if (matching i).getLsbD e.val then 1 else 0) = 1/3

def selected (x : BitVec m) (S : Finset (Fin m)) :=
  S.filter fun e => x.getLsbD e.val = true

theorem UniformLaw.tight_card {G : Presentation m} (law : UniformLaw G) (S : Finset (Fin m))
    (tight : ∀ x, G.PerfectMatching x → (selected x S).card = 1) : S.card = 3 := by
  classical
  have mass : (S.card : ℝ) * (1/3) = 1 := calc
    (S.card : ℝ) * (1/3) = ∑ _e ∈ S, (1/3 : ℝ) := by simp
    _ = ∑ e ∈ S, ∑ i ∈ law.support, law.weight i *
          (if (law.matching i).getLsbD e.val then 1 else 0) :=
      Finset.sum_congr rfl (fun e _ => (law.marginal e).symm)
    _ = ∑ i ∈ law.support, law.weight i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum,Finset.sum_boole]
      have one := tight _ (law.perfect i hi)
      change (S.filter fun e => (law.matching i).getLsbD e.val = true).card = 1 at one
      rw [one,Nat.cast_one,mul_one]
    _ = 1 := law.total
  exact_mod_cast (show (S.card : ℝ) = 3 by linarith)

theorem UniformLaw.edge_covered {G : Presentation m} (law : UniformLaw G) (e : Fin m) :
    ∃ x, G.PerfectMatching x ∧ x.getLsbD e.val = true := by
  by_contra! h
  have hz := law.marginal e
  have zero (i) (hi : i ∈ law.support) : (law.matching i).getLsbD e.val = false := by
    simpa using h _ (law.perfect i hi)
  rw [Finset.sum_eq_zero (fun i hi => by rw [zero i hi]; exact mul_zero _)] at hz
  norm_num at hz

def UniformLaw.left {G : Presentation m} (law : UniformLaw G) (D : Split G) : UniformLaw D.leftGraph :=
  { law with perfect := fun i hi => (D.restricts _ (law.perfect i hi)).1 }

def UniformLaw.right {G : Presentation m} (law : UniformLaw G) (D : Split G) : UniformLaw D.rightGraph :=
  { law with perfect := fun i hi => (D.restricts _ (law.perfect i hi)).2 }

noncomputable def crossingEdges (G : Presentation m) (shore : Fin G.stars.length → Bool) : Finset (Fin m) :=
  @Finset.filter _ (crosses G shore) (Classical.decPred _) Finset.univ

/-- A nontrivial tight shore. Its definition places no bound on the number of
crossing edges and allows both shores as soon as they are nonsingletons. -/
structure TightShore (G : Presentation m) where
  shore : Fin G.stars.length → Bool
  largeL : 2 ≤ ((List.finRange G.stars.length).filter shore).length
  largeR : 2 ≤ ((List.finRange G.stars.length).filter fun i => !shore i).length
  tight : ∀ x, G.PerfectMatching x → (selected x (crossingEdges G shore)).card = 1

theorem TightShore.has_split {G : Presentation m} (T : TightShore G) (law : UniformLaw G) :
    ∃ D : Split G, D.shore = T.shore := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,edges⟩ := Finset.card_eq_three.mp (law.tight_card _ T.tight)
  refine ⟨⟨T.shore,T.largeL,T.largeR,(a,b,c),⟨hab,hac,hbc⟩,?_,?_⟩,rfl⟩
  · intro e
    have eq := Finset.ext_iff.mp edges e
    simpa [crossingEdges,touches] using eq
  · intro x hx
    have one := T.tight x hx
    rw [edges] at one
    simp only [selected,Finset.filter_insert,Finset.filter_singleton] at one
    change (x.getLsbD a.val).toNat + (x.getLsbD b.val).toNat + (x.getLsbD c.val).toNat = 1
    cases ha : x.getLsbD a.val <;> cases hb : x.getLsbD b.val <;> cases hc : x.getLsbD c.val <;>
      simp only [ha,hb,hc,ite_true,ite_false,Bool.false_eq_true] at one <;> simp_all

/-- Every leaf is terminal for arbitrary tight cuts, including cuts whose
size was not specified when choosing a shore. -/
theorem terminal_for_all_tight_cuts {G : Presentation m} (t : Tree G) (law : UniformLaw G) :
    AllLeaves (fun H => ¬ Nonempty (TightShore H)) t := by
  induction t with
  | leaf h => exact fun ⟨s⟩ => h ⟨(s.has_split law).choose⟩
  | branch d _ _ l r => exact ⟨l (law.left d),r (law.right d)⟩

end HomologicalSnark.CutDecomposition
