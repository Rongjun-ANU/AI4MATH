import SnarkRank.Chain

/-! Explicit witnesses, with bit zero first in the edge orders of Blocks and Chain.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026.
Factor indices in the reviewed supplement: [26, 7, 20, 4, 36].
Each row is checked on the vertex stars. Reproduction does not run the search. -/
namespace SnarkRank.Bl.Case10
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option Elab.async false

def frame (v : BitVec 5) : Pole :=
  (#[0,
  431951830,
  130937338,
  510852652,
  323997653,
  183549955,
  344079919,
  222114297,
  107936463,
  533853465,
  27462453,
  404489443,
  354497818,
  211696332,
  317506784,
  190040886,
  533851565,
  107930235,
  404495447,
  27464577,
  211690104,
  354495918,
  190043010,
  317512788,
  431953762,
  6324,
  510846616,
  130935118,
  183556279,
  323999585,
  222112077,
  344073883] : Array Pole)[v.toNat]!

def triples (v : BitVec 5) : Pole × Pole × Pole :=
  (#[(30273494,30273494,30273494),
  (532615674,130937338,30273494),
  (533852666,433188822,30273494),
  (351698479,192589781,33435606),
  (506453873,212729714,30273494),
  (533851565,323998431,107937649),
  (433188822,212729391,33435606),
  (532615674,323997653,30273494),
  (510851791,433188822,30273494),
  (533852666,179175221,179174358),
  (506452687,351698479,192589781),
  (532615674,107936463,30273494),
  (510851791,212729391,134099450),
  (506452687,323997653,33435606),
  (532614573,212729714,33437247),
  (433190463,323998431,30273494),
  (533851565,30273494,30273494),
  (357553787,357551823,107936463),
  (357551823,179175221,134098349),
  (533852666,532614573,30273494),
  (506453873,323998431,33435606),
  (510852977,212729714,134098349),
  (533852666,323997653,130936237),
  (532614573,212729391,33435606),
  (431953471,212729714,212729391),
  (532614573,510851791,30273494),
  (510852977,30275135,30273494),
  (318144309,318143446,130936237),
  (533851565,323997653,107936463),
  (506453873,212729391,30275135),
  (532614573,323998431,30275135),
  (433190463,212729714,33435606)] : Array (Pole × Pole × Pole))[v.toNat]!

theorem cycles : ∀ i, valid false false (frame i) = true := by decide +kernel
theorem linear : ∀ i j, frame (i ^^^ j) = (· ^^^ ·) (frame i) (frame j) := by decide +kernel

theorem covered : ∀ i : BitVec 5, i ≠ 0 →
    valid false true (triples i).1 = true ∧ valid false true (triples i).2.1 = true ∧
    valid false true (triples i).2.2 = true ∧
    (· ^^^ ·) ((· ^^^ ·) (triples i).1 (triples i).2.1) (triples i).2.2 = frame i := by
  decide +kernel

theorem lower (t) (ok : (localModel false).Admits t) : 5 ≤ t := by
  refine (localModel false).saturated (regular false) frame cycles linear ?_ ok
  exact fun i ne => ⟨_,_,_,covered i ne⟩
end SnarkRank.Bl.Case10
