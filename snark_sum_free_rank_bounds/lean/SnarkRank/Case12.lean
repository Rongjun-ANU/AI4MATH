import SnarkRank.Chain

/-! Explicit witnesses, with bit zero first in the edge orders of Blocks and Chain.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. December 13, 2026.
Factor indices in the reviewed supplement: [4, 0, 19, 14].
Each row is checked on the vertex stars. Reproduction does not run the search. -/
namespace SnarkRank.Bl.Case12
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option Elab.async false

def frame (v : BitVec 4) : Vec :=
  (#[(0,[]),
  (179174358,[]),
  (506452687,[]),
  (344072473,[]),
  (533852666,[]),
  (360450604,[]),
  (33434421,[]),
  (190042339,[]),
  (33435606,[]),
  (190043136,[]),
  (533853465,[]),
  (360451791,[]),
  (506453548,[]),
  (344073722,[]),
  (1251,[]),
  (179175221,[])] : Array Vec)[v.toNat]!

def triples (v : BitVec 4) : Vec × Vec × Vec :=
  (#[((506452687,[]),(506452687,[]),(506452687,[])),
  ((30273494,[]),(357551823,[]),(506452687,[])),
  ((533852666,[]),(533852666,[]),(506452687,[])),
  ((532614573,[]),(357553787,[]),(510851791,[])),
  ((533852666,[]),(506452687,[]),(506452687,[])),
  ((33435606,[]),(179175221,[]),(506452687,[])),
  ((192589781,[]),(351698479,[]),(510851791,[])),
  ((533852666,[]),(179174358,[]),(506452687,[])),
  ((33435606,[]),(506452687,[]),(506452687,[])),
  ((533852666,[]),(179175221,[]),(506452687,[])),
  ((533852666,[]),(179175221,[]),(179174358,[])),
  ((33435606,[]),(179174358,[]),(506452687,[])),
  ((179175221,[]),(179174358,[]),(506452687,[])),
  ((532615674,[]),(357551823,[]),(510851791,[])),
  ((533852666,[]),(33435606,[]),(506452687,[])),
  ((179175221,[]),(506452687,[]),(506452687,[]))] : Array (Vec × Vec × Vec))[v.toNat]!

theorem cycles : ∀ i, check false false 0 (frame i) = true := by decide +kernel
theorem linear : ∀ i j, frame (i ^^^ j) = plus (frame i) (frame j) := by decide +kernel

theorem covered : ∀ i : BitVec 4, i ≠ 0 →
    check false true 0 (triples i).1 = true ∧ check false true 0 (triples i).2.1 = true ∧
    check false true 0 (triples i).2.2 = true ∧
    plus (plus (triples i).1 (triples i).2.1) (triples i).2.2 = frame i := by
  decide +kernel

theorem lower (t) (ok : (graph false 0).Admits t) : 4 ≤ t := by
  refine (graph false 0).saturated (graphRegular false 0) frame cycles linear ?_ ok
  exact fun i ne => ⟨_,_,_,covered i ne⟩
end SnarkRank.Bl.Case12
