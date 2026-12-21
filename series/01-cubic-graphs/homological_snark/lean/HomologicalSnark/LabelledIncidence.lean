import HomologicalSnark.BrickIsomorphism

/-! Two endpoint flags per edge and three flags per vertex.
Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark

structure EdgeIncidence (G : Presentation m) where
  ends : Fin m → Fin 2 → Fin G.stars.length
  distinct : ∀ s ∈ G.stars, s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2
  flags : ((List.finRange m).flatMap fun e => [(e,ends e 0),(e,ends e 1)]).Perm
    ((List.finRange G.stars.length).flatMap fun v =>
      (starList G.stars[v.val]).map fun e => (e,v))

private def dotEnd (c d : Nat) (e : Fin 27) (i : Fin 2) : Fin 18 :=
  let edge := (blanusaEdges c d)[e.val]!
  Fin.ofNat 18 (if i = 0 then edge.1 else edge.2)

set_option maxRecDepth 12000 in
def firstIncidence : EdgeIncidence blanusaOne where
  ends := dotEnd 7 9
  distinct := by decide +kernel
  flags := by decide +kernel

set_option maxRecDepth 12000 in
def secondIncidence : EdgeIncidence blanusaTwo where
  ends := dotEnd 2 3
  distinct := by decide +kernel
  flags := by decide +kernel

end HomologicalSnark
