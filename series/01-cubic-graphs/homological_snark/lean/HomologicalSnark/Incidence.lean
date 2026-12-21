import HomologicalSnark.Cubic

/-! Incidence tables for labelled cubic graphs. Gemini 4 Neon, GPT 6.3 Astra and Igniz. -/

namespace HomologicalSnark

/-- Compare all stars against edge endpoints, preserving the edge order and vertex labels. -/
def incidenceMatches (G : Presentation m) (n : Nat) (edges : List (Nat × Nat)) : Bool :=
  edges.length == m &&
  G.stars.map (fun s => [s.1.val, s.2.1.val, s.2.2.val]) ==
    (List.range n).map (fun v => (List.range edges.length).filter fun j =>
      let e := edges[j]!
      e.1 == v || e.2 == v)

end HomologicalSnark
