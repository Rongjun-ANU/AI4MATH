# Edmonds' perfect matching polytope theorem

These eight Lean sources come from OpenAI's `openai/math`, revision `231fff3d84657fd4e36282e32c099d048bbe6b68`. The graph type has separate vertex and edge types and permits parallel edges. `OAI.MatchingEntropy.LooplessGraph.polytope_eq_constraints` proves Edmonds' equality for finite loopless multigraphs of even order. The dependency includes the contraction proof and the construction of a joint distribution for the two shores. [Upstream proof at the pinned revision](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/PerfectMatching/Polytope.lean) · [Apache License 2.0](LICENSE)

The upstream project used Lean 4.34.1. The local copy uses the manuscript project's Lean 4.36.0 and Mathlib pin. `Model`, `Simplex` and `Polyhedron` import the required Mathlib modules individually. `Polytope` imports Mathlib's Tutte theorem explicitly and uses the current strong-induction case name `ind`. The project adapter converts the manuscript's labelled stars to the upstream graph and supplies its cubic, even-order and odd-cut proofs. [Project adapter](../../HomologicalSnark/Edmonds.lean)

The SHA-256 values below identify the unmodified files as downloaded. The module names are relative to `lean/OAI/Combinatorics/PerfectMatching/` in the upstream repository.

| File | SHA-256 before local changes |
|---|---|
| Model.lean | c9095f6b8163648a63eeadb4b10ce2ac8606d319c2677215aede639d1bab4caa |
| Simplex.lean | a206802c6ec05ac4aa3a1ae56501fdaff066ce1785939c4f5a2f683ad3d59b81 |
| Basic.lean | 528b673bfb850559ceb0a7a50dd686f6a44af7749d3c8c65277aaeb544873949 |
| Coupling.lean | 8cde428e73b9b190904b6cf67de19388b9d740018ea62d2b3e62a22054a3e3b3 |
| OddCuts.lean | 15b5180aad0855b93f08f96d8cead08118e4a98297babbc4314ba8f179a3c460 |
| Contraction.lean | 3a28764c1966ccc751e4eb099e6a6a68eaaa005bc5c6a5c0ad13ae88bf053fa4 |
| Polyhedron.lean | 28b7fd71a7acd298b43c43cb807753154df34dbd76f6643164a5559ecf9527fd |
| Polytope.lean | f37751206cb2f7167b1854db7811fc7bd907f8f83aa75218312e1dddc5c32941 |
| LICENSE | c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4 |
