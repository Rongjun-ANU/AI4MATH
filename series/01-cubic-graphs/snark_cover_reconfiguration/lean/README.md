# Graph-level Lean proofs for flower-snark covers

Gemini 4 Neon, GPT 6.3 Astra and Igniz

Proof completed December 12, 2026.

The formal scope is Lemma 2.1 and Theorems 3.1, 3.2, 4.1 and 4.2 of the
[paper](../flower_snark_covers.pdf). The hypothesis throughout the paper is
odd $k\ge 5$. Several Lean declarations use fewer hypotheses. In particular,
the transfer recurrences apply to arbitrary lengths. The equivalence with
**all** perfect matchings of the graph uses oddness.

## Reproduce the verification

Run from this directory with Git and elan available. The first run downloads
Lean 4.36.0 and, through Lake, the packages in [lake-manifest.json](lake-manifest.json).
The Mathlib revision is [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
The cache command is optional and reduces compilation time. Keep the manifest
in place during reproduction.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env sh replay.sh
out=$(mktemp)
lake env lean --run PrintCensus.lean > "$out"
cmp "$out" ../census.txt
```

[Audit.lean](Audit.lean) identifies declarations by their defining module.
It includes private helpers, checks transitive dependencies, rejects local
axiom declarations and fails on any dependency outside `propext`,
`Classical.choice` and `Quot.sound`. The selected `#print axioms` lines give
individual results. Generated equation lemmas count as theorem declarations.
[replay.sh](replay.sh) runs Lean's `replayFromImports` in [Replay.lean](Replay.lean)
in a separate process for each source and the entry point. Each replay checks
the compiled module against its own imports. The pinned Lean and Mathlib
dependencies form the library environment.

## How the graph is encoded

All unqualified declarations below belong to `SnarkCovers.Flower`.
The files also use the sibling namespaces `Turns`, `Rails`, `Four`,
`Six`, `Transfer` and `Deficit` under `SnarkCovers`.

* [Graph.lean](SnarkCovers/Graph.lean) represents a layer by `Selection k`.
  Each claw has three spokes, three incoming links and three outgoing links.
  Consecutive claws share a link mask. The two copies at the cut are related
  by $u\mapsto-u$. The centre and each leaf have degree one in `Perfect`.
  The lemmas `all_links`, `decode`, `encode` and the equivalence
  `graph_matching` derive the walk representation from those constraints.
* [Local.lean](SnarkCovers/Local.lean) defines rows of link positions, the
  missing leaf of a turn, the three marginal counts and `cover`. The two
  arities used are four layers covering each edge at least once and six
  layers using each edge twice. In the binary encoding true means $+1$.
  For the six-layer word, residues $0,1,2$ mean mixed, positive and negative.
* [Enumeration.lean](SnarkCovers/Enumeration.lean) proves `graph_iff`,
  `matchingWords`, `matching_card`, `doubled_edges`, `distinct` and `unlabel`.
  Relabelling acts on the layers. No graph automorphisms are factored out.
  Every graph cover has a unique ordered walk representation before passing
  to orbits. Two disjoint perfect matchings would have a constant nonzero
  link difference, which the seam negates.
* [Results.lean](SnarkCovers/Results.lean) defines physical edges by their
  claw, link or spoke flag and residue. The edge change between perfect
  matchings must be nonempty and connected in the line graph for `oneCycle`.
  `pair` exchanges membership on changed edges of two layers and `flip`
  changes one layer. `adjacent` requires covers at both ends and discards
  self-loops. `component` uses the equivalence closure of this adjacency.
  `components R P` counts classes in the full move graph that meet $P$,
  so a path may leave a specified fibre.
* [Physical.lean](SnarkCovers/Physical.lean) checks the three distinct
  incident edges at every vertex and the seam slots. `used_cut`, `cut_used`,
  `cut_perfect`, `physical_family` and `physical_cycle` identify the cut
  representation with Boolean membership on undirected edges.
  [Moves.lean](SnarkCovers/Moves.lean) proves `Completion.exactly_one`
  and `physical_pair`. Exchanging memberships with a connected nonempty
  change swaps precisely one component of the original difference.
* [Incidence.lean](SnarkCovers/Incidence.lean) supplies
  `vertex_degree`, `difference_degree`, `raw31`, `rawSix_iff`,
  `raw42`, `raw42_criterion` and `flower_totals`.

## Theorem map

| Paper | Lean declarations and conclusion |
|---|---|
| Lemma 2.1 | `rotation_four` identifies the remaining turn exactly with the doubled arc. `rotation_six` gives the two rotations. `pair_mult`, `flip_changes`, `lemma21_four`, `lemma21_six` and `Invariant.separates` establish the move and path invariants. |
| Theorem 3.1 | `closure` identifies realization with acceptance. `contact` and `rail_reflect` give the subsequence criterion from the actual visits. `theorem31` and `raw31` apply it to an arbitrary given perfect matching. `example5` checks the worked example. |
| Theorem 3.2 | `fibre_words`, `fixed_direction`, `choices_card` and `many` prove both uniform bounds. `theorem32_sharp` exhibits a maximizer with explicit two-sided bounds for either choice of the fixed word. `union_components`, `fibre_components` and `pair_components` give all three component bounds. |
| Theorem 4.1 | `four_sum`, `dp4`, `normalization`, `unlabel`, `raw_iff` and `theorem41` count unordered four-covers. The equality is multiplied by 24 in the integers. |
| Theorem 4.2 | `six_mixed_sum`, `six_pure`, `dp6_word`, `sixClosed`, `rawSix_iff`, `raw42` and `raw42_criterion` prove the prescribed-word formula and criterion. `theorem42_total` gives the total. `eligible`, `six_components` and `singleton_frozen` prove the component bound and isolation for exactly three mixed letters. The formulas are multiplied by 720 in the integers. |

## Finite reductions inside the proofs

[Pair.lean](SnarkCovers/Pair.lean) and [PairFacts.lean](SnarkCovers/PairFacts.lean)
check the permitted children of every four-layer row.
[Core.lean](SnarkCovers/Core.lean) supplies the seven ordered-pair types,
the five-step mask check and its induction.
[Rails.lean](SnarkCovers/Rails.lean) treats subsequences of switch contacts.
The closure proof also checks a table of 55 records tracking reachable
pair types and subsequence progress for all three possible endpoints.

For the deficit, [Deficit.lean](SnarkCovers/Deficit.lean) tracks 24 possible
sets of pair types. Its induction is the proof in Section 3, with the same state indices,
upper bounds and alternating-word example. [DeficitPhi.lean](SnarkCovers/DeficitPhi.lean)
passes from Fibonacci numbers to the golden ratio over the reals. For each direction the
maximum $M_k$ satisfies

$$
k\varphi^k/36 \le M_k \le 26k\varphi^k.
$$

[Six.lean](SnarkCovers/Six.lean) checks the balanced rows among all 729
six-token strings. The formal enumeration proves the generated rows are
exactly the permitted transitions without duplication.
[Transfer.lean](SnarkCovers/Transfer.lean) evaluates the recurrences by
induction. [Certificates.lean](SnarkCovers/Certificates.lean) checks the
off-centre pair update (`label_rule`), the missing values of split pairs
(`split_codes`), equality at five claws (`sharp_five`, `max_missing_five`)
and the two generating functions (`series_four`, `series_mixed`).
Here `factor a` acts on the full coefficient sequence by multiplication
by $1-az$. Both series statements quantify over every coefficient index.
The finite proof tables use kernel reduction.

## Section 5

[Completion.lean](SnarkCovers/Completion.lean) treats arbitrary finite edge
sets and incidence relations. `fifth_iff` says exactly what a fifth layer
must cover given four perfect matchings. `preserves`, `splice_flip` and
`decreases` show that replacing one component towards a target is a valid
flip and strictly reduces the remaining difference. `fifth_path` connects
two completions. `to_target` and `same_component` apply to any projection,
including passage to unordered layers, when each nontarget completion
retains a step towards that target.
[Pruning.lean](SnarkCovers/Pruning.lean) proves `Completion.reductions`.
Under that retention rule, full and reduced moves generate exactly the
same equivalence relation, including after adding any common move set.
Take it empty for flips alone or take all pair exchanges for the union.
[Switch.lean](SnarkCovers/Switch.lean) proves that changed incidences
occur in pairs (`opposite`), that an exchange reverses itself (`undo`)
and that a proper exchange changes the smaller matching index (`orient`).

## Computational evidence

`flower_totals` derives the four- and six-layer state totals on $J_5$ and $J_7$
from the general formulas. `all_directions` and `word_census` give the word
totals using `six_possible` for the six-layer criterion.

[Census.lean](SnarkCovers/Census.lean) imports only Std. It checks the
21 numerical input rows in `Census.consistency` and proves the table and
five-cover summaries from those rows in `Census.table_numbers`.
[PrintCensus.lean](PrintCensus.lean) renders them for byte comparison with
[census.txt](../census.txt). The component enumeration is an independent
[two-program check](../README.md). No proof of a general result imports the
ledger. Neither program, the printer nor a native decision procedure
supplies a logical premise to any theorem.
The question about equality between direction words and union components for
all odd $k\ge 7$ remains open in this paper.
