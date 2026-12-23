# Vendored CSLib Frontier sources

Upstream: `https://github.com/cslib-community/cslib-frontier`, revision
`3d94854f2eb15385c6d24ca9e00f36be3abea1c5` (Lean 4.37.0).
Only the five modules required for `PolyaVinogradov.norm_sum_Icc_le` are copied.

The upstream revision pins another CSLib/Mathlib pair. The sources here were
built and audited against this project's actual Lean 4.37.0, Mathlib
`6766d27c57404d1449a7a0d5e1da2e2ed0dace05`, and CSLib
`3567d6a501955e1d676f5b5a5723dbbded4c75fe`.

`Tactic/LinarithCast.lean` carries a small compatibility modification for the
installed Mathlib's `TaggedProof` API. The complete diff is
`LinarithCast.compat.diff`. It preserves proof origins through the cast
preprocessor and converts to raw expressions only at the raw
`proveFalseByLinarith` boundary. No theorem statement or mathematical proof
term is admitted by this meta-programming change; the Lean kernel checks the
resulting proofs. The upstream unmodified file is available at the recorded
revision.

The Apache 2.0 licence and upstream NOTICE are included. No compiled dependency
artifacts are part of the source delivery.
