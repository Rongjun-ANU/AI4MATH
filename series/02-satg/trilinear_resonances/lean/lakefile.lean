import Lake
open Lake DSL

/- SATG 02-A1 · KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz
   23 December 2026. See PROVENANCE.md for the two vendored libraries. -/
package SATG where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "6766d27c57404d1449a7a0d5e1da2e2ed0dace05"

lean_lib Cslib where
  globs := #[.submodules `Cslib]

lean_lib CslibFrontier where
  globs := #[.submodules `CslibFrontier]

@[default_target]
lean_lib SATG where
  globs := #[.submodules `SATG]
