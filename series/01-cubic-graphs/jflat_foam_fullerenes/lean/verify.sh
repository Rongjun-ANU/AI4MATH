#!/bin/sh
# Gemini 4 Neon, GPT 6.3 Astra and Igniz
set -eu
cd "$(dirname "$0")"
# Limit peak memory on machines that also run the proof editor.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
check_hashes() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c "$1"
  else
    shasum -a 256 -c "$1"
  fi
}
(cd data && check_hashes SHA256SUMS)
lake build
lake env lean --run CheckAlgebra.lean
lake env lean --run CheckCommon.lean
lake env lean --run CheckBorder.lean
lake env lean --run CheckSpatial.lean
lake env lean --run CheckMarked.lean
# Lean writes elaboration errors to stdout. Show them on failure and
# keep the previous matrix stream until generation succeeds.
pending=$(mktemp .lake/build/marked.jsonl.XXXXXX)
if ! lake env lean --run CheckFinite.lean > "$pending"; then
  cat "$pending" >&2
  exit 1
fi
mv "$pending" .lake/build/marked.jsonl
printf '%s  %s\n' 92871759e1de68004a80b6162c8c4559ce3512aa67cdee5c7a105858226deb98 \
  .lake/build/marked.jsonl | check_hashes -
lake env lean --run CheckBlocks.lean
lake env lean --run CheckOrbits.lean
lake env lean Audit.lean
lake env lean --run Replay.lean
