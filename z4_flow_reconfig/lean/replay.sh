#!/bin/sh
# Gemini 4 Neon, GPT 6.3 Astra and Igniz
set -eu
export LEAN_NUM_THREADS=1
for source in Z4/*.lean Z4.lean; do
  module=$(printf '%s' "${source%.lean}" | tr / .)
  CYCLIC_REPLAY="$module" lean Replay.lean
done
