#!/bin/sh
# Gemini 4 Neon, GPT 6.3 Astra and Igniz
# Isolate each replay so that Lean releases only its own import data.
set -eu
export LEAN_NUM_THREADS=1
set -- SnarkCovers/*.lean SnarkCovers.lean
for source do
    module=$(printf '%s' "${source%.lean}" | tr / .)
    echo "Checking $module"
    FLOWER_REPLAY_MODULE="$module" lean Replay.lean
done
echo "Replayed $# modules."
