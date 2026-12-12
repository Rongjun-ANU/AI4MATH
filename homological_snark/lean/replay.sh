#!/bin/sh
# Kernel replay for the proof modules and their common entry point.
# Gemini 4 Neon, GPT 6.3 Astra and Igniz.
set -eu
export LEAN_NUM_THREADS=1

if [ "$#" -eq 0 ]; then
    set -- vendor/openai-math/OAI/Combinatorics/PerfectMatching/*.lean \
        HomologicalSnark/*.lean HomologicalSnark.lean
fi
for source do
    relative=${source#vendor/openai-math/}
    module=$(printf '%s' "${relative%.lean}" | tr / .)
    HS_REPLAY_MODULE="$module" lean Replay.lean || {
        echo "Kernel replay failed for $module" >&2
        exit 1
    }
done
echo "Replayed $# modules."
