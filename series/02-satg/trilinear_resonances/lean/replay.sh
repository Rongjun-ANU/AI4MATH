#!/bin/sh
# KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026
# Run from a clean extracted copy of this release with elan and Git on PATH.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
if [ -e .lake ] || [ -L .lake ]; then
    echo "Use a fresh extraction for a clean replay. A .lake directory already exists." >&2
    exit 1
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/satg-audit.XXXXXXXX")
echo "Audit output $out"
run() {
    stem=$1
    shift
    echo "$stem"
    if ! "$@" > "$out/$stem.log" 2>&1; then
        tail -n 30 "$out/$stem.log" >&2
        exit 1
    fi
}
python3 -B audit.py
lean --version
lake --version
cp lake-manifest.json "$out/pins.json"
lake exe cache get
cmp lake-manifest.json "$out/pins.json"
python3 - <<'PY'
import json, subprocess
from pathlib import Path
for p in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    rev = subprocess.check_output(["git","-C",".lake/packages/"+p["name"],"rev-parse","HEAD"],text=True).strip()
    if rev != p["rev"]:
        raise SystemExit("revision mismatch in " + p["name"])
    subprocess.run(["git","-C",".lake/packages/"+p["name"],"diff","--quiet","HEAD","--"], check=True)
PY
lake --quiet --log-level=error build
run Audit lake env lean SATG/Audit.lean
for stem in MappedAudit AllDeclarations Dependencies ProseAudit; do
    run "$stem" lake env lean -o ".lake/build/lib/lean/$stem.olean" "$stem.lean"
done
export LEAN_NUM_THREADS=1
run kernel-local lake env leanchecker -v SATG CslibFrontier Cslib MappedAudit AllDeclarations Dependencies
run kernel-prose lake env leanchecker -v ProseAudit
run kernel-fresh lake env leanchecker --fresh -v SATG.Main
python3 -B audit.py "$out"
echo "Build, audit and kernel replay passed."
