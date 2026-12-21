#!/bin/sh
# Gemini 4 Neon, GPT 6.3 Astra and Igniz
# Run from any directory. Each run writes only to a fresh workspace.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
mode=${1:-all}
case "$mode" in
    w4|squares|all) ;;
    *) echo 'Usage: sh supplement/reproduce.sh [w4|squares|all]' >&2; exit 2 ;;
esac
python3 -B -c 'import sys
if sys.version_info < (3,10) or not __debug__:
    sys.exit("Use Python 3.10 or newer with assertions enabled")'
python3 -B "$root/supplement/marked_webs.py"
if [ -n "${BOOZER_NOTEBOOK:-}" ] && [ "$mode" != squares ]; then
    python3 -B "$root/lean/check_notebook.py" "$BOOZER_NOTEBOOK"
    python3 -B "$root/supplement/map_boozer.py" "$BOOZER_NOTEBOOK"
elif [ "$mode" != squares ]; then
    echo 'External notebook comparison skipped. Set BOOZER_NOTEBOOK to check the saved cells.'
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/jflat-section5.XXXXXXXX")
printf 'Working directory %s\n' "$work"
cp "$root"/supplement/*.py "$root"/verify_jflat_theorems.py "$work/"
cd "$work"
"${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra -pedantic "$root"/jflat_foam_engine.cpp -o jflat
if [ "$mode" != squares ]; then
    python3 -B -c 'import marked_minor, native_w4; assert marked_minor.WEB == native_w4.WEB'
    python3 -B marked_minor.py
    python3 -B verify_w4_geometry.py
    python3 -B native_w4.py
    ./jflat w4_stars
    python3 -B check_kernel_split.py
    ./jflat export_basis 30 132 > C30_rotation.txt
    python3 -B direct_pairings.py
    python3 -B audit_geometry.py --compare
    python3 -B closed_polynomials.py --compare
    python3 -B witnesses.py > witnesses.jsonl
    python3 -B probe_w4.py > probe.out
    sed -n 's/^BLOCK //p' probe.out > w4_blocks.jsonl
    python3 -B check_w4_blocks.py
    python3 -B compare_w4_bases.py
    python3 -B check_submitted_words.py
    ./jflat c20_collars
    python3 -B -c 'import verify_jflat_theorems as j; j.verify_dodecahedral_collars()'
    ./jflat squares 20 60 1 extend > c20.out
    grep -F 'one_step_dim=58' c20.out
    grep -F 'E0=(35,35,11,23)' c20.out
    grep -F 'C20+1cone: dim=60 r0=35 r3=23 H=(2,2,2,2)' c20.out
fi
if [ "$mode" != w4 ]; then
    cp "$root"/lean/data/round9_edges.tsv .
    python3 -B all_squares.py
    cmp graded_squares.tsv "$root"/lean/data/graded_squares.tsv
fi
printf 'Section 5 checks passed (%s).\n' "$mode"
