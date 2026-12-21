#!/bin/sh
# Gemini 4 Neon, GPT 6.3 Astra and Igniz
# Recreate the six data files used in the Lean project and check the tables.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
python3 -B -c 'import sys
if sys.version_info < (3,10) or not __debug__:
    sys.exit("Use Python 3.10 or newer with assertions enabled")'
work=$(mktemp -d "${TMPDIR:-/tmp}/jflat-census.XXXXXXXX")
printf 'Working directory %s\n' "$work"
cp "$root"/jflat_foam_engine.cpp "$root"/verify_jflat_theorems.py "$root"/jflat_foam_fullerenes.tex "$work/"
cp "$root"/supplement/*.py "$root"/supplement/export_rotations.cpp "$work/"
cd "$work"
"${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra -pedantic jflat_foam_engine.cpp -o jflat
"${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra -pedantic export_rotations.cpp -o rotations
for n in 20 24 26 28 30 32 34 36 38 40; do ./jflat sweep "$n" 999 0; done > planar.out
{
    echo 2
    echo 'C36#15 36'
    ./jflat export_basis 36 912
    echo 'C38#16 38'
    ./jflat export_basis 38 912
} > lifts.in
./jflat batch_file lifts.in > lifts.out
./jflat c40_big 100 38 39 40 >> lifts.out
./jflat tube 6 4 100 > tube.out
./jflat extra107 > extra.out
./jflat verify > engine_verify.out
test "$(wc -l < engine_verify.out)" -eq 8
./jflat kempe > kempe.out
./jflat torus > torus.out
./jflat squares all extend > squares.out
python3 -B review_tables.py
./rotations > rotations.txt
python3 -B check_census.py > kempe_census.tsv
python3 -B zero_charge.py > zero_charge.tsv
python3 -B zero_charge.py --verify zero_charge.tsv
python3 -B all_squares.py
for data in rotations.txt kempe_census.tsv round9_planar.tsv round9_edges.tsv graded_squares.tsv zero_charge.tsv
do
    cmp "$data" "$root/lean/data/$data"
    printf 'Matched %s\n' "$data"
done
