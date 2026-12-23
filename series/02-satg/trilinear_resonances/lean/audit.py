#!/usr/bin/env python3
"""Check the portable proof map, optionally against a fresh query run.
KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026
"""
import csv
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from inventory import generate, index

if not __debug__:
    raise RuntimeError("Run without Python -O")
root = Path(__file__).resolve().parent
maps = root / "map"

def rows(file):
    with file.open(encoding="utf-8", newline="") as inp:
        return list(csv.DictReader(inp, delimiter="\t"))

def normal(s):
    return " ".join(s.split())

def compare(file, dest):
    expected = rows(maps / file)
    actual = rows(dest / file)
    assert len(expected) == len(actual), file
    for ref, got in zip(expected, actual):
        for key, value in ref.items():
            assert normal(value) == normal(got[key]), (file, ref.get("name", ref.get("declaration")), key)

def check_map(dest):
    generate(root, dest)
    assert (dest / "AllDeclarations.lean").read_bytes() == (root / "AllDeclarations.lean").read_bytes()
    assert (dest / "sources.tsv").read_bytes() == (maps / "sources.tsv").read_bytes()
    src = rows(dest / "sources.tsv")
    names = {x["declaration"] for x in src}
    records = rows(maps / "declarations.tsv")
    assert len(src) == len(names) == len(records) == 600
    for r, item in zip(records, src):
        assert all(r[k] == v for k, v in item.items())
        assert r["declaration"] in r["type_and_definition"]
        assert set(map(str.strip, r["transitive_axioms"].split(","))) <= {"propext", "Classical.choice", "Quot.sound"}
    edges = rows(maps / "dependencies.tsv")
    assert len(edges) == len(names) and {e["name"] for e in edges} == names
    assert all(set(e["direct_named_dependencies_through_auxiliaries"].split()) <= names for e in edges)
    claims = rows(maps / "claims.tsv")
    assert len(claims) == len({x["ID"] for x in claims}) == 80
    assert [r["ID"] for r in claims if r["status"] == "external"] == ["C01"]
    assert sum(r["status"] == "CGL" for r in claims) == 19
    links = [n for r in claims for n in r["declarations"].split()]
    assert len(links) == 433 and set(links) <= names
    prose = rows(maps / "prose.tsv")
    assert [r["ID"] for r in prose] == ["D06", "C04", "G04", "S06"]
    tex = (root.parent / "trilinear_resonances.tex").read_text().splitlines()
    for row in claims + prose:
        for interval in row["TeX_lines"].split(","):
            bounds = list(map(int, interval.split("-")))
            assert 1 <= bounds[0] <= bounds[-1] <= len(tex)
    for row in prose:
        file, line = row["source"].split(":")
        assert row["declaration"].split(".")[-1] in (root/file).read_text().splitlines()[int(line)-1]
    pins = json.loads((root / "lake-manifest.json").read_text())["packages"]
    assert len(pins) == 9 and all(re.fullmatch(r"[a-f0-9]{40}", p["rev"]) for p in pins)
    print("80 claim groups, 433 links, 4 supplementary theorems and 9 dependency pins checked.")
    print("C01 is external. 19 groups use Chen–Gupta–Li. This map check does not run Lean.")

def check_run(dest, logs):
    index(dest, logs / "AllDeclarations.log")
    compare("declarations.tsv", dest)
    # These are temporary files inside a new, disposable directory.
    import shutil
    (dest / "logs").mkdir()
    shutil.copyfile(logs / "Dependencies.log", dest / "logs/Dependencies.log")
    subprocess.run([sys.executable, "-B", root / "graph.py", dest, root], check=True)
    compare("dependencies.tsv", dest)
    prose = rows(maps / "prose.tsv")
    text = normal((logs / "ProseAudit.log").read_text())
    for r in prose:
        assert normal(r["actual_axioms_and_type"]) in text, r["declaration"]
    modules = {p.relative_to(root).with_suffix("").as_posix().replace("/", ".")
               for d in ("SATG","Cslib","CslibFrontier") for p in (root / d).rglob("*.lean")}
    for name, wanted in [("kernel-local", modules | {"MappedAudit","AllDeclarations","Dependencies"}),
                         ("kernel-prose", {"ProseAudit"})]:
        got = {line.split()[1] for line in (logs / (name+".log")).read_text().splitlines()
               if line.startswith("replaying ")}
        assert got == wanted, (wanted-got, got-wanted)
    assert "replaying SATG.Main with --fresh" in (logs / "kernel-fresh.log").read_text()
    print("Query outputs and module lists agree. The replay driver checks command exit codes.")

if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -B audit.py [directory-of-query-logs]")
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        check_map(out)
        if len(sys.argv) == 2:
            check_run(out, Path(sys.argv[1]))
