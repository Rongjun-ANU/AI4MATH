#!/usr/bin/env python3
"""Verify distributed bytes and the reading-edition inventory offline.
KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz · 23 December 2026
"""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re

base = Path(__file__).resolve().parent
def check(test, message):
    if not test:
        raise SystemExit("FAIL " + message)

def validate():
    names = set()
    for line in (base / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        wanted, name = line.split("  ", 1)
        rel = PurePosixPath(name)
        check(not rel.is_absolute() and ".." not in rel.parts and name not in names, name)
        path = base / rel
        check(path.is_file() and not path.is_symlink() and base in path.resolve().parents, name)
        check(sha256(path.read_bytes()).hexdigest() == wanted, name)
        names.add(name)
    for required in ["lean/lean-toolchain","lean/lake-manifest.json","lean/lakefile.lean",
                     "lean/SATG/Main.lean","lean/AllDeclarations.lean","lean/ProseAudit.lean",
                     "lean/Dependencies.lean","lean/MappedAudit.lean","lean/replay.sh",
                     "trilinear_resonances.tex","trilinear_resonances.pdf",
                     "trilinear_resonances.cpp","checks/exact_check.py",
                     "assets/windows.gif","assets/windows.png","assets/guide.js","assets/guide.css"]:
        check(required in names, required)
    modules = {f for f in names if f.endswith(".lean") and f != "lean/lakefile.lean"}
    check(len(modules)==39, "expected 35 local modules and four additional queries")
    byline = "KIMI K3.1 Pro, GEMINI 4 Neon, GPT Astra 6.3 and Igniz"
    paper = (base / "trilinear_resonances.tex").read_text(encoding="utf-8")
    check(byline in paper and r"\date{23 December 2026}" in paper, "paper credits")
    tags = [f"{i}.{j+1}" for i,n in enumerate((0,6,7,13,5)) for j in range(n)]
    equations = []
    for suffix in ("", "_CN"):
        md = f"trilinear_resonances{suffix}.md"
        html = f"interactive_guide_trilinear_resonances{suffix}.html"
        check(md in names and html in names, "missing edition")
        edition = (base / md).read_text(encoding="utf-8")
        guide = (base / html).read_text(encoding="utf-8")
        check(edition.count(byline) == 1 and byline in guide, "edition credits")
        check(re.findall(r"\\tag\{(.+?)\}",edition) == tags, "equation numbering")
        check(re.findall(r"https://arxiv.org/abs/[\w.]+",paper) ==
              re.findall(r"https://arxiv.org/abs/[\w.]+",edition), "bibliography")
        equations.append(re.findall(r"\$\$([\s\S]*?)\$\$|\$([^$\n]*?)\$",edition))
        for href in re.findall(r'(?:href|src)="([^"]+)"',guide):
            file = href.split("#",1)[0]
            check(not file or file.startswith("https://") or file in names, href)
    check(len(equations[0]) == 340 and equations[0] == equations[1], "reading-edition formulas")
    print(f"PASS {len(names)} SHA-256 entries, {len(modules)} Lean modules and queries, "
          "340 matching formulas, 31 equation numbers and both guides.")
    print("Run lean/audit.py for the proof map and lean/replay.sh for compilation and kernel replay.")

if __name__ == "__main__":
    validate()
