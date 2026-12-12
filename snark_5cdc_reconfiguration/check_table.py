"""Check Table 1 against the full census and all reading editions.
Gemini 4 Neon, GPT 6.3 Astra and Igniz
Proof date December 12, 2026
"""
import argparse
import ast
import re
from collections import Counter
from pathlib import Path

BASE = Path(__file__).resolve().parent
TITLE = "snark_5cdc_reconfiguration"
# The Python graph checks independently establish the cut column in this order.
CUTS = [None, 3, None, 4, 5, 3, 3, 4, 4, 5, 4, 4, 4, 4, 4]


def check(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label} got {actual}, expected {expected}")


def sizes(field):
    values = []
    for term in re.sub(r"[{}\s]", "", field).split(","):
        n, _, frequency = term.partition("^")
        values.extend([int(n)] * int(frequency or 1))
    return values


def rows(source):
    tex = source.suffix == ".tex"
    sep = "&" if tex else "|"
    for line in source.read_text(encoding="utf-8").splitlines():
        if (not tex and not line.startswith("|")) or sep not in line or "$[" not in line.replace("`", ""):
            continue
        cells = line.replace("`", "").strip().strip("|").split(sep)
        check(len(cells), 8, source.name)
        vals = [x.replace("{,}", "").strip(" $") for x in cells[1:7]]
        nums = [int(x) if x not in {"---", "\u2014"} else None for x in vals]
        yield (*nums, sizes(cells[-1].split("[")[1].split("]")[0]))


def checked_rows():
    """Compare the theorem statements and their actual component lists."""
    source = BASE / "lean/FiveCDC"
    names = ["K4", "Prism", "Bipartite", "Q", "Outer", "FirstCut", "NextCut",
             "B1", "B2", "J", "S1", "S2", "S3", "S4", "S5"]
    vertices = {}
    profiles = {}
    for file in ["SmallBounds", "Cube", "Blanusa", "Flower", "TwentyA", "TwentyB"]:
        text = (source / (file + ".lean")).read_text()
        for block in text.split("namespace FiveCDC.")[1:]:
            size = re.search(r"abbrev V := Fin (\d+)", block)
            if size is not None:
                vertices[block.split()[0]] = int(size[1])
    for file in ["Base", "Blanusa", "Flower", *names[10:]]:
        text = (source / (file + "Runs.lean")).read_text()
        for block in text.split("namespace FiveCDC.")[1:]:
            profiles[block.split()[0]] = ast.literal_eval(
                re.search(r"def profile : List Nat := (\[.*?\])", block)[1])
    blocks = (source / "AllRows.lean").read_text().split("namespace FiveCDC.")[1:]
    check([block.split()[0] for block in blocks], names, "Lean theorem order")
    for name, block in zip(names, blocks):
        statement = block.split("theorem verifiedRow : ", 1)[1].split(":=", 1)[0]
        values = re.search(
            r"total \(code star\) = (\d+) ∧ arcs \(code star\) = 2 \* (\d+) ∧\s+"
            r"kappa \(code star\) = (\d+) ∧ Fintype.card \{x : State \(code star\) // Alone x\} = (\d+) ∧\s+"
            r"Profile \(code star\) profile ∧ (.*)", statement)
        total, edges, count, frozen = map(int, values.groups()[:4])
        cut = values[5].strip()
        if cut.startswith("Cyclic star ends "):
            cut = int(cut.split()[-1])
        else:
            check(cut, "(∀ b, ¬(containsCycle star b false ∧ containsCycle star b true))", name)
            cut = None
        yield vertices[name], cut, total, edges, count, frozen, profiles[name]


def reading_math(suffix):
    """Allow translated prose to reorder formulas within a paragraph."""
    doc = BASE / (TITLE + suffix)
    text = doc.read_text(encoding="utf-8")
    inline = re.compile(r"\$`([^`\n]+)`\$")
    displays = re.compile(r"^\$\$\n(.*?)\n\$\$$", re.M | re.S)
    body = displays.sub("", text)
    if "$" in inline.sub("", body):
        raise ValueError(f"{doc.name} has an unmatched math delimiter")
    paragraphs = [Counter(inline.findall(p)) for p in body.split("\n\n") if inline.search(p)]
    # Only the two direction labels and their connecting text are translated.
    equations = [d.replace("不可定向", "non-orientable").replace("可定向", "orientable")
                 .replace(" 个属于 ", " in ") for d in displays.findall(text)]
    diagrams = re.findall(r"```text\n(.*?)\n```", text, re.S)
    return paragraphs, equations, diagrams


def check_reading_editions():
    english, chinese = reading_math(".md"), reading_math("_CN.md")
    for label, left, right in zip(("math paragraphs", "displays", "diagrams"), english, chinese):
        check(len(right), len(left), f"reading editions, number of {label}")
        for k, (x, y) in enumerate(zip(left, right), 1):
            check(y, x, f"reading editions, {label} item {k}")
    print(f"Reading editions agree on {sum(sum(p.values()) for p in english[0])} inline formulas, "
          f"{len(english[1])} displays and {len(english[2])} text diagram(s).")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpp", type=Path, default=BASE / "census.txt")
    parser.add_argument("--python", type=Path, help="stdout from verify_snark_5cdc.py")
    args = parser.parse_args()
    check_reading_editions()
    lines = [s for s in args.cpp.read_text().splitlines() if " kappa=" in s]
    check(len(lines), 15, "C++ row count")
    expected = []
    for k, line in enumerate(lines):
        n, total, edges, count, frozen = map(int, re.findall(r"=(\d+)", line.split(" |V|")[1]))
        parts = ast.literal_eval(line.split("sizes=")[1])
        check((sum(parts), len(parts), parts.count(1)), (total, count, frozen), f"row {k+1}")
        check(parts, sorted(parts, reverse=True), "component order")
        expected.append((n, CUTS[k], total, edges, count, frozen, parts))
    for ext in [".tex", ".md", "_CN.md"]:
        doc = BASE / (TITLE + ext)
        actual = list(rows(doc))
        check(len(actual), 15, doc.name)
        for k, (row, want) in enumerate(zip(actual, expected), 1):
            check(row, want, f"{doc.name} row {k}")
    for guide in ["guide.html", "guide_CN.html"]:
        text = (BASE / guide).read_text(encoding="utf-8")
        table = re.findall(r"<tr><td>.*?</td><td>([\d,]+)</td><td>(\d+)</td><td>(.*?)</td></tr>", text)
        check(len(table), 8, guide)
        for k, (n, c, field) in enumerate(table, 7):
            r = expected[k]
            parts = sizes(field.replace("<sup>", "^").replace("</sup>", ""))
            check((int(n.replace(",", "")), int(c), parts), (r[2], r[4], r[-1]), f"{guide} row {k+1}")
    lean = (BASE / "lean/FiveCDC/Census.lean").read_text()
    data = ast.literal_eval(lean.split("def data", 1)[1].split(":=", 1)[1].split("def auditRow", 1)[0].strip())
    check(data, [[x[2], x[4], x[5], *x[6]] for x in expected], "Lean arithmetic inputs")
    check(list(checked_rows()), expected, "Lean verifiedRow statements and component profiles")
    if args.python:
        out = args.python.read_text()
        found = re.findall(r"raw=\d+ N=(\d+) edges=(\d+) (?:kappa=\d+ )?sizes=(\[.*?\])", out)
        check(len(found), 15, "Python row count")
        for k, (n, edges, parts) in enumerate(found):
            r = expected[k]
            check((int(n), int(edges), ast.literal_eval(parts)), (r[2], r[3], r[-1]), f"Python row {k+1}")
        check("[ALL 4 VERIFICATION GROUPS PASSED]" in out, True, "Python completion")
        print("All 15 Python component lists agree with C++.")
    print("All 15 Lean theorem statements and size lists agree with C++, TeX and both reading editions. Both guides agree.")


if __name__ == "__main__":
    main()
