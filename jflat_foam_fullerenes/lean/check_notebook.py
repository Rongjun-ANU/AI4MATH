"""Compare Boozer's saved webpaper4 input with the Lean transcription.

Gemini 4 Neon, GPT 6.3 Astra and Igniz
The notebook is a separate external input. No Wolfram code runs.
"""
import ast
import hashlib
from pathlib import Path
import re
import sys


EXPECTED = "dc0fcb64cba44cedfda9da8ae871b6e05f9dbbd5a73529eb66115107e2fed179"


def read_web(data):
    if hashlib.sha256(data).hexdigest() != EXPECTED:
        raise ValueError("Unexpected notebook digest")
    boxes = re.findall(r'Cell\[BoxData\[(.*?)\],\s*"Input"', data.decode(), re.S)
    tokens = (token for box in boxes for token in
              re.findall(r'"((?:[^"\\]|\\.)*)"', box.replace("\\\n", "")))
    text = re.sub(r"\s+", "", "".join(tokens))
    web = text.split("webpaper4:=", 1)[1].split("Tait[webpaper4]", 1)[0]
    ends = re.findall(r"\{e(\d+),\{v(\d+),v(\d+)\}\}", web)
    rims = re.findall(r"\{f(\d+),\{(e[\de,]+)\}\}", web)
    edges = sorted((int(e), (int(i), int(j))) for e, i, j in ends)
    faces = sorted((int(f), list(map(int, re.findall(r"e(\d+)", es)))) for f, es in rims)
    if [e for e, _ in edges] != list(range(1, 43)):
        raise ValueError("Expected every edge e1 to e42 once")
    if [f for f, _ in faces] != list(range(1, 16)):
        raise ValueError("Expected every bounded face f1 to f15 once")
    return [ij for _, ij in edges], [r for _, r in faces]


def compare(path):
    edges, faces = read_web(path.read_bytes())
    source = Path(__file__).with_name("JFlat").joinpath("Notebook.lean").read_text()
    for name, expected in (("incidence", edges), ("bounded", faces)):
        block = source.split("def " + name + " :", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
        if ast.literal_eval(block.strip()) != expected:
            raise ValueError(f"Notebook.lean differs from webpaper4 in {name}")
    print(f"Matched all {len(edges)} labelled edges and {len(faces)} bounded face cycles")
    print(f"Edge e4 joins vertices {edges[3]}")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 check_notebook.py /path/to/foam-counterexample-v2.nb")
    compare(Path(sys.argv[1]))
