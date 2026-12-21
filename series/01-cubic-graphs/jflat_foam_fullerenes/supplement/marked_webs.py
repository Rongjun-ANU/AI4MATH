"""Reconstruct and verify the two marked drawings printed in Section 5.

Gemini 4 Neon, GPT 6.3 Astra and Igniz
Run with --emit to print the TikZ block. Otherwise compare the source.
"""

import csv
from itertools import combinations
from math import atan2, cos, dist, radians, sin
from pathlib import Path
import sys

from native_w4 import WEB

ROOT = Path(__file__).resolve().parents[1]


def inputs():
    # The rotation list follows spiral discovery order, before sorting by T.
    rows = [list(map(int, row.split())) for row in
            (ROOT / "lean/data/rotations.txt").read_text().splitlines()]
    with (ROOT / "lean/data/kempe_census.tsv").open() as table:
        entry, = (r for r in csv.DictReader(table, delimiter="\t") if r["label"] == "C30#2")
    assert int(entry["T"]) == 132
    c30 = [row[1:] for row in rows if row[0] == 30][int(entry["spiral_index"])-1]
    graph = {i: c30[3*i:3*i+3] for i in range(30)}
    edges = [(i, j) for i, row in graph.items() for j in row if i < j]
    assert len(edges) == 45 and edges[14] == (7, 8)
    labels = {tuple(sorted(pair)): i for i, pair in enumerate(edges, 1)}
    assert [labels[tuple(sorted((i, j)))] for i, j in
            ((7, 0), (7, 6), (8, 19), (8, 9))] == [2, 14, 16, 17]

    # Integer layout with a pentagonal exterior face.
    positions = {}
    for vertices, radius, angles in (
            (range(5), 21, (51, 123, 195, 267, 339)),
            (range(5, 14), 43, (-24, 10, 50, 93, 132, 169, 203, 234, 277)),
            (range(14, 25), 70, (-66, -42, -18, 18, 54, 90, 126, 162, 198, 234, 270)),
            (range(25, 30), 111, (-90, -18, 54, 126, 198))):
        for i, angle in zip(vertices, angles, strict=True):
            positions[i] = (round(radius*cos(radians(angle))), round(radius*sin(radians(angle))))

    # Notebook vertex numbers and rotations. Each edge occurs twice.
    ends = {edge: tuple(i for i, row in enumerate(WEB, 1) if edge in row)
            for edge in range(1, 43)}
    assert ends[4] == (2, 3) and WEB[1] == (1, 12, 4) and WEB[2] == (4, 13, 5)
    w4 = {i: [sum(ends[e])-i for e in row] for i, row in enumerate(WEB, 1)}
    marked = [(0,0),(0,-27),(26,-41),(48,0),(26,15),(26,43),
              (-26,43),(-26,15),(-48,0),(-26,-41),(0,-86),(39,-64),
              (75,-43),(75,0),(75,43),(39,64),(0,86),(-39,64),(-75,43),
              (-75,0),(-75,-43),(-39,-64),(0,-118),(103,-59),(103,59),
              (0,118),(-103,59),(-103,-59)]
    return [(graph, positions, edges[14]), (w4, dict(enumerate(marked, 1)), ends[4])]


def verify(graph, xy, mark):
    assert set(graph) == set(xy)
    edges = [(i, j) for i, row in graph.items() for j in row if i < j]
    assert mark in edges and 2*len(edges) == 3*len(graph)
    for i, row in graph.items():
        x, y = xy[i]
        assert len(set(row)) == 3 and all(i in graph[j] for j in row)
        order = sorted(row, key=lambda j: atan2(xy[j][1]-y, xy[j][0]-x))
        assert any(order == row[k:]+row[:k] for k in range(3)), (i, order, row)

    def side(i, j, k):
        (a,b),(x,y),(u,v) = xy[i], xy[j], xy[k]
        return (x-a)*(v-b)-(y-b)*(u-a)

    for (a, b), (c, d) in combinations(edges, 2):
        if len({a, b, c, d}) < 4:
            continue
        if any(max(xy[v][axis] for v in p) < min(xy[v][axis] for v in q)
               for axis in (0, 1) for p, q in (((a,b),(c,d)),((c,d),(a,b)))):
            continue
        assert side(a,b,c)*side(a,b,d) > 0 or side(c,d,a)*side(c,d,b) > 0, (a,b,c,d)
    assert min(dist(p, q) for p, q in combinations(xy.values(), 2)) > 18
    for a, b in edges:
        (x,y),(u,v) = xy[a],xy[b]
        for k, (s,t) in xy.items():
            if 0 < (s-x)*(u-x)+(t-y)*(v-y) < (u-x)**2+(v-y)**2:
                assert abs(side(a,b,k))/dist(xy[a],xy[b]) > 10, (a,b,k)
    return edges


def drawing():
    lines = [r"% BEGIN MARKED WEBS"]
    for idx, (graph, xy, mark) in enumerate(inputs()):
        edges = verify(graph, xy, mark)
        line = lines.append
        if idx:
            line(r"\hspace{1.2em}")
        line(r"\begin{tikzpicture}[x=.86pt,y=.86pt,baseline=(current bounding box.center),")
        line(r"    vertex/.style={circle,draw=black!75,fill=white,inner sep=0pt,")
        line(r"    minimum size=12pt,font=\fontsize{7}{8}\selectfont}]")
        line(r"  \foreach \v/\x/\y in {" +
             ",".join(f"{v}/{x}/{y}" for v,(x,y) in xy.items()) + "}")
        line(r"    \coordinate (p\v) at (\x,\y);")
        line(r"  \foreach \u/\v in {" +
             ",".join(f"{a}/{b}" for a,b in edges if (a,b) != mark) + "}")
        line(r"    \draw[black!75,line width=.7pt] (p\u) -- (p\v);")
        a,b = mark
        line(r"  \draw[markededge,line width=2.5pt] (p%d) -- (p%d);" % (a,b))
        line(r"  \foreach \v in {" + ",".join(str(v) for v in xy if v not in mark) + "}")
        line(r"    \node[vertex] at (p\v) {\v};")
        line(r"  \foreach \v in {%d,%d}" % (a,b))
        line(r"    \node[vertex,fill=markededge,draw=markededge,text=white] at (p\v) {\v};")
        line(r"\end{tikzpicture}%")
    lines.append("% END MARKED WEBS")
    return "\n".join(lines)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    block = drawing()
    if sys.argv[1:] == ["--emit"]:
        print(block)
    else:
        assert not sys.argv[1:]
        assert (ROOT / "jflat_foam_fullerenes.tex").read_text().count(block) == 1
        print("Matched 87 edges, 58 cyclic rotations and both marked drawings without crossings.")
