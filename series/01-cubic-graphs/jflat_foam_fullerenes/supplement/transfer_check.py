"""General transfer comparison on all resolved edges in Section 5.
Gemini 4 Neon, GPT 6.3 Astra and Igniz

Run with python3 -B transfer_check.py /path/to/the/compiled/jflat.
The engine supplies the graphs and bases. The coordinate reader reverses
the vertex labels and solves in the unweighted coloring coordinates.
This script independently builds the image pairings and compares every
column at both specializations. It leaves the existing tables unchanged.
"""
import csv
import sys
from collections import Counter
from pathlib import Path

here = Path(__file__).resolve().parent
import check_rows as c

shifts = (1, 1, 2, 1)


def exterior_graph(n, tait, edge):
    lines = c.check_output([c.EXE, "export_basis", str(n), str(tait)], text=True)
    g = {i: list(map(int, s.split())) for i, s in enumerate(lines.splitlines())}
    u, v = c.edges(g)[edge]
    legs = []
    for x, y in ((u, v), (v, u)):
        i = g[x].index(y)
        legs.extend(g[x][(i + k) % 3] for k in (1, 2))
    outer = [(x, y) for x, y in c.edges(g) if x not in (u, v) and y not in (u, v)]
    return u, v, legs, outer


def circles(graph, key, j):
    """Expand one key to a corner and count the 02 components."""
    u, v, legs, outer = graph
    edges = list(zip(outer, key[4:], strict=True))
    if j < 2:
        ends = (u, u, v, v) if j == 0 else (u, v, v, u)
        edges.extend(zip(zip(legs, ends), key[:4]))
        edges.append(((u, v), 3 - key[0] - key[1 if j == 0 else 3]))
    else:
        pairs = ((0, 1), (2, 3)) if j == 2 else ((0, 3), (1, 2))
        for a, b in pairs:
            assert key[a] == key[b]
            edges.append(((legs[a], legs[b]), key[a]))
    neighbors = {}
    for (a, b), color in edges:
        for i, k in ((a, b), (b, a)):
            assert color not in neighbors.setdefault(i, {})
            neighbors[i][color] = k
    assert all(set(row) == {0, 1, 2} for row in neighbors.values())
    left = set(neighbors)
    count = 0
    while left:
        count += 1
        todo = [left.pop()]
        while todo:
            row = neighbors[todo.pop()]
            for y in (row[0], row[2]):
                if y in left:
                    left.remove(y)
                    todo.append(y)
    return count


def pair(bits, v, degrees, source_degree):
    a, b = c.pack(v)
    unit = zero = 0
    for i, (u, w) in enumerate(bits):
        assert not (((a & w) ^ (b & u) ^ (b & w)).bit_count() & 1)
        if ((a & u) ^ (b & w)).bit_count() & 1:
            gap = source_degree + degrees[i]
            assert gap >= 0 and gap % 6 == 0
            unit |= 1 << i
            if gap == 0:
                zero |= 1 << i
    return unit, zero


def compare(graph, j, x, y):
    shift = shifts[j]
    terms = []
    for key, i in x.rows.items():
        if key not in y.rows:
            continue
        a, b, k, d = key[:4]
        assert (a == k and b == d and a != b, a == b and k == d and a != k,
                a == b == k == d, a == d and b == k and a != b)[j]
        delta = [min(0, 1 - sum(t != z for t in key[:4]) // 2) for z in range(3)]
        assert sum(delta) == -shift
        source = circles(graph, key, j)
        target = circles(graph, key, (j + 1) % 4)
        diff = delta[1] + target - source
        assert diff % 2 == 0
        stored = c.ROOT[(-delta[2] - diff // 2) % 3]
        weight = c.ROOT[(delta[1] + 2 * delta[2]) % 3]
        assert c.MUL[stored][c.ROOT[source % 3]] == c.MUL[c.ROOT[target % 3]][weight]
        terms.append((i, y.rows[key], c.MUL[weight]))

    matrices = c.differential(x, y, shift)
    bits = list(map(c.pack, y.basis))
    gram = list(zip(*(pair(bits, v, y.deg, d) for v, d in zip(y.basis, y.deg))))
    assert all(c.rank(g) == y.T for g in gram)
    paired = [[], []]
    for i, (d, v) in enumerate(zip(x.deg, x.basis)):
        w = bytearray(y.T)
        for src, dst, mul in terms:
            w[dst] = mul[v[src]]
        for t, column in enumerate(pair(bits, w, y.deg, d + shift)):
            assert c.apply(gram[t], matrices[t][i]) == column
            paired[t].append(column)
    assert c.rank(paired[0]) == len(terms) == c.rank(matrices[0])
    assert c.rank(paired[1]) == c.rank(matrices[1])
    assert sum(c.rank([col for col, degree in zip(paired[1], x.deg) if degree == d])
               for d in set(x.deg)) == c.rank(paired[1])
    return matrices


def verify(row, totals):
    n, t, e = int(row["label"][1:3]), int(row["T"]), int(row["edge_id"])
    graph = exterior_graph(n, t, e)
    corners = c.build(n, t, e)
    keys = set().union(*(x.rows for x in corners))
    assert all(tuple(key in x.rows for x in corners) in
               ((1, 1, 0, 0), (0, 1, 1, 0), (0, 0, 1, 1), (1, 0, 0, 1)) for key in keys)
    sizes = [x.T for x in corners]
    assert sizes == list(map(int, row["dimensions"].split()))
    assert sum(sizes) == 2 * len(keys)
    maps = [compare(graph, i, corners[i], corners[(i + 1) % 4]) for i in range(4)]
    for t, name in enumerate(("ranks_generic", "ranks_at_zero")):
        ranks = [c.rank(m[t]) for m in maps]
        assert ranks == list(map(int, row[name].split()))
        for i, m in enumerate(maps):
            assert all(c.apply(m[t], col) == 0 for col in maps[i - 1][t])
        dims = [sizes[i] - ranks[i] - ranks[i - 1] for i in range(4)]
        assert dims == (list(map(int, row["H_at_zero"].split())) if t else [0] * 4)
    totals.update(diagrams=1, keys=len(keys), columns=sum(sizes),
                  gram_entries=sum(s * s for s in sizes),
                  image_entries=sum(s * sizes[i - 1] for i, s in enumerate(sizes)))
    print("checked", totals["diagrams"], row["label"], e, dims, flush=True)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Use python3 -B transfer_check.py /path/to/jflat with assertions enabled")
    c.EXE = str(Path(sys.argv[1]).resolve(strict=True))
    with (here.parent / "lean/data/round9_edges.tsv").open() as table:
        rows = [r for r in csv.DictReader(table, delimiter="\t") if r["status"] == "resolved"]
    assert len(rows) == 203 == len({(r["label"], r["edge_id"]) for r in rows})
    totals = Counter()
    for row in sorted(rows, key=lambda r: -int(r["T"])):
        verify(row, totals)
    assert totals == dict(diagrams=203, keys=170298, columns=340596,
                          gram_entries=175751928, image_entries=160508340)
    print(totals)
