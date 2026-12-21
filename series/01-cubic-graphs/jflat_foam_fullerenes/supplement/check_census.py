"""Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Read the exported rotation systems. Use face four-colorings to recompute
Tait counts and Kempe classes independently of the engine's coloring search.
Usage: python3 -B check_census.py > kempe_census.tsv
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import re


def validate(g):
    n = len(g)
    for i, row in enumerate(g):
        assert len(set(row)) == 3 and i not in row
        assert all(0 <= j < n and i in g[j] for j in row)
    for pair in combinations(range(n), 2):
        left = set(range(n)).difference(pair)
        work = [left.pop()]
        for x in work:
            for y in g[x]:
                if y in left:
                    work.append(y)
                    left.remove(y)
        assert not left
    faces = {}
    sizes = []
    for x, row in enumerate(g):
        for y in row:
            if (x, y) in faces:
                continue
            i, j = x, y
            cycle = []
            while (i, j) not in faces:
                faces[i, j] = len(sizes)
                cycle.append(i)
                i, j = j, g[j][g[j].index(i)-1]
            assert (i, j) == (x, y) and len(cycle) == len(set(cycle))
            sizes.append(len(cycle))
    assert len(sizes) == 2+n//2 and set(sizes) <= {5, 6} and sizes.count(5) == 12

    def encode(x, d, turn):
        order = [(x, d)]
        labels = {x: 0}
        result = []
        for u, first in order:
            for r in range(3):
                v = g[u][(first+r*turn) % 3]
                if v not in labels:
                    labels[v] = len(order)
                    order.append((v, g[v].index(u)))
                result.append(labels[v])
        assert len(order) == n
        return bytes(result)
    name = min(encode(i, d, sign) for i in range(n) for d in range(3) for sign in (-1, 1))
    return name, faces


def enumerate_dual(g, f, edges):
    m = len(g)//2+2
    adj = [set() for _ in range(m)]
    boundary = [(f[i, j], f[j, i]) for i, j in edges]
    for x, y in boundary:
        assert x != y
        adj[x].add(y)
        adj[y].add(x)
    # The first three edges meet vertex zero. Normalization fixes the
    # color permutation, including after a Kempe swap.
    def normalize(w):
        assert len(set(w[:3])) == 3
        lookup = dict(zip(w[:3], range(3)))
        return bytes(lookup[c] for c in w)

    # Four colors are the elements of F_2^2. Translation and GL(2,2)
    # together send any ordered triple of distinct face colors to 0,1,2.
    assigned = {f[0, v]: k for k, v in enumerate(g[0])}
    assert len(assigned) == 3
    left = set(range(m))-set(assigned)
    order = []
    while left:
        u = max(left, key=lambda i: (len(adj[i]-left), len(adj[i]), -i))
        left.remove(u)
        order.append((u, adj[u]-left))
    palette = set(range(4))
    def visit(step):
        if step == len(order):
            yield normalize([assigned[x]^assigned[y] for x, y in boundary])
            return
        u, neighbors = order[step]
        for color in palette.difference(assigned[v] for v in neighbors):
            assigned[u] = color
            yield from visit(step+1)
    return list(visit(0)), normalize


def analyze(g, faces):
    edges = [(i, j) for i, row in enumerate(g) for j in row if i < j]
    local = [[] for _ in g]
    for e, (x, y) in enumerate(edges):
        local[x].append(e)
        local[y].append(e)
    words, normalize = enumerate_dual(g, faces, edges)
    left = set(words)
    assert words and len(left) == len(words)
    valid = left.copy()
    for word in left:
        assert all({word[e] for e in row} == {0, 1, 2} for row in local)
    classes = []
    while left:
        work = [left.pop()]
        totals = set()
        for word in work:
            d = 0
            for a, b in combinations(range(3), 2):
                unseen = {e for e, c in enumerate(word) if c in (a, b)}
                while unseen:
                    d += 1
                    component = [unseen.pop()]
                    for e in component:
                        for u in edges[e]:
                            for j in local[u]:
                                if j in unseen:
                                    component.append(j)
                                    unseen.remove(j)
                    updated = bytearray(word)
                    for e in component:
                        updated[e] = a+b-word[e]
                    neighbor = normalize(updated)
                    assert neighbor in valid
                    if neighbor in left:
                        left.remove(neighbor)
                        work.append(neighbor)
            totals.add(d)
        classes.append((6*len(work), tuple(sorted(totals))))
    return len(words)*6, sorted(classes)


def main():
    graphs = defaultdict(list)
    seen = set()
    for s in Path("rotations.txt").read_text().splitlines():
        n, *data = map(int, s.split())
        assert len(data) == n*3
        g = [tuple(data[i:i+3]) for i in range(0, n*3, 3)]
        sig, f = validate(g)
        assert sig not in seen
        seen.add(sig)
        graphs[n].append(analyze(g, f))
    assert [len(graphs[n]) for n in range(20, 41, 2)] == [1,0,1,1,2,3,6,6,15,17,40]
    assert len(seen) == 92
    planar = dict(re.findall(r'^(C\d+#\d+)\s+\| T=\s*(\d+)', Path("planar.out").read_text(), re.M))
    assert len(planar) == 92
    counts = Counter()
    print("label\tspiral_index\tT\tweak\tsemi\thomogeneous\tKempe_small\tclasses_size_and_d")
    for n, data in sorted(graphs.items()):
        for idx, (order, (t, classes)) in enumerate(sorted(enumerate(data, 1), key=lambda x:x[1][0]), 1):
            label = 'C%d#%d' % (n, idx)
            assert t == int(planar[label])
            ok = [len(b) == 1 for a, b in classes]
            all_d = {z for _, b in classes for z in b}
            flags = (any(ok), all(ok), len(all_d) == 1, all_d == {3})
            counts.update(i for i, val in enumerate(flags) if val)
            detail = ' '.join('%d/%s' % (k, ','.join(map(str, v))) for k, v in classes)
            print(label, order, t, *map(int, flags), detail, sep='\t')
    assert [counts[i] for i in range(4)] == [69, 2, 2, 1]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
