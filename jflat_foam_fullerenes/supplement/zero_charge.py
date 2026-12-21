"""Exact-zero witnesses on the torus. Python 3.10+, standard library.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Run python3 zero_charge.py > zero_charge.tsv
Then python3 zero_charge.py --verify zero_charge.tsv
Verification uses direct incidence formulas and does not import a graph generator.
"""
import csv
from itertools import permutations
import sys

CODES = list(permutations(range(3)))
EXCEPTIONS = {(7, 1, 3), (7, 1, 5)}
HEADER = ("p", "q", "t", "b_rows")


def build(p, q, t, g, matching):
    n = p*q
    # Face traversal by the next dart after reversing at the endpoint.
    face = {}
    count = 0
    for u, row in enumerate(g):
        for v in row:
            if (u, v) in face:
                continue
            a, b = u, v
            walk = []
            while (a, b) not in face:
                walk.append(a)
                face[a, b] = count
                a, b = b, g[b][(g[b].index(a)+1) % 3]
            assert (a, b) == (u, v) and len(walk) == len(set(walk)) == 6
            count += 1
    assert count == n and len(face) == 6*n
    if matching is None:
        assert n % 2 == 0
        # h=j for even q, h=i+t*j for odd q and even p.
        k = 2 if q % 2 == 0 else (1 if t % 2 == 0 else 0)
        matching = [g[x][k]-n for x in range(n)]
    assert sorted(matching) == list(range(n))
    dual = [[] for _ in range(n)]
    for x, row in enumerate(g[:n]):
        for y in row:
            i, j = face[x, y], face[y, x]
            assert i != j
            toggle = int(y != n+matching[x])
            dual[i].append((j, toggle))
            dual[j].append((i, toggle))
    h = {0: 0}
    queue = [0]
    for i in queue:
        for j, toggle in dual[i]:
            if j not in h:
                h[j] = h[i] ^ toggle
                queue.append(j)
            assert h[i] ^ h[j] == toggle
    assert len(h) == n
    rows = [tuple(0 if y == n+matching[x] else 1+h[face[x, y]]
                  for y in row) for x, row in enumerate(g[:n])]
    return 'c'+''.join(str(CODES.index(row)) for row in rows)


def generate():
    import heawood_check as hc
    print(*HEADER, sep='\t')
    for p, q, t in hc.triples(100):
        g = hc.rotations(p, q, t)
        m = hc.first_matching(p, q, t, g) if p*q % 2 else None
        if p*q % 2 and m is None:
            assert (p, q, t) in EXCEPTIONS
            word = 'H14'
        else:
            word = build(p, q, t, g, m)
        print(p, q, t, word, sep='\t')


def sign(row):
    assert set(row) == {0, 1, 2}
    return 1 if row in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1


def check_exception(t):
    # All triples of edge colors at all seven b vertices, with early pruning.
    used = [set() for _ in range(7)]
    rows = []
    hist = {}

    def visit(i):
        if i == 7:
            v = sum(map(sign, rows)) + sum(
                sign((rows[j][0], rows[j-1][1], rows[j-t][2])) for j in range(7))
            hist[v] = hist.get(v, 0) + 1
            return
        ends = (i, (i+1) % 7, (i+t) % 7)
        for row in CODES:
            if any(c in used[j] for j, c in zip(ends, row)):
                continue
            rows.append(row)
            for j, c in zip(ends, row):
                used[j].add(c)
            visit(i+1)
            for j, c in zip(ends, row):
                used[j].remove(c)
            rows.pop()

    visit(0)
    assert hist == {-14: 3, -2: 21, 2: 21, 14: 3}
    print("H(7,1,%d)" % t, sorted(hist.items()))


def verify(filename):
    expected = {(p, q, t) for p in range(2, 101) for q in range(1, 101)
                if 3 <= p*q <= 100 for t in range(p) if q > 1 or t >= 2}
    checked = pairs = 0
    with open(filename, encoding="ascii", newline='') as src:
        reader = csv.reader(src, delimiter='\t')
        assert tuple(next(reader)) == HEADER
        for ps, qs, ts, word in reader:
            p, q, t = key = (int(ps), int(qs), int(ts))
            expected.remove(key)  # Checks duplicates as well.
            if key in EXCEPTIONS:
                assert word == 'H14'
                check_exception(t)
                continue
            assert word.startswith('c') and len(word) == p*q+1
            assert set(word[1:]) <= set('012345')
            bs = [CODES[int(c)] for c in word[1:]]
            vs = list(map(sign, bs))
            charge = sum(vs)
            for j in range(q):
                for i in range(p):
                    x = i+p*j
                    y = (i-1) % p+p*j
                    z = x-p if j else (i-t) % p+p*(q-1)
                    row = (bs[x][0], bs[y][1], bs[z][2])
                    sig = sign(row)
                    assert sig == -vs[(x, y, z)[row.index(0)]], key
                    charge += sig
                    pairs += 1
            assert charge == 0, key
            checked += 1
    assert not expected and checked == 7999
    print("8001 triples, %d exact-zero witnesses, %d cancelling pairs, 2 exclusions"
          % (checked, pairs))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    if len(sys.argv) == 1:
        generate()
    elif len(sys.argv) == 3 and sys.argv[1] == '--verify':
        verify(sys.argv[2])
    else:
        raise SystemExit(__doc__)
