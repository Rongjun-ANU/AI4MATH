"""Reconstruct the degree-zero minor of Remark 5.3 using three explicit paths.
Gemini 4 Neon, GPT 6.3 Astra and Igniz

Use only the rotation of Figure 1 and its edge labels. All arithmetic
is on color indices modulo three and on bits. No saved notebook, other
verifier, or precomputed foam vector is required.
"""
from collections import Counter
from itertools import permutations

# Counterclockwise incident edge labels at vertices 1 to 28.
WEB = (
    (1,2,3),(1,12,4),(4,13,5),(5,14,6),(2,6,7),(7,15,8),(8,16,9),
    (3,9,10),(10,17,11),(11,18,12),(19,30,37),(13,19,20),(20,38,21),
    (14,21,22),(22,39,23),(15,23,24),(24,40,25),(16,25,26),(26,41,27),
    (17,27,28),(28,42,29),(18,29,30),(31,37,36),(31,32,38),
    (32,33,39),(33,34,40),(34,35,41),(35,36,42))

# First smooth the specified edge. Subsequent tuples are entire facial
# rims, in order, with the marked start already chosen. New strands keep
# the lesser label. For a square, pair exterior ports 0-1 and 2-3.
PATHS = {
    4: ((6,2,1), (12,18,30,19), (29,42,36), (35,28,27,41),
        (33,32,31), (24,23,39,40), (22,21), (16,8,15), (17,10,9), (7,11)),
    34: ((40,26,25), (31,36,33,32), (20,19,37), (14,5,13,21),
         (4,12,18), (15,7,6,23), (16,8), (2,1,29), (28,9,3), (17,10)),
    40: ((24,23,39), (41,26,25), (32,22,21,38), (14,5,13), (28,27,35,42),
         (16,8,15), (18,11,17), (37,30,10,9), (7,6), (3,2))}
INPUTS = ((0,0,2),(0,1,1),(1,0,1),(1,1,0))
TESTS = ((0,0,1),(0,1,0))


def colorings(c=(-1,0,1,2)):
    if len(c) == 43:
        yield c
        return
    blocked = {c[j] for row in WEB if len(c) in row for j in row if j < len(c)}
    for t in range(3):
        if t not in blocked:
            yield from colorings(c+(t,))


def check_graph(web):
    assert all(len(set(v)) == 3 for v in web)
    assert set(Counter(k for v in web for k in v).values()) == {2}
    seen = set(web[0])
    while True:
        nxt = {e for v in web if seen.intersection(v) for e in v}
        if seen == nxt:
            break
        seen = nxt
    assert 2*len(seen) == 3*len(web)


def path(edge, rims):
    web = list(WEB)
    check_graph(web)
    circle = None
    for rim in [(edge,), *rims]:
        n = len(rim)
        if n == 1:
            ends = [row for row in web if edge in row]
            assert len(ends) == 2
            ports = tuple(row[(row.index(edge)+j) % 3] for row in ends for j in (1,2))
        else:
            # Check that each ordered rim turn belongs to a single vertex.
            ends = []
            ext = []
            for i, out in enumerate(rim):
                prev = rim[i-1]
                row, = [r for r in web if prev in r and r[r.index(prev)-1] == out]
                ends.append(row)
                ext.append(row[(row.index(prev)+1) % 3])
            assert len(set(ends)) == n == len(set(rim))
            ports = tuple(ext)
        yield rim, ports
        for r in ends:
            web.remove(r)
        if n == 3:
            web.append(ports)
        else:
            joins = [(0,3),(1,2)] if n == 1 else [(i,i+1) for i in range(0,n,2)]
            for i,j in joins:
                a,b = sorted((ports[i],ports[j]))
                if a == b:
                    assert not web and circle is None
                    circle = a
                else:
                    web = [tuple(a if k == b else k for k in r) for r in web]
        if web:
            check_graph(web)
    assert not web and circle
    yield (), (circle,)


def powers(steps, c, dots):
    # At x_i = omega^i, -1/2 equals 1 in the exponent modulo 3.
    p = 0
    slots = []
    for rim, ports in steps:
        x = [c[e] for e in ports]
        y = [c[e] for e in rim]
        if not rim:
            p -= x[0]
            slots.append(x[0])
        elif len(rim) == 1:
            if x != x[::-1]:
                return None
            p -= y[0]
        elif len(rim) == 2:
            if x[0] != x[1]:
                return None
            p += x[0]
            slots.append(y[0])
        elif len(rim) == 3:
            if len(set(x)) != 3:
                return None
        else:
            if x[0] != x[1] or x[2] != x[3]:
                return None
            assert y[1] == y[3]
            if x[0] == x[2]:
                p += x[0] - y[0]
    assert len(slots) == 3
    return tuple((p+sum(a*b for a,b in zip(slots,d))) % 3 for d in dots)


def main():
    paths = {k:list(path(k,r)) for k,r in PATHS.items()}
    cs = list(colorings())
    assert len(cs) == 30
    assert [''.join(map(str,c[1:])) for c in cs[:2]] == [
        '012102021012211020010202121021102120221001',
        '012102021012211020012020121021120120201201']
    expected = {(34,0): ((1,2,1,2),(1,2)), (40,0): ((1,2,1,2),(2,1)),
                (40,1): ((1,2,2,0),(1,0))}
    found = {}
    rows = [[0]*4 for _ in range(4)]
    for idx,c in enumerate(cs):
        a = powers(paths[4],c,INPUTS)
        if a is None:
            continue
        for start,edge in ((0,34),(2,40)):
            b = powers(paths[edge],c,TESTS)
            if b is None:
                continue
            found[edge,idx] = a,b
            for j,t in enumerate(b):
                for k,u in enumerate(a):
                    # The sum over six permutations is omega^m + omega^-m.
                    rows[start+j][k] ^= int((t+u) % 3 != 0)
    assert found == expected
    assert rows == [[1,0,1,0],[0,1,0,1],[1,1,0,0],[0,1,0,0]]
    det = sum(all(rows[i][p[i]] for i in range(4)) for p in permutations(range(4))) % 2
    assert det == 1
    print("Normalized contributions", found)
    print("Closed minor", rows, "determinant", det)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    main()
