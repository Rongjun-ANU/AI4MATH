#!/usr/bin/env python3
"""Independent bitset and meet-in-the-middle census.
Gemini 4 Neon, GPT 6.3 Astra and Igniz
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement as tuples, product
from math import comb
from functools import cache
import sys
from array import array
from bisect import bisect_left


def graphs():
    p = [(i, (i+1)%5) for i in range(5)] + [
        (i+5, (i+2)%5+5) for i in range(5)] + [(i, i+5) for i in range(5)]
    yield 'P', 10, p
    for name, pair in [('B1', (3, 8)), ('B2', (2, 3))]:
        e = [a for a in p if a not in [(0, 1), pair]]
        e += [(i+8, j+8) for i, j in p if min(i, j) >= 2]
        yield name, 18, e+[(0, 12), (1, 13), (pair[0], 10), (pair[1], 14)]
    for t in (0, 1):
        e = []
        for k in range(3):
            a, b = 7*k-3, 7*((k+1)%3)-3
            e += [(a+i, a+j) for i, j in p if min(i, j) >= 3]
            x = int(k == 0 and t)
            e += [(21, a+6), (a+3, b+4+x), (a+7, b+5-x)]
        yield 'L'+str(t+1), 22, e
    for k in (5, 7):
        e = []
        for i in range(k):
            for j in (1, 2, 3):
                h = 5-j if i == k-1 and j >= 2 else j
                e.extend([(i, i+j*k), (i+j*k, (i+1)%k+h*k)])
        yield 'J'+str(k), 4*k, e


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def matchings(n, edges):
    adj = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        assert a != b
        adj[a].append((b, i))
        adj[b].append((a, i))
    assert all(len(x) == 3 and len(set(v for v, _ in x)) == 3 for x in adj)

    def extend(free):
        if not free:
            yield 0
            return
        v = next(bits(free))
        for w, i in adj[v]:
            if free >> w & 1:
                for rest in extend(free ^ (1 << v) ^ (1 << w)):
                    yield rest | (1 << i)
    return sorted(extend((1 << n)-1))


def ordinary(pm, m, k):
    # Join a sorted prefix to all suffix pairs covering its missing edges.
    pairs = list(tuples(pm, 2))
    index = [sum(1 << i for i, (a, b) in enumerate(pairs) if (a|b) >> e & 1)
             for e in range(m)]
    full = (1 << m)-1
    for prefix in tuples(pm, k-2):
        need = full
        for x in prefix:
            need &= ~x
        hits = (1 << len(pairs))-1
        for e in bits(need):
            hits &= index[e]
            if not hits:
                break
        for i in bits(hits):
            if pairs[i][0] >= prefix[-1]:
                yield prefix + pairs[i]


def double(pm, m):
    full = (1 << m)-1
    table = defaultdict(list)
    for a, b, c in tuples(pm, 3):
        if not a & b & c:
            table[a|b|c, (a&b)|(a&c)|(b&c)].append((a, b, c))
    for (one, two), left in table.items():
        right = table.get((full ^ two, full ^ one), ())
        for x in left:
            for y in right:
                if x[-1] <= y[0]:
                    yield x+y


def large_five(pm, m, cycles):
    """Compact component calculation for the 2,992,416 J7 five-covers."""
    assert 0 < len(pm) <= 256
    number = {x: i for i, x in enumerate(pm)}
    keys = array('Q', (sum(number[x] << (8*(4-i)) for i, x in enumerate(c))
                       for c in ordinary(pm, m, 5)))
    assert all(a < b for a, b in zip(keys, keys[1:]))
    size = len(keys)
    p, f, u = (array('i', [-1])*size for _ in range(3))

    def root(a, x):
        while a[x] >= 0:
            if a[a[x]] >= 0:
                a[x] = a[a[x]]
            x = a[x]
        return x

    def merge(a, x, y):
        x, y = root(a, x), root(a, y)
        if x != y:
            if a[x] > a[y]:
                x, y = y, x
            a[x] += a[y]
            a[y] = x

    def find(t):
        a, b, c, d, e = sorted(t)
        z = a<<32 | b<<24 | c<<16 | d<<8 | e
        j = bisect_left(keys, z)
        assert keys[j] == z
        return j

    @cache
    def switches(x, y):
        # Use only edges toward lexicographically smaller pairs.
        return {tuple(sorted((number[pm[x]^d], number[pm[y]^d])))
                for d in cycles(pm[x]^pm[y])
                if min(number[pm[x]^d], number[pm[y]^d]) < x}

    possible = [sum(1 << i for i, x in enumerate(pm) if x >> e & 1)
                for e in range(m)]

    @cache
    def least(need):
        cand = (1 << len(pm))-1
        for e in bits(need):
            cand &= possible[e]
        return next(bits(cand))

    @cache
    def towards(x, z):
        """One legal alternating-cycle flip toward a fixed completion."""
        diff = pm[x] ^ pm[z]
        component = cycles(diff)[0]
        y = number[pm[x] ^ component]
        assert cycles(pm[x] ^ pm[y]) == (component,)
        assert (pm[y] ^ pm[z]) < diff
        assert (pm[x] & pm[z]) & ~pm[y] == 0
        return y

    pairs = list(combinations(range(5), 2))
    for i, key in enumerate(keys):
        row = list(key.to_bytes(5, 'big'))
        one = two = 0
        for x in row:
            two |= one & pm[x]
            one |= pm[x]
        for a, b in pairs:
            for x, y in switches(row[a], row[b]):
                t = row.copy()
                t[a], t[b] = x, y
                j = find(t)
                merge(p, i, j)
                merge(u, i, j)
        # Keep a tree of actual flips for each four-layer remainder.
        # Its target depends only on the uncovered edges. The difference
        # from that target decreases strictly at each selected edge.
        assert one == (1 << m) - 1
        for a, x in enumerate(row):
            required = pm[x] & ~two
            z = least(required)
            if z != x:
                t = row.copy()
                t[a] = towards(x, z)
                assert required & ~pm[t[a]] == 0
                j = find(t)
                assert i != j
                merge(f, i, j)
                merge(u, i, j)
    groups = {}
    for i, key in enumerate(keys):
        one = two = three = 0
        for x in key.to_bytes(5, 'big'):
            assert not three & pm[x]
            three |= two & pm[x]
            two |= one & pm[x]
            one |= pm[x]
        profile = (three << m) | two
        r = root(p, i)
        if groups.setdefault(profile, r) != r:
            groups[profile] = -1

    def hist(a):
        h = Counter(-x for x in a if x < 0)
        return ','.join(f'{s}x{h[s]}' for s in sorted(h))
    print('J7', len(pm), 5, size, len(groups), sum(x < 0 for x in groups.values()),
          hist(p), hist(f), hist(u), flush=True)


def rail_test(d, s):
    path = [0]
    for a, b in zip(d, s):
        path.append((path[-1]+a-b) % 3)
    t = path.pop()  # seam, not a second swap opportunity
    letters = [x for x in path if (t-x) % 3 != x]
    return sum(x != y for x, y in zip(letters, letters[1:])) >= 2


def flower_checks(k, layers, pm, states, pair, flip):
    # Interface 0 is the reflected last link. Each claw in graphs() has
    # three successive spoke/outgoing pairs.
    def word(x):
        out = [next(j for j in range(3) if x >> (6*i+2*j+1) & 1) for i in range(k)]
        r = [(-out[-1]) % 3] + out
        assert all(a != b for a, b in zip(r, r[1:]))
        return tuple(1 if (b-a) % 3 == 1 else -1 for a, b in zip(r, r[1:]))

    turns = {x: word(x) for x in pm}
    assert len(set(turns.values())) == len(pm) == 2**k
    sig = []
    if layers == 4:
        assert 24*len(states) == 6**k-3*4**k+3*2**k
        realized = set()
        for c in states:
            one = two = 0
            for x in c:
                two |= one & x
                one |= x
            d = turns[two]
            t = tuple(sum(turns[x][i] for x in c)-d[i] for i in range(k))
            assert all(abs(x) == 3 for x in t)
            s = tuple(x//3 for x in t)
            sig.append(s)
            realized.add((d,s))
        assert realized == {(d,s) for d in turns.values() for s in turns.values()
                            if rail_test(d,s)}
        for pos in (0,1):
            sizes = Counter(r[pos] for r in realized)
            assert len(sizes) == 2**k and min(sizes.values()) >= 5*2**(k-5)
    else:
        assert 720*len(states) == 10**k-5*(-2)**k-5*4**k
        for c in states:
            s = tuple(sum(turns[x][i] for x in c) for i in range(k))
            assert set(s) <= {-6,0,6}
            sig.append(s)
        multiplicity = Counter(sig)
        assert len(multiplicity) == sum(comb(k,r)*2**(k-r) for r in range(3,k+1))
        for s in product((-6,0,6), repeat=k):
            r = s.count(0)
            assert 720*multiplicity[s] == 8**r-5*(-4)**r-5*2**r+9*(-2)**r
    for i, s in enumerate(sig):
        assert all(sig[j] == s for j in pair[i] | flip[i])


def analyze(name, n, edges, five=False, inspect=None):
    pm = matchings(n, edges)
    m = len(edges)
    around = [sum(1 << j for j, edge in enumerate(edges) if v in edge)
              for v in range(n)]
    line = [around[v]|around[w] for v, w in edges]

    @cache
    def cycles(diff):
        out = []
        while diff:
            part = diff & -diff
            stack = part
            while stack:
                e = next(bits(stack))
                new = (line[e] & diff) & ~part
                stack = (stack ^ (1 << e)) | new
                part |= new
            out.append(part)
            diff ^= part
        return tuple(out)

    for k in ([4, 5, 6] if five else [4, 6]):
        if name == 'J7' and k == 5:
            large_five(pm, m, cycles)
            continue
        states = list(double(pm, m) if k == 6 else ordinary(pm, m, k))
        ix = {c: j for j, c in enumerate(states)}
        assert len(ix) == len(states)
        pair, flip = ([set() for _ in states] for _ in range(2))
        holes = defaultdict(list)
        groups = defaultdict(list)
        for i, c in enumerate(states):
            profile = tuple(sum(x >> e & 1 for x in c) for e in range(m))
            assert min(profile) >= 1 and (k != 6 or set(profile) == {2})
            groups[profile].append(i)
            for a, b in combinations(range(k), 2):
                for d in cycles(c[a] ^ c[b]):
                    y = list(c)
                    y[a] ^= d
                    y[b] ^= d
                    j = ix[tuple(sorted(y))]
                    if j != i:
                        pair[i].add(j)
            if k < 6:
                for a in range(k):
                    rest = c[:a] + c[a+1:]
                    for j, x in holes[rest]:
                        if len(cycles(c[a] ^ x)) == 1:
                            flip[i].add(j)
                            flip[j].add(i)
                    holes[rest].append((i, c[a]))

        def components(adj):
            labels, hist = {}, Counter()
            for i in range(len(adj)):
                if i in labels:
                    continue
                labels[i] = i
                stack = [i]
                for v in stack:
                    for w in adj[v]:
                        assert v in adj[w] and v != w
                        if w not in labels:
                            labels[w] = i
                            stack.append(w)
                hist[len(stack)] += 1
            return labels, hist

        def summary(hist):
            return ','.join(f'{s}x{hist[s]}' for s in sorted(hist)) or '-'

        if name.startswith('J') and k != 5:
            flower_checks(n//4, k, pm, states, pair, flip)
        labels, h = components(pair)
        split = sum(len({labels[i] for i in g}) > 1 for g in groups.values())
        both = [a|b for a, b in zip(pair, flip)]
        print(name, len(pm), k, len(states), len(groups), split, summary(h),
              summary(components(flip)[1]) if k < 6 else '-',
              summary(components(both)[1]), flush=True)
        if inspect:
            inspect(name, k, edges, pm, states, pair, flip, groups, cycles)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    if sys.argv[1:] not in ([], ['--five']):
        raise SystemExit('Usage: verify_covers.py [--five]')
    for graph in graphs():
        analyze(*graph, five='--five' in sys.argv)
