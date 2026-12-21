"""Four-corner checks for Jflat Foam Fullerenes.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
Rebuild the four graphs separately, reversing vertex numbering for every
corner. Solve directly for the differential columns in unweighted coordinates.
Run without -O next to the compiled jflat engine.
"""
from pathlib import Path
from subprocess import check_output
from collections import Counter

EXE = str(Path(__file__).resolve().with_name("jflat"))
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
ROOT = (1, 2, 3)


def edges(g):
    return [(i, j) for i in sorted(g) for j in g[i] if i < j]


def build(n, T, edge):
    g = {i: list(map(int, r.split())) for i, r in
         enumerate(check_output([EXE, "export_basis", str(n), str(T)], text=True).splitlines())}
    u, v = edges(g)[edge]
    def legs(x, y):
        j = g[x].index(y)
        return g[x][(j+1)%3], g[x][(j+2)%3]
    a, b = legs(u, v)
    c, d = legs(v, u)
    other = [i for i in g if i not in (u, v)]
    outer = [(x,y) for x,y in edges(g) if x in other and y in other]
    def change(repl):
        return {i: [repl[i] if j in (u, v) else j for j in g[i]] for i in other}
    L1 = change({a:u, b:v, c:v, d:u})
    L1.update({u:[v,d,a], v:[u,b,c]})
    K0 = change({a:b, b:a, c:d, d:c})
    K1 = change({a:d, b:c, c:b, d:a})
    print("graph", n, T, "edge", edge, (u,v), "legs", (a,b,c,d), flush=True)
    return [Corner(h, g, outer, (a,b,c,d), (u,v)) for h in (g,L1,K0,K1)]


def rank(columns):
    piv = {}
    for w in columns:
        while w:
            k = w.bit_length()
            if k not in piv:
                piv[k] = w
                break
            w ^= piv[k]
    return len(piv)


def apply(columns, mask):
    y = 0
    while mask:
        t = mask & -mask
        y ^= columns[t.bit_length()-1]
        mask ^= t
    return y


def pack(s):
    return sum((x & 1) << i for i,x in enumerate(s)), sum((x >> 1) << i for i,x in enumerate(s))


class Corner:
    def __init__(self, h, g, outer, legs, ends):
        old = sorted(h, reverse=True)
        ren = {x:i for i,x in enumerate(old)}
        q = {ren[x]:[ren[y] for y in h[x]] for x in old}
        data = str(len(q))+"\n"+"".join(" ".join(map(str,q[i]))+"\n" for i in range(len(q)))
        it = iter(check_output([EXE, "export_basis"], input=data, text=True).splitlines())
        nt, self.kind = next(it).split()
        self.T = int(nt)
        order = [(old[x],old[y]) for x,y in edges(q)]
        self.rows = {}
        factor = []
        for index in range(self.T):
            s = list(map(int,next(it)))
            color = {}
            for (x,y), k in zip(order,s):
                color[x,y] = color[y,x] = k
            assert all({color[x,y] for y in h[x]} == {0,1,2} for x in h)
            key = tuple(color[x,h[x][next(i for i,y in enumerate(g[x]) if y in ends)]] for x in legs)
            key += tuple(color[e] for e in outer)
            assert key not in self.rows
            self.rows[key] = index
            # Remove the normalization omega^(d_02) using actual cycles.
            unseen = set(h)
            count = 0
            while unseen:
                count += 1
                stack = [unseen.pop()]
                while stack:
                    x = stack.pop()
                    for y in h[x]:
                        if y in unseen and color[x,y]!=1:
                            unseen.remove(y)
                            stack.append(y)
            factor.append(ROOT[-count%3])
        self.deg, self.basis, self.piv = [], [], {}
        for line in it:
            d, raw = line.split()
            z = bytes(MUL[t][int(k)] for t,k in zip(factor,raw))
            a,b = pack(z)
            r = a | (b << self.T)
            coeff = 1 << len(self.deg)
            while r:
                i = r.bit_length()
                if i not in self.piv:
                    self.piv[i] = r,coeff
                    self.deg.append(int(d))
                    self.basis.append(z)
                    break
                t,f = self.piv[i]
                r ^= t
                coeff ^= f
        assert len(self.deg)==self.T and sum(self.deg)==0
        # Pair directly with no boundary weights. Check all specialized Grams.
        bits = list(map(pack,self.basis))
        gram = []
        for i,(a,b) in enumerate(bits):
            row = 0
            for j,(c,d) in enumerate(bits):
                ell = self.deg[i]+self.deg[j]
                assert not (((a&d)^(b&c)^(b&d)).bit_count() & 1)
                if ((a&c)^(b&d)).bit_count() & 1:
                    assert ell>=0 and ell%6==0
                    if not ell:
                        row |= 1<<j
            gram.append(row)
        assert rank(gram)==self.T

    def solve(self, y):
        a,b = pack(y)
        z, out = a | (b<<self.T), 0
        while z:
            v,w = self.piv[z.bit_length()]
            z ^= v
            out ^= w
        return out


def differential(x,y,shift):
    terms = []
    for key,i in x.rows.items():
        if key not in y.rows:
            continue
        colors = {ROOT[j] for j in key[:4]}
        assert len(colors) == (1 if shift==2 else 2)
        if len(colors)==1:
            f = colors.pop()
        else:
            a,b = colors
            f = MUL[a^b][a^b]  # sqrt(x_a+x_b) in F4
        terms.append((i,y.rows[key],MUL[f]))
    high,zero = [],[]
    masks = Counter()
    for j,d in enumerate(y.deg):
        masks[d] |= 1<<j
    for d,v in zip(x.deg,x.basis):
        w = bytearray(y.T)
        for i,j,coeff in terms:
            w[j] = coeff[v[i]]
        c = y.solve(w)
        assert all(d+shift>=e and (d+shift-e)%6==0 for e,mask in masks.items() if mask&c)
        high.append(c)
        zero.append(c & masks[d+shift])
    assert rank(high)==len(terms)
    return high,zero


def check(n,T,e,expected):
    space = build(n,T,e)
    assert space[0].T==T
    ds = [differential(space[i],space[(i+1)%4],d) for i,d in enumerate((1,1,2,1))]
    print("Gram ranks", [x.T for x in space], [x.kind for x in space])
    for t in range(2):
        mat = [d[t] for d in ds]
        ranks = [rank(A) for A in mat]
        for i in range(4):
            assert all(not apply(mat[i],w) for w in mat[i-1])
        h = [x.T-ranks[i]-ranks[i-1] for i,x in enumerate(space)]
        print("E =",1-t,"ranks",ranks,"products zero, H",h,flush=True)
        assert h==(expected if t else [0]*4)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check(36,456,6,[2,0,2,4])
    check(36,456,9,[0,0,0,0])
    check(30,132,14,[0,2,4,2])
    check(36,432,0,[0,2,4,2])
    check(36,462,42,[2,0,2,4])
    check(36,462,0,[0,0,0,0])
    check(36,564,29,[2,0,2,4])
    check(36,564,0,[0,0,0,0])
    check(36,456,2,[2,4,2,0])
    check(36,564,44,[2,4,2,0])
