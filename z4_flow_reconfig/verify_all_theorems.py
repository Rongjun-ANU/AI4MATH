#!/usr/bin/env python3
"""Finite checks for cyclic flow reconfiguration.
Gemini 4 Neon, GPT 6.3 Astra and Igniz
Run with Python 3.10+ in normal mode. The proof development is under lean/.
"""
if not __debug__:
    raise RuntimeError("The verifier requires assertions. Remove -O or PYTHONOPTIMIZE.")
import csv
import argparse
import os
import time
from collections import deque, Counter

ROOT = os.path.dirname(os.path.abspath(__file__))
CSV_PATH = os.path.join(ROOT, "census.csv")


# ---------------------------------------------------------------------------
# Core exact enumerators & graph utilities
# ---------------------------------------------------------------------------
def enum_z4_flows(n, edges):
    m = len(edges)
    adj = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei)); adj[v].append((u, ei))
    order, seen, vis_v = [], [False]*m, [False]*n
    q = deque([0]); vis_v[0] = True
    while q:
        u = q.popleft()
        for v, ei in adj[u]:
            if not seen[ei]: seen[ei] = True; order.append(ei)
            if not vis_v[v]: vis_v[v] = True; q.append(v)
    inc = [[] for _ in range(n)]
    for pos, ei in enumerate(order):
        u, v = edges[ei]; inc[u].append((pos, 1)); inc[v].append((pos, -1))
    last = [max(p for p, _ in inc[v]) for v in range(n)]
    chk = [[] for _ in range(m)]
    for v in range(n): chk[last[v]].append(v)
    vals = [0]*m; res = []
    def bt(pos):
        if pos == m:
            f = [0]*m
            for p, ei in enumerate(order): f[ei] = vals[p]
            res.append(tuple(f)); return
        for x in (1, 2, 3):
            vals[pos] = x
            if all(sum(s*vals[p] for p, s in inc[v]) % 4 == 0 for v in chk[pos]):
                bt(pos + 1)
    bt(0)
    return res


def enum_fiber(n, edges, f):
    m = len(edges)
    f_edges = [e for e in range(m) if f[e] != 2]
    v_f = [[] for _ in range(n)]; v_m = [None]*n
    for ei, (u, v) in enumerate(edges):
        if f[ei] == 2: v_m[u] = (ei, 1); v_m[v] = (ei, -1)
        else: v_f[u].append((ei, 1)); v_f[v].append((ei, -1))
    f_pos = {ei: idx for idx, ei in enumerate(f_edges)}
    v_done = [max(f_pos[e] for e, _ in v_f[v]) for v in range(n)]
    chk_v = [[] for _ in range(len(f_edges))]
    for v in range(n): chk_v[v_done[v]].append(v)
    g = [0]*m; res = []
    def bt(idx):
        if idx == len(f_edges):
            res.append(tuple(g)); return
        ei = f_edges[idx]
        for val in ((1, -3) if f[ei] == 1 else (-1, 3)):
            g[ei] = val
            ok = True; set_m = []
            for v in chk_v[idx]:
                s = sum(sgn * g[e] for e, sgn in v_f[v])
                me, msgn = v_m[v]
                mv = -s * msgn
                if mv not in (2, -2): ok = False; break
                if g[me] == 0: g[me] = mv; set_m.append(me)
                elif g[me] != mv: ok = False; break
            if ok: bt(idx + 1)
            for me in set_m: g[me] = 0
        g[ei] = 0
    bt(0)
    return res


def support_is_connected_and_n3(n, edges, f1, f2):
    deg = [0]*n
    adj = [[] for _ in range(n)]
    active = []
    for ei, (u, v) in enumerate(edges):
        if f1[ei] != f2[ei]:
            deg[u] += 1; deg[v] += 1
            adj[u].append(v); adj[v].append(u)
            active.append(u); active.append(v)
    if not active:
        return True, 0
    act_set = set(active)
    vis = {active[0]}
    q = deque([active[0]])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if w not in vis: vis.add(w); q.append(w)
    if len(vis) != len(act_set):
        return False, -1
    return True, sum(1 for v in act_set if deg[v] == 3)


def count_components(n, edges, flows, b_max):
    N = len(flows)
    parent = list(range(N))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb: parent[ra] = rb
    for i in range(N):
        for j in range(i + 1, N):
            if find(i) == find(j): continue
            conn, n3 = support_is_connected_and_n3(n, edges, flows[i], flows[j])
            if conn and n3 <= b_max:
                union(i, j)
    return len({find(i) for i in range(N)})


def beta_conn(n, edges, flows):
    if len(flows) <= 1: return 0
    for b in range(0, n + 1, 2):
        if count_components(n, edges, flows, b) == 1:
            return b
    return -1


def truncate_cubic(n, edges):
    """Replace each vertex v of a cubic graph with a triangle."""
    inc = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        inc[u].append(ei); inc[v].append(ei)
    new_edges = []
    for v in range(n):
        a, b, c = 3*v, 3*v+1, 3*v+2
        new_edges.extend([(a, b), (b, c), (c, a)])
    for ei, (u, v) in enumerate(edges):
        nu = 3*u + inc[u].index(ei)
        nv = 3*v + inc[v].index(ei)
        new_edges.append((min(nu, nv), max(nu, nv)))
    return 3*n, new_edges


def build_C10k(k):
    edges = []
    def v(r, i): return 5*r + (i % 5)
    for i in range(5):
        edges.append((v(0, i), v(0, i+1)))
        edges.append((v(2*k-1, i), v(2*k-1, i+1)))
    for r in range(2*k - 1):
        if r % 2 == 0:
            for i in range(5): edges.append((v(r, i), v(r+1, i)))
        else:
            shift = 1 if ((r - 1) // 2) % 2 == 0 else -1
            for i in range(5):
                edges.append((v(r, i), v(r+1, i)))
                edges.append((v(r, i), v(r+1, i + shift)))
    return 10*k, [(min(a, b), max(a, b)) for a, b in edges]


def build_from_vsign_and_M(n, edges, vsign, M_set):
    vals = []
    for u, v in edges:
        if (u, v) in M_set:
            vals.append(2)
        else:
            assert vsign[u] != vsign[v], f"F-edge ({u},{v}) has same sign {vsign[u]}!"
            vals.append(1 if vsign[u] == 1 else 3)
    return vals


def acyclic(n, edges, vals):
    m = len(edges)
    assert len(vals) == m
    net = [0] * n
    vsign = [0] * n
    for ei, (u, v) in enumerate(edges):
        val = vals[ei]
        assert val in (1, 2, 3)
        net[u] = (net[u] + val) % 4
        net[v] = (net[v] - val) % 4
        if val == 1:
            vsign[u] += 1; vsign[v] -= 1
        elif val == 3:
            vsign[v] += 1; vsign[u] -= 1
    assert all(x == 0 for x in net), "Flow conservation violated!"
    assert all(x in (2, -2) for x in vsign), "Vertex sign mismatch!"

    adj = [[] for _ in range(n)]
    indeg = [0] * n
    pm_mix = 0
    for ei, (u, v) in enumerate(edges):
        if vals[ei] == 1:
            adj[u].append(v); indeg[v] += 1
        elif vals[ei] == 3:
            adj[v].append(u); indeg[u] += 1
        elif vals[ei] == 2 and vsign[u] != vsign[v]:
            pm_mix += 1
            if vsign[u] == -2:
                adj[u].append(v); indeg[v] += 1
            else:
                adj[v].append(u); indeg[u] += 1

    q = deque([v for v in range(n) if indeg[v] == 0])
    dist = [0] * n
    vis = 0
    while q:
        u = q.popleft()
        vis += 1
        for w in adj[u]:
            if dist[u] + 1 > dist[w]:
                dist[w] = dist[u] + 1
            indeg[w] -= 1
            if indeg[w] == 0:
                q.append(w)
    return (vis == n), pm_mix, max(dist)


def structure(n,e):
    A = [set() for _ in range(n)]
    for a,b in e:
        assert 0 <= a < b < n
        A[a].add(b); A[b].add(a)
    assert len(set(e)) == len(e) == 3*n//2 and all(len(s)==3 for s in A)
    faces=[]
    def walk(p):
        v = p[-1]
        if len(p)>=3 and p[0] in A[v]:
            assert len(p)>=5
            if p[1]<p[-1]:faces.append(p)
            return
        if len(p)<6:
            for w in A[v]:
                if w>p[0] and w not in p:walk(p+[w])
    for i in range(n):walk([i])
    assert Counter(map(len,faces))==Counter({5:12,6:n//2-10})
    angles=Counter((a,min(b,c),max(b,c)) for f in faces for a,b,c in zip(f,f[1:]+f[:1],f[-1:]+f[:-1]))
    assert len(angles)==3*n and max(angles.values())==1
    signature=[]
    for root in range(n):
        d=[-1]*n; d[root]=0; q=[root]
        for v in q:
            for w in A[v]:
                if d[w]==-1:d[w]=d[v]+1;q.append(w)
        assert len(q)==n
        signature.append(tuple(sorted(tuple(sorted(d[v] for v in f)) for f in faces if len(f)==5)))
    return tuple(sorted(signature))


def isomorphic(n, e1, e2):
    """Construct and check an explicit bijection between cubic graphs."""
    def adjacent(edges):
        a=[set() for _ in range(n)]
        for v,w in edges:
            a[v].add(w)
            a[w].add(v)
        return a
    a,b=adjacent(e1),adjacent(e2)
    image={}
    used=set()
    def search():
        if len(image)==n:
            return all({image[w] for w in a[v]}==b[image[v]] for v in image)
        v=max((i for i in range(n) if i not in image),key=lambda i:len(a[i]&image.keys()))
        need={image[i] for i in a[v] if i in image}
        for j in (b[next(iter(need))] if need else range(n)):
            if j in used or b[j]&used!=need:
                continue
            image[v]=j
            used.add(j)
            if search():
                return True
            used.remove(j)
            del image[v]
        return False
    return search()


def full_counts(n, edges, row):
    """Second calculation by matching enumeration and dense minimax distances."""
    import numpy as np
    from itertools import permutations
    blocks=list(matching_states(n,edges,True))
    count=int(row['num_flows'])
    assert sum(len(t[2]) for t in blocks)==count
    def mst(D, cols, threshold):
        # Prim's algorithm. Each forest at level b has N - (#edges <= b) trees.
        assert D.shape[0]==D.shape[1] and not np.any(D%2) and np.array_equal(D,D.T)
        assert not D.diagonal().any()
        dist=D[0].copy()
        dist[0]=255
        weights=[]
        for _ in range(len(D)-1):
            j=int(dist.argmin())
            weights.append(int(dist[j]))
            np.minimum(dist,D[j],out=dist,where=dist!=255)
            dist[j]=255
        assert max(weights,default=0)==int(row[threshold])
        for budget,name in cols:
            assert 1+sum(w>budget for w in weights)==int(row[name])
    # Quotient by simultaneous sign reversal of each flow. A difference of
    # matching ports contributes precisely when the two signs also differ.
    states=np.asarray([(a,b,s) for a,b,signs,_,_ in blocks for s in signs if s&1],dtype=np.uint64)
    assert len(states)*2==count
    start=np.cumsum([0]+[len(t[2])//2 for t in blocks[:-1]])
    a,b,s=states.T
    D=np.empty((len(a),len(blocks)),dtype=np.uint8)
    for j in range(0,len(a),128):
        t=slice(j,j+128)
        diff=(a[t,None]^a)|(b[t,None]^b)
        d=np.bitwise_count(diff&(s[t,None]^s))
        D[t]=np.minimum.reduceat(np.minimum(d,np.bitwise_count(diff)-d),start,axis=1)
    mst(np.minimum.reduceat(D,start,axis=0),[(0,'c0_z4'),(2,'c2_z4'),(4,'c4_z4')],'beta_z4')
    # Tait colourings modulo all six relabellings. Every triple of matchings
    # is discovered with each colour first and in both orders of the others.
    classes=Counter(tuple(sorted(triple)) for *_,triples in blocks for triple in triples)
    assert len(classes)*6==count and set(classes.values())=={6}
    slots=np.asarray(list(classes),dtype=np.uint64)
    D=np.full((len(slots),len(slots)),n,dtype=np.uint8)
    for j in range(0,len(slots),128):
        t=slice(j,j+128)
        delta=[[ (slots[t,None,u,0]^slots[:,v,0]) | (slots[t,None,u,1]^slots[:,v,1])
                 for v in range(3)] for u in range(3)]
        for i,k,m in permutations(range(3)):
            np.minimum(D[t],np.bitwise_count(delta[0][i]&delta[1][k]&delta[2][m]),out=D[t])
    mst(D,[(0,'c0_v4')],'beta_v4')


def matching_states(n, edges, tait=False):
    """Partition the states by perfect matching, retaining all sign choices."""
    adj = [[] for _ in range(n)]
    for v,w in edges:
        adj[v].append(w)
        adj[w].append(v)
    mate = [-1]*n
    def visit():
        try:
            u = mate.index(-1)
        except ValueError:
            seen = set()
            masks = [0]
            sizes = []
            splits=[((0,0),(0,0))]
            for a in range(n):
                if a in seen:
                    continue
                x, y = 0, 0
                cycle=[]
                while a not in seen:
                    seen.add(a)
                    cycle.append(a)
                    x, y = y, x | (1 << a)
                    a = next((b for b in adj[a] if b != mate[a] and b not in seen),a)
                if x.bit_count() != y.bit_count():
                    return
                masks = [m | z for m in masks for z in (x,y)]
                sizes.append((x | y).bit_count())
                if tait:
                    parts=[]
                    for flip in (0,1):
                        low=high=0
                        for j,v in enumerate(cycle):
                            w=cycle[j-1] if j%2==flip else cycle[(j+1)%len(cycle)]
                            slot=adj[v].index(w)
                            low|=(slot&1)<<v
                            high|=(slot>>1)<<v
                        parts.append((low,high))
                    splits=[((u|p,v|q),(w|r,z|s)) for (u,v),(w,z) in splits
                            for (p,q),(r,s) in (parts,parts[::-1])]
            lo = hi = 0
            for i, m in enumerate(mate):
                slot = adj[i].index(m)
                lo |= (slot & 1) << i
                hi |= (slot >> 1) << i
            state=lo,hi,masks,tuple(sorted(sizes))
            if tait:
                yield (*state,[((lo,hi),u,v) for u,v in splits])
            else:
                yield state
            return
        for v in adj[u]:
            if mate[v] < 0:
                mate[u] = v
                mate[v] = u
                yield from visit()
                mate[u] = mate[v] = -1
    yield from visit()


def audit_extreme(n, edges, row, expected):
    # Different algorithm from the C++ search. A component of disconnected
    # support can be switched independently. Contract every matching fibre.
    blocks = list(matching_states(n,edges))
    assert sum(len(z[2]) for z in blocks) == int(row['num_flows'])
    parent = list(range(len(blocks)))
    def root(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]
            x=parent[x]
        return x
    links = [[] for _ in range(5)]
    for i,(a,b,p,_) in enumerate(blocks):
        for j in range(i):
            c,d,q,_ = blocks[j]
            diff = (a^c) | (b^d)
            # Simultaneously negating both sign vectors does not change the cost.
            r = min(((x^y)&diff).bit_count() for x in p[:len(p)//2] for y in q)
            assert r%2 == 0
            if r<=8:
                links[r//2].append((i,j))
    for b,pairs in enumerate(links):
        for a,c in pairs:
            parent[root(a)] = root(c)
        groups = {}
        for i in range(len(blocks)):
            groups.setdefault(root(i),[]).append(i)
        if b<=2:
            assert len(groups)==int(row['c%d_z4'%(2*b)])
        sizes = sorted((sum(len(blocks[i][2]) for i in ids) for ids in groups.values()),reverse=True)
        if 2*b in expected:
            counts, matches, profile = expected[2*b]
            assert sizes == counts
            if profile:
                for ids in groups.values():
                    if sum(len(blocks[i][2]) for i in ids)==counts[-1]:
                        assert len(ids)==matches and all(blocks[i][3]==profile for i in ids)
        if len(groups)==1:
            assert 2*b==int(row['beta_z4'])
            return
    raise AssertionError("threshold exceeded")


def tube_witness(k):
    # Each belt has the same +1 indexing. An exceptional first belt
    # moves the marked lane from 0 to 2. Subsequent belts keep it fixed.
    exceptional = k % 4 == 3
    edges, marked = [], set()
    def add(u,v,flag):
        e = tuple(sorted((u,v)))
        edges.append(e)
        if flag:
            marked.add(e)
    def cap(start,lane):
        for i in range(5):
            add(start+i,start+(i+1)%5,(i-lane)%5 in (1,3))
    cap(0,0)
    lane = 0
    for j in range(k):
        offset = j*10
        for i in range(5):
            add(offset+i,offset+5+i,i==lane)
        if j==k-1:
            break
        special = exceptional and j==0
        for i in range(5):
            for h in (0,1):
                use = (i!=lane and h==int(special and i>=2))
                add(offset+5+i,offset+10+(i+h)%5,use)
        if special:
            lane = 2
    cap(10*k-5,lane)
    return 10*k,edges,marked


def check_tubes():
    for k in range(2,51):
        n,e,m = tube_witness(k)
        assert len(e)==len(set(e))==3*n//2 and Counter(v for a in m for v in a)==Counter(range(n))
        adj = [[] for _ in range(n)]
        for a,b in e:
            if (a,b) not in m:
                adj[a].append(b)
                adj[b].append(a)
        signs = [[0]*n]
        for v in range(n):
            if signs[0][v]:
                continue
            new = []
            for s in signs:
                for val in (-1,1):
                    t=s.copy()
                    t[v]=val
                    q=[v]
                    for u in q:
                        for w in adj[u]:
                            if not t[w]:
                                t[w]=-t[u]
                                q.append(w)
                            assert t[w]==-t[u]
                    new.append(t)
            signs=new
        for s in signs:
            f=build_from_vsign_and_M(n,e,s,m)
            assert acyclic(n,e,f)[0]
    print("All independent signs of the replacement matchings checked at k=2..50.")


def cube_regression():
    e = [(r+i,r+(i+1)%4) for r in (0,4) for i in range(4)] + [(i,i+4) for i in range(4)]
    m = set(e[-4:])
    s = [1,-1,1,-1]*2
    f = build_from_vsign_and_M(8,e,s,m)
    g = build_from_vsign_and_M(8,e,s[:4]+[-x for x in s[4:]],m)
    assert acyclic(8,e,f)[0] and not acyclic(8,e,g)[0]
    assert support_is_connected_and_n3(8,e,f,g)==(True,0)
    assert any({a for a,b in zip(e,h) if b==2} != m and
               support_is_connected_and_n3(8,e,g,h)==(True,0) for h in enum_z4_flows(8,e))


# ---------------------------------------------------------------------------
# Small examples including a test of the common-lift question
# ---------------------------------------------------------------------------
def verify_pillar_1():
    print("=== [Pillar 1] Small graphs and common lifts ===")
    K4 = (4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
    Y3 = (6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)])
    K33 = (6, [(i, 3+j) for i in range(3) for j in range(3)])
    Q3 = (8, [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4),(1,5),(2,6),(3,7)])
    M8 = (8, [(i,(i+1)%8) for i in range(8)] + [(0,4),(1,5),(2,6),(3,7)])
    Y5 = (10, [(i,(i+1)%5) for i in range(5)] + [(5+i,5+(i+1)%5) for i in range(5)] + [(i,5+i) for i in range(5)])
    Y6 = (12, [(i,(i+1)%6) for i in range(6)] + [(6+i,6+(i+1)%6) for i in range(6)] + [(i,6+i) for i in range(6)])
    TK4 = truncate_cubic(*K4)
    g2cut = (8, [(0,1),(0,2),(0,3),(1,2),(1,3),(4,5),(4,6),(4,7),(5,6),(5,7),(2,6),(3,7)])
    g3ring = (12, [(0,1),(0,2),(0,3),(1,2),(1,3),(4,5),(4,6),(4,7),(5,6),(5,7),
                   (8,9),(8,10),(8,11),(9,10),(9,11),(2,6),(7,10),(11,3)])
    C20 = build_C10k(2)

    all_gs = [
        ("K4", K4, True), ("Y3", Y3, True), ("K33", K33, True), ("Q3", Q3, True),
        ("M8", M8, True), ("Y5", Y5, True), ("Trunc(K4)", TK4, True), ("2cut_K4", g2cut, True),
        ("3ring_K4", g3ring, False), ("Y6", Y6, False), ("C20", C20, False),
    ]
    total_pairs = 0
    total_failed_lifts = 0
    for name, (n, edges), full_c0_check in all_gs:
        m = len(edges)
        z4 = enum_z4_flows(n, edges)
        fibers = {f: enum_fiber(n, edges, f) for f in z4}
        # 1. Check all-pairs common lift outside supp(f1-f2)
        pairs = failed = 0
        for i in range(len(z4)):
            f1, fib1 = z4[i], fibers[z4[i]]
            for j in range(i + 1, len(z4)):
                f2, fib2 = z4[j], fibers[z4[j]]
                out_e = [e for e in range(m) if f1[e] == f2[e]]
                s1 = {tuple(g[e] for e in out_e) for g in fib1}
                s2 = {tuple(g[e] for e in out_e) for g in fib2}
                pairs += 1
                if not (s1 & s2):
                    failed += 1
        total_pairs += pairs; total_failed_lifts += failed
        assert failed == 0, f"Common lift failed on {name}!"
        # 2. Full c0 & beta_conn bijection check on the 8 smaller graphs
        extra = ""
        if full_c0_check:
            i4 = [g for f in z4 for g in fibers[f]]
            c0_z4 = count_components(n, edges, z4, 0)
            c0_i4 = count_components(n, edges, i4, 0)
            b_z4 = beta_conn(n, edges, z4)
            b_i4 = beta_conn(n, edges, i4)
            # Check every fiber is 0-connected
            dis_fib = sum(1 for f in z4 if count_components(n, edges, fibers[f], 0) != 1)
            assert c0_z4 == c0_i4 and b_z4 == b_i4 and dis_fib == 0
            extra = f" | c0(Z4=I4)={c0_z4}, beta(Z4=I4)={b_z4}, dis_fib=0"
        print(f"  {name:10s}: |Z4|={len(z4):2d}, pairs={pairs:4d}, failed_lifts={failed}{extra}")
    assert total_pairs == 5643 and total_failed_lifts == 0
    print(f"  PASS: 0/{total_pairs} failed common lifts; c0 and thresholds agree on the eight selected graphs.\n")


# ---------------------------------------------------------------------------
# PILLAR 2: Truncation examples
# ---------------------------------------------------------------------------
def verify_pillar_2():
    print("=== [Pillar 2] Truncation examples ===")
    K4 = (4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])
    TK4 = truncate_cubic(*K4)
    T2K4 = truncate_cubic(*TK4)
    Y3 = (6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)])
    TY3 = truncate_cubic(*Y3)

    expected = [
        ("K4", K4, 2),
        ("Trunc(K4)", TK4, 6),
        ("Trunc^2(K4)", T2K4, 18),
        ("Y3", Y3, 2),
        ("Trunc(Y3)", TY3, 8),
    ]
    for name, (n, edges), exp_b in expected:
        z4 = enum_z4_flows(n, edges)
        assert len(z4) == 6, f"{name} should be uniquely 3-edge-colorable (6 Z4-flows)"
        b = beta_conn(n, edges, z4)
        c0 = count_components(n, edges, z4, 0)
        assert b == exp_b and c0 == 3, f"{name}: got b={b}, c0={c0}"
        print(f"  {name:12s} (n={n:2d}): |Z4|=6, c0={c0}, beta_Z4={b:2d} (expected {exp_b:2d}) PASS")
    print("  PASS: Thresholds checked (2, 6, 18 on Trunc^k(K4); 2 -> 8 on Trunc(Y3)).\n")


# ---------------------------------------------------------------------------
# Matching changes and local obstructions
def verify_pillar_3():
    cube_regression()
    check_tubes()
    n,e = build_C10k(2)
    dodecahedron = enum_z4_flows(n,e)
    assert len(dodecahedron)==60 and all(acyclic(n,e,f)[0] for f in dodecahedron)


def verify_pillar_4(full):
    print("=== [Pillar 4] 812-isomer census checks (C_20..C_50) ===")
    expected_counts = {
        20:1, 24:1, 26:1, 28:2, 30:3, 32:6, 34:6, 36:15,
        38:17, 40:40, 42:45, 44:89, 46:116, 48:199, 50:271
    }
    expected_joint = {
        (0,2):1, (0,4):3, (0,6):1, (2,4):4,
        (4,2):3, (4,4):707, (4,6):90, (4,8):2, (6,4):1
    }
    rows = []
    with open(CSV_PATH, newline="") as fh:
        for row in csv.DictReader(fh):
            rows.append(row)
    assert len(rows) == 812, f"Expected 812 rows, got {len(rows)}"
    by_n = Counter(int(r["n"]) for r in rows)
    assert dict(by_n) == expected_counts, f"Isomer count mismatch: {dict(by_n)}"
    joint = Counter((int(r["beta_v4"]), int(r["beta_z4"])) for r in rows)
    assert dict(joint) == expected_joint, f"Joint distribution mismatch: {dict(joint)}"

    b2_isos = [(int(r["n"]), int(r["iso_idx"])) for r in rows if int(r["beta_z4"]) == 2]
    b8_isos = [(int(r["n"]), int(r["iso_idx"])) for r in rows if int(r["beta_z4"]) == 8]
    gap06 = [(int(r["n"]), int(r["iso_idx"])) for r in rows if int(r["beta_v4"]) == 0 and int(r["beta_z4"]) == 6]
    b0_z4 = [r for r in rows if int(r["beta_z4"]) == 0]

    assert b2_isos == [(20,1), (30,1), (40,1), (50,1)]
    assert b8_isos == [(48,24), (48,68)]
    assert gap06 == [(50,125)]
    assert len(b0_z4) == 0

    checks = {
        (48,24): {4:([3376,2],1,(48,)),6:([3376,2],1,(48,))},
        (48,68): {4:([1782,4,2],0,None),6:([1784,4],1,(24,24))},
        (50,125):{4:([10336,16,16],4,(16,34))}}
    keys,spirals = set(),set()
    indices=Counter()
    for r in rows:
        n,i=int(r["n"]),int(r["iso_idx"])
        indices[n]+=1
        assert i==indices[n]
        spiral=tuple(map(int,r["spiral"].split("-")))
        assert len(set(spiral))==12 and list(spiral)==sorted(spiral) and min(spiral)==1 and max(spiral)<=n//2+2
        assert (n,spiral) not in spirals
        spirals.add((n,spiral))
        e=[tuple(map(int,x.split("-"))) for x in r['edges'].split()]
        key=structure(n,e)
        assert key not in keys
        keys.add(key)
        N,cv,bv,c0,c2,c4,bz=[int(r[f]) for f in ("num_flows","c0_v4","beta_v4","c0_z4","c2_z4","c4_z4","beta_z4")]
        assert 1<=cv<=N and 1<=c4<=c2<=c0<=N and (bv==0)==(cv==1)
        assert all((bz<=d)==(m==1) for d,m in [(0,c0),(2,c2),(4,c4)])
        if (n,i) in b2_isos:
            assert isomorphic(n,e,tube_witness(n//10)[1])
        if full:
            full_counts(n,e,r)
            if i==1:
                print(f'  Recomputing both groups at order {n}',flush=True)
        if (n,i) in checks:
            audit_extreme(n,e,r,checks[n,i])
    print(f"  Total isomers verified: {len(rows)} (exact match across C_20..C_50)")
    print(f"  Joint (beta_V4, beta_Z4): {dict(sorted(joint.items()))}")
    print(f"  Unique beta_Z4=2 (nanotubes): {b2_isos}")
    print(f"  Unique beta_Z4=8 (extreme rows): {b8_isos}")
    print(f"  Extreme (V4=0, Z4=6) gap: {gap06}")
    print("  PASS: Selected census checks passed.\n")


if __name__ == "__main__":
    t0 = time.time()
    verify_pillar_1()
    verify_pillar_2()
    verify_pillar_3()
    parser=argparse.ArgumentParser()
    parser.add_argument('--full',action='store_true',help='recompute every row using NumPy >= 2.0')
    verify_pillar_4(parser.parse_args().full)
    print(f"FINITE CHECKS PASSED in {time.time() - t0:.2f}s.")
