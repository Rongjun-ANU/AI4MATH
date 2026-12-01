#!/usr/bin/env python3
"""
verify_all.py
===============================================================================
Unified independent Python 3 verification suite for:
  "Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic
   Graphs and Fullerenes"

Zero logic is shared with fullerene_beta_census.cpp. Verifies:
  Part 1 (Independent Cross-Validation):
    - Dodecahedron C_20, C_24, C_20 #_3 K_4, Trunc(C_20), and C_60(I_h)
      built directly from explicit planar coordinates / icosahedral truncation.
  Part 2 (Theorem 5.1 — Infinite (5,0) Nanotube Family C_{10k}, k >= 5):
    - Lemmas A, B, C, D (60 states, unique belt filling, Cap_3/Cap_4 2 classes,
      explicit 18-edge Cap_3 K_4-bridge, Z_2 flip connectivity, South-cap 3x10).
  Part 3 (Theorem 5.2 — Infinite (6,0) Nanotube Family C_{12k}, k >= 2):
    - Multiplicity-sector conservation & exact 2-periodic parity automaton;
      (2,2,2) Cap_3/Z_2/South-hex connectivity; explicit odd-k (2,3)-Kempe
      escape (n_3=0) and even-k fixed-top-cap K_4-bridge (V_3={4,9,16,21}).
"""

from collections import Counter, deque
from itertools import permutations, product

EVENS = {(1, 2, 3), (2, 3, 1), (3, 1, 2)}


# =============================================================================
# PART 1: INDEPENDENT CROSS-VALIDATION (C_20, C_24, TRUNCATION, C_60)
# =============================================================================

def all_taits_mod_s3(n, adj):
    edges, e_idx = [], {}
    for u in range(n):
        for v in adj[u]:
            if u < v:
                e_idx[(u, v)] = e_idx[(v, u)] = len(edges)
                edges.append((u, v))
    m = len(edges)
    color = [-1] * m
    used = [set() for _ in range(n)]
    e0 = [e_idx[(0, v)] for v in adj[0]]
    for c, eid in enumerate(e0):
        color[eid] = c
        u, v = edges[eid]
        used[u].add(c)
        used[v].add(c)
    sols = []

    def bt():
        best_e, best_opts = -1, None
        for eid in range(m):
            if color[eid] != -1:
                continue
            u, v = edges[eid]
            opts = [c for c in (0, 1, 2) if c not in used[u] and c not in used[v]]
            if not opts:
                return
            if best_opts is None or len(opts) < len(best_opts):
                best_e, best_opts = eid, opts
                if len(opts) == 1:
                    break
        if best_e == -1:
            sols.append(tuple(color))
            return
        u, v = edges[best_e]
        for c in best_opts:
            color[best_e] = c
            used[u].add(c)
            used[v].add(c)
            bt()
            color[best_e] = -1
            used[u].remove(c)
            used[v].remove(c)

    bt()
    return edges, e_idx, e0, sols


def kempe_classes_012(n, adj, e_idx, e0, sols):
    sol_to_id = {s: i for i, s in enumerate(sols)}

    def canon(col):
        perm = {col[e0[0]]: 0, col[e0[1]]: 1, col[e0[2]]: 2}
        return tuple(perm[c] for c in col)

    comp = [-1] * len(sols)
    classes = []
    for i in range(len(sols)):
        if comp[i] != -1:
            continue
        cid = len(classes)
        cl = []
        q = deque([i])
        comp[i] = cid
        while q:
            cur = q.popleft()
            cl.append(cur)
            col = sols[cur]
            for c1, c2 in ((0, 1), (0, 2), (1, 2)):
                vis = [False] * n
                for s in range(n):
                    if vis[s]:
                        continue
                    cyc = []
                    u, prev = s, -1
                    while not vis[u]:
                        vis[u] = True
                        for v in adj[u]:
                            eid = e_idx[(u, v)]
                            if eid != prev and col[eid] in (c1, c2):
                                cyc.append(eid)
                                prev = eid
                                u = v
                                break
                    nxt = list(col)
                    for eid in cyc:
                        nxt[eid] = c2 if nxt[eid] == c1 else c1
                    nid = sol_to_id[canon(nxt)]
                    if comp[nid] == -1:
                        comp[nid] = cid
                        q.append(nid)
        classes.append(cl)
    return classes


def direct_n3_and_edges(n, adj, e_idx, c1, c2):
    best_n3, best_eh = 10**9, 10**9
    for perm in permutations((0, 1, 2)):
        n3, eh_2 = 0, 0
        for u in range(n):
            diff = sum(c1[e_idx[(u, v)]] != perm[c2[e_idx[(u, v)]]] for v in adj[u])
            if diff == 3:
                n3 += 1
            eh_2 += diff
        eh = eh_2 // 2
        if n3 < best_n3 or (n3 == best_n3 and eh < best_eh):
            best_n3, best_eh = n3, eh
    return best_n3, best_eh


def vigneron_nplus_012(n, adj, e_idx, col):
    ev0 = {(0, 1, 2), (1, 2, 0), (2, 0, 1)}
    return sum(1 for u in range(n) if tuple(col[e_idx[(u, v)]] for v in adj[u]) in ev0)


def analyze_naive(name, adj):
    n = len(adj)
    edges, e_idx, e0, sols = all_taits_mod_s3(n, adj)
    classes = kempe_classes_012(n, adj, e_idx, e0, sols)
    K = len(classes)
    class_par = []
    for cl in classes:
        ps = {vigneron_nplus_012(n, adj, e_idx, sols[i]) % 4 for i in cl}
        assert len(ps) == 1
        class_par.append(next(iter(ps)))
    b_dist = [[0] * K for _ in range(K)]
    b_eh = [[0] * K for _ in range(K)]
    for a in range(K):
        for b in range(a + 1, K):
            bn3, beh = 10**9, 10**9
            for i in classes[a]:
                for j in classes[b]:
                    n3, eh = direct_n3_and_edges(n, adj, e_idx, sols[i], sols[j])
                    if n3 < bn3 or (n3 == bn3 and eh < beh):
                        bn3, beh = n3, eh
            b_dist[a][b] = b_dist[b][a] = bn3
            b_eh[a][b] = b_eh[b][a] = beh
            if class_par[a] != class_par[b]:
                assert bn3 >= 4
    beta_min = min(b_dist[a][b] for a in range(K) for b in range(a + 1, K))
    in_mst, key = [False] * K, [10**9] * K
    key[0], beta_conn = 0, 0
    for _ in range(K):
        u = min((v for v in range(K) if not in_mst[v]), key=lambda v: key[v])
        in_mst[u] = True
        beta_conn = max(beta_conn, key[u])
        for v in range(K):
            if not in_mst[v] and b_dist[u][v] < key[v]:
                key[v] = b_dist[u][v]
    eh_min = min(b_eh[a][b] for a in range(K) for b in range(a + 1, K) if b_dist[a][b] == beta_min)
    eh_conn = min(b_eh[a][b] for a in range(K) for b in range(a + 1, K) if b_dist[a][b] == beta_conn)
    print(f"[PASS] {name}: T/6={len(sols)}, #K={K}, beta_min={beta_min}({eh_min}e), beta_conn={beta_conn}({eh_conn}e)")
    return len(sols), K, beta_min, beta_conn, eh_min, eh_conn, sorted(set(class_par))


def make_c20():
    adj = [[] for _ in range(20)]
    for i in range(5):
        adj[i] = [5 + 2 * i, (i + 1) % 5, (i - 1) % 5]
        adj[5 + 2 * i] = [5 + (2 * i + 1) % 10, i, 5 + (2 * i - 1) % 10]
        adj[5 + 2 * i + 1] = [15 + i, 5 + (2 * i + 2) % 10, 5 + 2 * i]
        adj[15 + i] = [15 + (i + 1) % 5, 5 + 2 * i + 1, 15 + (i - 1) % 5]
    return adj


def make_c24():
    adj = [[] for _ in range(24)]
    for i in range(6):
        adj[i] = [6 + i, (i + 1) % 6, (i - 1) % 6]
        adj[6 + i] = [12 + i, i, 12 + (i - 1) % 6]
        adj[12 + i] = [18 + i, 6 + (i + 1) % 6, 6 + i]
        adj[18 + i] = [18 + (i + 1) % 6, 12 + i, 18 + (i - 1) % 6]
    return adj


def make_c60():
    ico = [[] for _ in range(12)]
    ico[0] = [1, 2, 3, 4, 5]
    ico[11] = [10, 9, 8, 7, 6]
    for i in range(5):
        ico[1 + i] = [0, 1 + (i + 4) % 5, 6 + (i + 4) % 5, 6 + i, 1 + (i + 1) % 5]
        ico[6 + i] = [1 + i, 6 + (i + 4) % 5, 11, 6 + (i + 1) % 5, 1 + (i + 1) % 5]
    adj = [[] for _ in range(60)]
    for u in range(12):
        for k in range(5):
            v = ico[u][k]
            adj[u * 5 + k] = [v * 5 + ico[v].index(u), u * 5 + (k + 1) % 5, u * 5 + (k + 4) % 5]
    return adj


def truncate_vertex(adj, target_v):
    n = len(adj)
    new_adj = [list(nb) for nb in adj]
    nbs = adj[target_v]
    u0, u1, u2 = target_v, n, n + 1
    new_adj.extend([[], []])
    new_adj[nbs[1]] = [u1 if x == target_v else x for x in new_adj[nbs[1]]]
    new_adj[nbs[2]] = [u2 if x == target_v else x for x in new_adj[nbs[2]]]
    new_adj[u0] = [nbs[0], u2, u1]
    new_adj[u1] = [nbs[1], u0, u2]
    new_adj[u2] = [nbs[2], u1, u0]
    return new_adj


def full_truncate(adj):
    cur = [list(nb) for nb in adj]
    for v in range(len(adj)):
        cur = truncate_vertex(cur, v)
    return cur


def verify_part1():
    print("--- Part 1: Independent Cross-Validation ---")
    assert analyze_naive("C_20", make_c20()) == (10, 10, 2, 4, 15, 12, [0])
    assert analyze_naive("C_24", make_c24()) == (20, 2, 4, 4, 16, 16, [0, 2])
    assert analyze_naive("C_20 #_3 K_4", truncate_vertex(make_c20(), 0)) == (10, 10, 2, 4, 15, 12, [2])
    assert analyze_naive("Trunc(C_20)", full_truncate(make_c20())) == (10, 10, 6, 12, 45, 36, [0])

    c60 = make_c60()
    _, e_idx60, e0_60, sols60 = all_taits_mod_s3(60, c60)
    cl60 = kempe_classes_012(60, c60, e_idx60, e0_60, sols60)
    bd60 = Counter()
    for cl in cl60:
        ps = {vigneron_nplus_012(60, c60, e_idx60, sols60[i]) % 4 for i in cl}
        assert len(ps) == 1
        bd60[(len(cl), next(iter(ps)))] += 1
    assert len(sols60) == 3190 and len(cl60) == 52
    assert bd60 == Counter({(1680, 0): 1, (1400, 2): 1, (4, 2): 20, (1, 0): 30})
    print(f"[PASS] C_60(I_h): T/6=3190, #K=52, breakdown={dict(sorted(bd60.items(), reverse=True))}")


# =============================================================================
# PART 2 & 3: NANOTUBE FINITE LEMMAS (THEOREMS 5.1 & 5.2)
# =============================================================================

def belt_ways(v, w, p):
    ways = []
    for e0 in (1, 2, 3):
        if e0 == v[0] or e0 == w[0]:
            continue
        e, f = [0] * p, [0] * p
        e[0] = e0
        ok = True
        for i in range(p):
            f[i] = v[i] ^ e[i]
            if f[i] == 0 or f[i] == w[(i + 1) % p]:
                ok = False
                break
            ni = (i + 1) % p
            ne = w[ni] ^ f[i]
            if ne == 0 or ne == v[ni]:
                ok = False
                break
            if ni == 0:
                if ne != e[0]:
                    ok = False
            else:
                e[ni] = ne
        if ok:
            ways.append((tuple(e), tuple(f)))
    return ways


def solve_cap(L, bv, p):
    n_int = (2 * L + 1) * p
    n_tot = n_int + p
    edges, e_idx = [], {}
    adj = [[] for _ in range(n_tot)]

    def add_e(u, v):
        if u > v:
            u, v = v, u
        if (u, v) not in e_idx:
            e_idx[(u, v)] = e_idx[(v, u)] = len(edges)
            edges.append((u, v))

    def vid(r, i):
        return r * p + ((i % p) + p) % p

    for i in range(p):
        adj[vid(0, i)] = [vid(1, i), vid(0, i + 1), vid(0, i - 1)]
    for r in range(1, 2 * L):
        for i in range(p):
            adj[vid(r, i)] = (
                [vid(r + 1, i + 1), vid(r - 1, i), vid(r + 1, i)]
                if r % 2 == 1
                else [vid(r + 1, i), vid(r - 1, i), vid(r - 1, i - 1)]
            )
    for i in range(p):
        u, b = vid(2 * L, i), n_int + i
        adj[u] = [b, vid(2 * L - 1, i), vid(2 * L - 1, i - 1)]
        adj[b] = [u]
    for u in range(n_tot):
        for v in adj[u]:
            add_e(u, v)
    b_edges = [e_idx[(vid(2 * L, i), n_int + i)] for i in range(p)]
    v0_edges = [e_idx[(vid(0, i), vid(1, i))] for i in range(p)]

    m = len(edges)
    color = [-1] * m
    used = [set() for _ in range(n_tot)]
    for i, eid in enumerate(b_edges):
        c = bv[i]
        color[eid] = c
        u, v = edges[eid]
        used[u].add(c)
        used[v].add(c)
    sols = []

    def bt():
        be, bo = -1, None
        for eid in range(m):
            if color[eid] != -1:
                continue
            u, v = edges[eid]
            opts = [c for c in (1, 2, 3) if c not in used[u] and c not in used[v]]
            if not opts:
                return
            if bo is None or len(opts) < len(bo):
                be, bo = eid, opts
                if len(opts) == 1:
                    break
        if be == -1:
            sols.append(tuple(color))
            return
        u, v = edges[be]
        for c in bo:
            color[be] = c
            used[u].add(c)
            used[v].add(c)
            bt()
            color[be] = -1
            used[u].remove(c)
            used[v].remove(c)

    bt()
    sol_id = {s: i for i, s in enumerate(sols)}
    comp = [-1] * len(sols)
    classes = []
    for i in range(len(sols)):
        if comp[i] != -1:
            continue
        cid = len(classes)
        cl = []
        q = deque([i])
        comp[i] = cid
        while q:
            cur = q.popleft()
            cl.append(cur)
            col = sols[cur]
            for c1, c2 in ((1, 2), (1, 3), (2, 3)):
                vis = [False] * n_tot
                for s in range(n_int):
                    if vis[s]:
                        continue
                    ce, touches = [], False
                    dq = deque([s])
                    vis[s] = True
                    while dq:
                        u = dq.popleft()
                        if u >= n_int:
                            touches = True
                        for v in adj[u]:
                            eid = e_idx[(u, v)]
                            if col[eid] in (c1, c2):
                                if u < v:
                                    ce.append(eid)
                                if not vis[v]:
                                    vis[v] = True
                                    dq.append(v)
                    if not touches and ce:
                        nxt = list(col)
                        for eid in ce:
                            nxt[eid] = c2 if nxt[eid] == c1 else c1
                        nid = sol_id[tuple(nxt)]
                        if comp[nid] == -1:
                            comp[nid] = cid
                            q.append(nid)
        classes.append(cl)
    return n_int, n_tot, edges, e_idx, adj, v0_edges, sols, classes


def verify_z2_connected(states_sub, orbits, p):
    adj_next = {v: [] for v in states_sub}
    adj_prev = {v: [] for v in states_sub}
    for v in states_sub:
        for w in states_sub:
            ws = belt_ways(v, w, p)
            assert len(ws) <= 1
            if ws:
                adj_next[v].append(w)
                adj_prev[w].append(v)

    n_z2 = 6 * p
    adj_z2 = [[] for _ in range(n_z2)]
    edges_z2, e_idx_z2 = [], {}

    def add_z2(a, b):
        if a > b:
            a, b = b, a
        if (a, b) not in e_idx_z2:
            e_idx_z2[(a, b)] = e_idx_z2[(b, a)] = len(edges_z2)
            edges_z2.append((a, b))
            adj_z2[a].append(b)
            adj_z2[b].append(a)

    for i in range(p):
        add_z2(i, p + i)
        add_z2(p + i, 2 * p + i)
        add_z2(p + i, 2 * p + (i + 1) % p)
        add_z2(2 * p + i, 3 * p + i)
        add_z2(3 * p + i, 4 * p + i)
        add_z2(3 * p + i, 4 * p + (i + 1) % p)
        add_z2(4 * p + i, 5 * p + i)

    for v in orbits:
        nbrs = adj_prev[v]
        g = {w: set() for w in nbrs}
        for u in states_sub:
            mids = [w for w in adj_next[u] if v in adj_next[w]]
            if len(mids) <= 1:
                continue
            col_map = {}
            for w in mids:
                e1, f1 = belt_ways(u, w, p)[0]
                e2, f2 = belt_ways(w, v, p)[0]
                col = [0] * len(edges_z2)
                for i in range(p):
                    col[e_idx_z2[(i, p + i)]] = u[i]
                    col[e_idx_z2[(p + i, 2 * p + i)]] = e1[i]
                    col[e_idx_z2[(p + i, 2 * p + (i + 1) % p)]] = f1[i]
                    col[e_idx_z2[(2 * p + i, 3 * p + i)]] = w[i]
                    col[e_idx_z2[(3 * p + i, 4 * p + i)]] = e2[i]
                    col[e_idx_z2[(3 * p + i, 4 * p + (i + 1) % p)]] = f2[i]
                    col[e_idx_z2[(4 * p + i, 5 * p + i)]] = v[i]
                col_map[tuple(col)] = w
            for col, w1 in col_map.items():
                for c1, c2 in ((1, 2), (1, 3), (2, 3)):
                    vis = [False] * n_z2
                    for s in range(p, 5 * p):
                        if vis[s]:
                            continue
                        ce, touches = [], False
                        dq = deque([s])
                        vis[s] = True
                        while dq:
                            x = dq.popleft()
                            if x < p or x >= 5 * p:
                                touches = True
                            for y in adj_z2[x]:
                                eid = e_idx_z2[(x, y)]
                                if col[eid] in (c1, c2):
                                    if x < y:
                                        ce.append(eid)
                                    if not vis[y]:
                                        vis[y] = True
                                        dq.append(y)
                        if not touches and ce:
                            nxt = list(col)
                            for eid in ce:
                                nxt[eid] = c2 if nxt[eid] == c1 else c1
                            w2 = col_map[tuple(nxt)]
                            if w1 != w2:
                                g[w1].add(w2)
                                g[w2].add(w1)
        vis = {nbrs[0]}
        dq = deque([nbrs[0]])
        while dq:
            x = dq.popleft()
            for y in g[x]:
                if y not in vis:
                    vis.add(y)
                    dq.append(y)
        assert len(vis) == len(nbrs)


def verify_part2_c10k():
    print("\n--- Part 2: Theorem 5.1 (Infinite (5,0) Nanotube C_{10k}) ---")
    states5 = [v for v in product((1, 2, 3), repeat=5) if (v[0] ^ v[1] ^ v[2] ^ v[3] ^ v[4]) == 0]
    assert len(states5) == 60
    verify_z2_connected(states5, ((1, 1, 1, 2, 3), (1, 1, 2, 1, 3)), 5)
    for L in (3, 4):
        for bv in ((1, 1, 1, 2, 3), (1, 1, 2, 1, 3)):
            n_int, _, _, e_idx, adj, _, sols, cl = solve_cap(L, bv, 5)
            assert len(cl) == 2
            pars = [
                {sum(1 for u in range(n_int) if tuple(sols[i][e_idx[(u, v)]] for v in adj[u]) in EVENS) % 4 for i in c}
                for c in cl
            ]
            assert all(len(ps) == 1 for ps in pars) and len({next(iter(ps)) for ps in pars}) == 2
            if L == 3 and bv == (1, 1, 1, 2, 3):
                best_n3, best_eh = 999, 999
                for i in cl[0]:
                    for j in cl[1]:
                        n3 = sum(
                            1 for u in range(n_int)
                            if sum(sols[i][e_idx[(u, v)]] != sols[j][e_idx[(u, v)]] for v in adj[u]) == 3
                        )
                        eh = sum(
                            sum(sols[i][e_idx[(u, v)]] != sols[j][e_idx[(u, v)]] for v in adj[u])
                            for u in range(n_int)
                        ) // 2
                        if n3 < best_n3 or (n3 == best_n3 and eh < best_eh):
                            best_n3, best_eh = n3, eh
                assert best_n3 == 4 and best_eh == 18

    pent_states = [
        v for v in states5
        if any(v.count(c) == 3 and ([i for i in range(5) if v[i] != c][1] - [i for i in range(5) if v[i] != c][0]) % 5 in (1, 4) for c in (1, 2, 3))
    ]
    g = {v: set() for v in pent_states}
    for bv in states5:
        n_int, n_tot, _, e_idx, adj, v0_edges, sols, _ = solve_cap(2, bv, 5)
        for col in sols:
            v1 = tuple(col[e] for e in v0_edges)
            for c1, c2 in ((1, 2), (1, 3), (2, 3)):
                vis = [False] * n_tot
                for s in range(n_int):
                    if vis[s]:
                        continue
                    ce, touches = [], False
                    dq = deque([s])
                    vis[s] = True
                    while dq:
                        x = dq.popleft()
                        if x >= n_int:
                            touches = True
                        for y in adj[x]:
                            eid = e_idx[(x, y)]
                            if col[eid] in (c1, c2):
                                if x < y:
                                    ce.append(eid)
                                if not vis[y]:
                                    vis[y] = True
                                    dq.append(y)
                    if not touches and ce:
                        nxt = list(col)
                        for eid in ce:
                            nxt[eid] = c2 if nxt[eid] == c1 else c1
                        v2 = tuple(nxt[e] for e in v0_edges)
                        if v1 != v2:
                            g[v1].add(v2)
                            g[v2].add(v1)
    vis, comps = set(), []
    for v in pent_states:
        if v in vis:
            continue
        comp = []
        dq = deque([v])
        vis.add(v)
        while dq:
            x = dq.popleft()
            comp.append(x)
            for y in g[x]:
                if y not in vis:
                    vis.add(y)
                    dq.append(y)
        majs = {c for x in comp for c in (1, 2, 3) if x.count(c) == 3}
        assert len(comp) == 10 and len(majs) == 1
        comps.append((len(comp), next(iter(majs))))
    assert sorted(comps) == [(10, 1), (10, 2), (10, 3)]
    print("[PASS] Theorem 5.1 (C_{10k}): Lemmas A, B (Cap_3/4 + 18e K_4), C (Z_2), D (3x10 South cap) all verified.")


def verify_part3_c12k():
    print("\n--- Part 3: Theorem 5.2 (Infinite (6,0) Nanotube C_{12k}) ---")
    states6 = [v for v in product((1, 2, 3), repeat=6) if (v[0] ^ v[1] ^ v[2] ^ v[3] ^ v[4] ^ v[5]) == 0]
    assert len(states6) == 183

    def mtype(v):
        return tuple(sorted((v.count(1), v.count(2), v.count(3)), reverse=True))

    def hex_col(v):
        for a0 in (1, 2, 3):
            if a0 == v[0] or a0 == v[1]:
                continue
            a = [0] * 6
            a[0] = a0
            ok = True
            for i in range(1, 6):
                a[i] = v[i] ^ a[i - 1]
                if a[i] == 0 or a[i] == v[(i + 1) % 6]:
                    ok = False
                    break
            if ok and (a[5] ^ a[0]) == v[0]:
                return tuple(a)
        return None

    def cap_par6(v, north=True):
        res = set()
        for a0 in (1, 2, 3):
            if a0 == v[0] or a0 == v[1]:
                continue
            a = [0] * 6
            a[0] = a0
            ok = True
            for i in range(1, 6):
                a[i] = v[i] ^ a[i - 1]
                if a[i] == 0 or a[i] == v[(i + 1) % 6]:
                    ok = False
                    break
            if ok and (a[5] ^ a[0]) == v[0]:
                res.add(
                    sum(1 for i in range(6) if ((v[i], a[i], a[(i - 1) % 6]) if north else (a[i], v[i], a[(i - 1) % 6])) in EVENS) % 4
                )
        return res

    # 2-periodic parity automaton
    trans = {}
    for v in states6:
        trans[v] = []
        for w in states6:
            ws = belt_ways(v, w, 6)
            if ws:
                assert mtype(v) == mtype(w)
                ps = {
                    sum((1 if (f[i], v[i], e[i]) in EVENS else 0) + (1 if (w[i], e[i], f[(i - 1) % 6]) in EVENS else 0) for i in range(6)) % 4
                    for e, f in ws
                }
                trans[v].append((w, ps))

    cur = {v: frozenset(cap_par6(v, True)) for v in states6 if cap_par6(v, True)}
    hist = [cur]
    for step in range(1, 6):
        nxt = {}
        for v, pset in cur.items():
            for w, dps in trans[v]:
                for p in pset:
                    for dp in dps:
                        nxt.setdefault(w, set()).add((p + dp) % 4)
        cur = {w: frozenset(ps) for w, ps in nxt.items()}
        assert all(len(ps) == 1 for ps in cur.values())
        hist.append(cur)
        k = step + 1
        tot_pars = set()
        for v, pset in cur.items():
            for sp in cap_par6(v, False):
                for p in pset:
                    tp = (p + sp) % 4
                    tot_pars.add(tp)
                    if tp == 0:
                        assert mtype(v) == (2, 2, 2)
        assert tot_pars == ({2} if k % 2 == 1 else {0, 2})
    assert hist[4] == hist[2] and hist[5] == hist[3]

    # (2,2,2) cap / Z_2 / South-hex connectivity
    s222 = [v for v in states6 if mtype(v) == (2, 2, 2)]
    orbits_222 = [(1, 1, 2, 2, 3, 3), (1, 1, 2, 3, 2, 3), (1, 1, 2, 3, 3, 2), (1, 2, 1, 3, 2, 3), (1, 2, 3, 1, 2, 3)]
    verify_z2_connected(s222, orbits_222, 6)
    for bv in orbits_222:
        assert len(solve_cap(2, bv, 6)[6]) > 0
        assert len(solve_cap(3, bv, 6)[7]) == 1

    hex_222 = [v for v in s222 if hex_col(v) is not None]
    g_s = {v: set() for v in hex_222}
    for v in hex_222:
        for perm in ((1, 3, 2), (2, 1, 3), (3, 2, 1)):
            pv = tuple(perm[x - 1] for x in v)
            if pv in g_s and pv != v:
                g_s[v].add(pv)
                g_s[pv].add(v)
    for bv in s222:
        n_int, n_tot, _, e_idx, adj, v0_edges, sols, _ = solve_cap(2, bv, 6)
        for col in sols:
            v1 = tuple(col[e] for e in v0_edges)
            for c1, c2 in ((1, 2), (1, 3), (2, 3)):
                vis = [False] * n_tot
                for s in range(n_int):
                    if vis[s]:
                        continue
                    ce, touches = [], False
                    dq = deque([s])
                    vis[s] = True
                    while dq:
                        x = dq.popleft()
                        if x >= n_int:
                            touches = True
                        for y in adj[x]:
                            eid = e_idx[(x, y)]
                            if col[eid] in (c1, c2):
                                if x < y:
                                    ce.append(eid)
                                if not vis[y]:
                                    vis[y] = True
                                    dq.append(y)
                    if not touches and ce:
                        nxt = list(col)
                        for eid in ce:
                            nxt[eid] = c2 if nxt[eid] == c1 else c1
                        v2 = tuple(nxt[e] for e in v0_edges)
                        if v1 != v2 and v2 in g_s:
                            g_s[v1].add(v2)
                            g_s[v2].add(v1)
    vis = {hex_222[0]}
    dq = deque([hex_222[0]])
    while dq:
        x = dq.popleft()
        for y in g_s[x]:
            if y not in vis:
                vis.add(y)
                dq.append(y)
    assert len(vis) == 24

    # Explicit cross-sector bridges
    def build_c12k(k):
        p, R = 6, 2 * k
        n = R * p
        edges, e_idx = [], {}
        adj = [[] for _ in range(n)]

        def add_e(a, b):
            if a > b:
                a, b = b, a
            if (a, b) not in e_idx:
                e_idx[(a, b)] = e_idx[(b, a)] = len(edges)
                edges.append((a, b))
                adj[a].append(b)
                adj[b].append(a)

        def vid(r, i):
            return r * p + ((i % p) + p) % p

        for i in range(p):
            add_e(vid(0, i), vid(0, i + 1))
            add_e(vid(0, i), vid(1, i))
        for r in range(1, R - 1):
            for i in range(p):
                if r % 2 == 1:
                    add_e(vid(r, i), vid(r + 1, i))
                    add_e(vid(r, i), vid(r + 1, i + 1))
                else:
                    add_e(vid(r, i), vid(r + 1, i))
        for i in range(p):
            add_e(vid(R - 1, i), vid(R - 1, i + 1))
        layers = [[e_idx[(vid(2 * r, i), vid(2 * r + 1, i))] for i in range(p)] for r in range(k)]
        return n, edges, e_idx, adj, layers

    def make_from_layers(k, vs):
        n, edges, e_idx, adj, layers = build_c12k(k)

        def vid(r, i):
            return r * 6 + (i % 6)

        col = [0] * len(edges)
        a, b = hex_col(vs[0]), hex_col(vs[k - 1])
        for i in range(6):
            col[e_idx[(vid(0, i), vid(0, i + 1))]] = a[i]
            col[e_idx[(vid(2 * k - 1, i), vid(2 * k - 1, i + 1))]] = b[i]
        for r in range(k):
            for i in range(6):
                col[layers[r][i]] = vs[r][i]
        for r in range(k - 1):
            e, f = belt_ways(vs[r], vs[r + 1], 6)[0]
            for i in range(6):
                col[e_idx[(vid(2 * r + 1, i), vid(2 * r + 2, i))]] = e[i]
                col[e_idx[(vid(2 * r + 1, i), vid(2 * r + 2, i + 1))]] = f[i]
        return col

    S = [(1, 1, 2, 3, 3, 2), (1, 1, 2, 2, 3, 3), (1, 1, 3, 2, 2, 3), (1, 1, 3, 3, 2, 2)]
    u_const = (1, 1, 3, 3, 3, 3)
    for k in (3, 5, 7):
        n, _, e_idx, adj, _ = build_c12k(k)
        c1 = make_from_layers(k, [S[r % 4] for r in range(k)])
        c2 = make_from_layers(k, [u_const] * k)
        assert sum(1 for u in range(n) if sum(c1[e_idx[(u, v)]] != c2[e_idx[(u, v)]] for v in adj[u]) == 3) == 0
    prefix = [(2, 1, 3, 2, 1, 3), (1, 2, 3, 1, 2, 3), (1, 1, 3, 3, 2, 2)]
    for k in (4, 6, 8):
        n, _, e_idx, adj, _ = build_c12k(k)
        c1 = make_from_layers(k, prefix + [S[r % 4] for r in range(k - 3)])
        c2 = make_from_layers(k, [u_const] * k)
        v3 = [u for u in range(n) if sum(c1[e_idx[(u, v)]] != c2[e_idx[(u, v)]] for v in adj[u]) == 3]
        assert v3 == [4, 9, 16, 21]
    print("[PASS] Theorem 5.2 (C_{12k}): 2-periodic parity automaton, (2,2,2) lemmas, odd n_3=0 & even n_3=4 all verified.")


if __name__ == "__main__":
    verify_part1()
    verify_part2_c10k()
    verify_part3_c12k()
    print("\nALL VERIFICATIONS PASSED!")