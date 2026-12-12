#!/usr/bin/env python3
"""
Standalone verification suite (Revision 3) for:
  "Homological Sum-Free Obstructions to Tait Colorings of Snarks on Surfaces"
  (Gemini 4 Neon, GPT 6.3 Astra and Igniz, December 10, 2026)

Zero external dependencies (Python 3.10+ standard library only).
Verifies all five assertion groups cited in the manuscript:
  Group 1: F_2^r sum-free hyperplane rigidity (r = 1, 2, 3, 4).
  Group 2: Named snarks, hyperplane obstructions, forbidden-set density,
           tight 3-edge-cut in P_10 (+)2 P_10, and the 20-vertex House of Graphs
           r_sf = 4 witness (including its beta_1 = 4 face-length exclusion).
  Group 3: Exact r = 4 non-hyperplane sum-free kernel counts on named snarks
           and exact-isomorphism-deduplicated Isaacs dot-product families
           (reproducing exact nauty counts: 2, 45, 71, 21, 32, 28, 48; union 185).
  Group 4: Petersen genus-2 sum-free rotations (120/332), exact subspace
           enumeration establishing r_sf(B_1) = 4 and r_sf(B_2) = 5, exhaustive
           orientable spectra (2^17 rotations) for B_1 & B_2, Aut(B_1) orbit
           decomposition of the 24 favourable g = 3 rotations (5 orbits: 4,4,4,4,8),
           and exact 32-subspace N_4 non-realizability for B_1.
  Group 5: Finite boolean-matrix semigroup fixed-point certificate proving
           100% even-cycle saturation for all Flower snarks J_k (odd k >= 5),
           and sharpness at k = 3 (54/63).
"""

import itertools
import time
from collections import defaultdict, deque


# =============================================================================
# Graph Constructors & Graph6 Decoder
# =============================================================================

PETERSEN_EDGES = [
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
    (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
]

HOG_N20_RANK4_G6 = "S?hW@eOGG??B_?O@g???C?a???wC@??Oc"


def decode_graph6(s: str):
    """Decode a standard graph6 string (n <= 62) preserving graph6 edge order."""
    raw = [ord(c) - 63 for c in s.strip()]
    n = raw[0]
    assert 0 <= n <= 62
    bits = []
    for val in raw[1:]:
        for sh in range(5, -1, -1):
            bits.append((val >> sh) & 1)
    edges = []
    pos = 0
    for j in range(1, n):
        for i in range(j):
            if bits[pos]:
                edges.append((i, j))
            pos += 1
    return n, edges


def flower_snark(k: int):
    """Flower snark J_k on 4k vertices (odd k >= 3; snark of girth >= 5 for k >= 5)."""
    edges = []
    for i in range(k):
        a, b, c, d = i, k + i, 2 * k + i, 3 * k + i
        edges.extend([(a, b), (a, c), (a, d), (b, k + (i + 1) % k)])
        if i < k - 1:
            edges.extend([(c, 2 * k + i + 1), (d, 3 * k + i + 1)])
        else:
            edges.extend([(c, 3 * k + 0), (d, 2 * k + 0)])
    return 4 * k, edges


def loupekine_snark(twist: int = 0):
    """Loupekine snarks on 22 vertices (twist=0 gives L_1, twist=1 gives L_2)."""
    base_verts = [3, 4, 5, 6, 7, 8, 9]
    base_edges = [(u, v) for u, v in PETERSEN_EDGES if u not in (0, 1, 2) and v not in (0, 1, 2)]
    edges = []
    maps = []
    for copy in range(3):
        mp = {v: copy * 7 + i for i, v in enumerate(base_verts)}
        maps.append(mp)
        for u, v in base_edges:
            edges.append((mp[u], mp[v]))
    for copy in range(3):
        edges.append((21, maps[copy][6]))
    for i in range(3):
        j = (i + 1) % 3
        b1, b2 = maps[i][3], maps[i][7]
        a1, a2 = maps[j][4], maps[j][5]
        if (twist >> i) & 1:
            edges.extend([(b1, a2), (b2, a1)])
        else:
            edges.extend([(b1, a1), (b2, a2)])
    return 22, edges


def goldberg_graph(k: int):
    """Goldberg graph G_k on 8k vertices (odd k >= 3; G_3 has a triangle)."""
    edges = []
    for i in range(k):
        o = 8 * i
        u, v, x, y, z, w, s, t = o, o + 1, o + 2, o + 3, o + 4, o + 5, o + 6, o + 7
        edges.extend([(u, v), (x, y), (x, z), (y, w), (z, v), (z, t), (v, w), (w, s), (s, t)])
        o2 = 8 * ((i + 1) % k)
        u2, x2, s2 = o2, o2 + 2, o2 + 6
        edges.extend([(t, s2), (y, x2), (u, u2)])
    return 8 * k, edges


def dot_product(n1, e1, ab1, cd1, n2, e2, x2, y2, swap_ab=False, swap_cd=False):
    """Isaacs dot product G1 . G2 removing edges ab1, cd1 in G1 and adjacent x2, y2 in G2."""
    adj2 = defaultdict(list)
    for u, v in e2:
        adj2[u].append(v)
        adj2[v].append(u)
    u1, u2 = [w for w in adj2[x2] if w != y2]
    v1, v2 = [w for w in adj2[y2] if w != x2]
    if swap_ab:
        u1, u2 = u2, u1
    if swap_cd:
        v1, v2 = v2, v1
    map2 = {}
    nxt = n1
    for i in range(n2):
        if i not in (x2, y2):
            map2[i] = nxt
            nxt += 1
    edges = [e for e in e1 if set(e) not in (set(ab1), set(cd1))]
    edges += [(map2[u], map2[v]) for u, v in e2 if u not in (x2, y2) and v not in (x2, y2)]
    edges += [(ab1[0], map2[u1]), (ab1[1], map2[u2]), (cd1[0], map2[v1]), (cd1[1], map2[v2])]
    return nxt, edges


def two_edge_sum_petersen():
    """2-edge-cut gluing P_10 (+)2 P_10 on 20 vertices (bridgeless, lambda_c = 2)."""
    e1 = [e for e in PETERSEN_EDGES if set(e) != {0, 1}]
    e2 = [(u + 10, v + 10) for u, v in PETERSEN_EDGES if {u, v} != {0, 1}]
    return 20, e1 + e2 + [(0, 10), (1, 11)]


# =============================================================================
# Core Graph, Isomorphism & Linear Algebra Utilities
# =============================================================================

def verify_cubic(n, edges):
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges), "Multi-edge detected"
    deg = [0] * n
    for u, v in edges:
        assert u != v, "Self-loop detected"
        deg[u] += 1
        deg[v] += 1
    assert all(d == 3 for d in deg), f"Not cubic: {deg}"


def graph_girth(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    best = 10**9
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if dist[u] * 2 + 1 >= best:
                continue
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def is_cyclically_4_edge_connected(n, edges):
    """Exact check that a connected cubic graph has no cycle-separating cut of size <= 3."""
    m = len(edges)
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))

    def components_after_cut(cut_set):
        vis = [False] * n
        comps = []
        for s in range(n):
            if not vis[s]:
                vis[s] = True
                q = [s]
                for u in q:
                    for v, eidx in adj[u]:
                        if eidx not in cut_set and not vis[v]:
                            vis[v] = True
                            q.append(v)
                comps.append(q)
        return comps

    def has_cycle(verts, cut_set):
        vset = set(verts)
        ecnt = 0
        for u in verts:
            for v, eidx in adj[u]:
                if eidx not in cut_set and v in vset:
                    ecnt += 1
        return (ecnt // 2) >= len(verts)

    for k in (1, 2, 3):
        for comb in itertools.combinations(range(m), k):
            cset = set(comb)
            comps = components_after_cut(cset)
            if len(comps) >= 2:
                if sum(1 for c in comps if has_cycle(c, cset)) >= 2:
                    return False
    return True


def all_automorphisms(n, edges):
    """Return list of all automorphisms of (n, edges) as permutations perm[u] = v."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    auts = []
    perm = [-1] * n
    used = [False] * n

    def bt(u):
        if u == n:
            auts.append(tuple(perm))
            return
        mapped_nbrs = [perm[w] for w in adj[u] if w < u]
        cands = set.intersection(*(adj[x] for x in mapped_nbrs)) if mapped_nbrs else range(n)
        for v in cands:
            if not used[v]:
                if all((perm[w] in adj[v]) == (w in adj[u]) for w in range(u)):
                    perm[u] = v
                    used[v] = True
                    bt(u + 1)
                    used[v] = False
                    perm[u] = -1

    bt(0)
    return auts


def aut_order(n, edges):
    return len(all_automorphisms(n, edges))


def wl_vertex_colors(n, edges, rounds=6):
    """Return (vertex_colors, sorted_color_signature) using distance-profile WL refinement."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    labels = []
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        labels.append(tuple(sorted(dist)))
    # Canonical integer relabeling across rounds
    uniq0 = sorted(set(labels))
    mp0 = {val: i for i, val in enumerate(uniq0)}
    colors = [mp0[x] for x in labels]
    for _ in range(rounds):
        raw = [(colors[u], tuple(sorted(colors[v] for v in adj[u]))) for u in range(n)]
        uniq = sorted(set(raw))
        mp = {val: i for i, val in enumerate(uniq)}
        colors = [mp[x] for x in raw]
    return colors, tuple(sorted(colors))


def are_isomorphic(g1, g2, col1=None, col2=None):
    """Exact backtracking graph isomorphism test accelerated by WL vertex colors."""
    n1, e1 = g1
    n2, e2 = g2
    if n1 != n2 or len(e1) != len(e2):
        return False
    if col1 is None:
        col1, sig1 = wl_vertex_colors(n1, e1)
    else:
        sig1 = tuple(sorted(col1))
    if col2 is None:
        col2, sig2 = wl_vertex_colors(n2, e2)
    else:
        sig2 = tuple(sorted(col2))
    if sig1 != sig2:
        return False

    adj1 = [0] * n1
    for u, v in e1:
        adj1[u] |= (1 << v)
        adj1[v] |= (1 << u)
    adj2 = [0] * n2
    for u, v in e2:
        adj2[u] |= (1 << v)
        adj2[v] |= (1 << u)

    # Group vertices of g2 by color as bitmasks
    c2_mask = defaultdict(int)
    c1_count = defaultdict(int)
    for u, c in enumerate(col1):
        c1_count[c] += 1
    for v, c in enumerate(col2):
        c2_mask[c] |= (1 << v)

    # Order vertices of g1 by smallest color class first, then BFS connectivity
    start_u = min(range(n1), key=lambda u: (c1_count[col1[u]], u))
    order = [start_u]
    in_ord = {start_u}
    while len(order) < n1:
        # Prefer vertex adjacent to already ordered vertices, with smallest color class
        best_u = None
        best_key = None
        for u in range(n1):
            if u in in_ord:
                continue
            adj_placed = sum(1 for w in order if (adj1[u] >> w) & 1)
            key = (-adj_placed, c1_count[col1[u]], u)
            if best_key is None or key < best_key:
                best_key = key
                best_u = u
        order.append(best_u)
        in_ord.add(best_u)

    # Precompute for each step k: which earlier steps are adjacent / non-adjacent
    prev_adj = [[] for _ in range(n1)]
    prev_non = [[] for _ in range(n1)]
    for k in range(n1):
        u = order[k]
        for j in range(k):
            w = order[j]
            if (adj1[u] >> w) & 1:
                prev_adj[k].append(j)
            else:
                prev_non[k].append(j)

    full_mask = (1 << n2) - 1
    mapped = [-1] * n1

    def bt(k, used_mask):
        if k == n1:
            return True
        u = order[k]
        cands = c2_mask[col1[u]] & (~used_mask)
        for j in prev_adj[k]:
            cands &= adj2[mapped[j]]
        for j in prev_non[k]:
            cands &= (full_mask ^ adj2[mapped[j]])
        while cands:
            lsb = cands & -cands
            v = lsb.bit_length() - 1
            cands ^= lsb
            mapped[k] = v
            if bt(k + 1, used_mask | lsb):
                return True
        return False

    return bt(0, 0)


def get_two_factors(n, edges):
    verify_cubic(n, edges)
    m = len(edges)
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    matchings = []
    used = [False] * n
    cur = []

    def bt():
        u = -1
        best = 10
        for i in range(n):
            if not used[i]:
                d = 0
                for v, _ in adj[i]:
                    if not used[v]:
                        d += 1
                if d == 0:
                    return
                if d < best:
                    best = d
                    u = i
                    if d == 1:
                        break
        if u == -1:
            mask = 0
            for e in cur:
                mask |= (1 << e)
            matchings.append(mask)
            return
        used[u] = True
        for v, idx in adj[u]:
            if not used[v]:
                used[v] = True
                cur.append(idx)
                bt()
                cur.pop()
                used[v] = False
        used[u] = False

    bt()
    full = (1 << m) - 1
    return [full ^ pm for pm in matchings], m


def gf2_rank(rows, ncols):
    mat = list(rows)
    rk = 0
    for col in range(ncols):
        piv = -1
        for i in range(rk, len(mat)):
            if (mat[i] >> col) & 1:
                piv = i
                break
        if piv == -1:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        for i in range(len(mat)):
            if i != rk and ((mat[i] >> col) & 1):
                mat[i] ^= mat[rk]
        rk += 1
    return rk


def has_hyperplane_obstruction(f2s, m):
    r1 = gf2_rank(f2s, m)
    r2 = gf2_rank([(r << 1) | 1 for r in f2s], m + 1)
    return (r1 == r2), r1


def is_snark_from_f2s(f2s):
    s = set(f2s)
    for i in range(len(f2s)):
        fi = f2s[i]
        for j in range(i + 1, len(f2s)):
            if (fi ^ f2s[j]) in s:
                return False
    return True


def find_5_zero_sum(f2s):
    pair_xors = {}
    for i in range(len(f2s)):
        fi = f2s[i]
        for j in range(i + 1, len(f2s)):
            pair_xors[fi ^ f2s[j]] = (i, j)
    for i in range(len(f2s)):
        fi = f2s[i]
        for j in range(i + 1, len(f2s)):
            xij = fi ^ f2s[j]
            for k in range(j + 1, len(f2s)):
                t = xij ^ f2s[k]
                if t in pair_xors:
                    p, q = pair_xors[t]
                    if len({i, j, k, p, q}) == 5:
                        return (i, j, k, p, q)
    return None


def forbidden_set_size(f2s):
    forb = set(f2s)
    L = len(f2s)
    for i in range(L):
        fi = f2s[i]
        for j in range(i + 1, L):
            xij = fi ^ f2s[j]
            for k in range(j + 1, L):
                forb.add(xij ^ f2s[k])
    return len(forb)


def count_r4_kernels(f2s):
    """Exact count of distinct codim-4 kernels K <= span(F2) giving sum-free image in F_2^4."""
    five = find_5_zero_sum(f2s)
    if five is None:
        return -1, [], [], ([], [], [])
    idx_order = list(five) + [i for i in range(len(f2s)) if i not in five]
    ordered = [f2s[i] for i in idx_order]

    rref_v, rref_p, rref_c, basis = [], [], [], []

    def try_reduce(x):
        combo = 0
        for v, p, c in zip(rref_v, rref_p, rref_c):
            if (x >> p) & 1:
                x ^= v
                combo ^= c
        return x, combo

    for f in ordered:
        x, combo = try_reduce(f)
        if x != 0:
            p = (x & -x).bit_length() - 1
            b_idx = len(basis)
            basis.append(f)
            rref_v.append(x)
            rref_p.append(p)
            rref_c.append(combo ^ (1 << b_idx))

    d = len(basis)
    cons_at = [[] for _ in range(d)]
    for f in ordered:
        x, combo = try_reduce(f)
        assert x == 0
        if combo.bit_count() > 1:
            hi = combo.bit_length() - 1
            if hi >= 4:
                cons_at[hi].append(combo)
    for i in range(d):
        cons_at[i] = list(set(cons_at[i]))

    S5 = (1, 2, 4, 8, 15)
    S5_set = set(S5)
    vals = [0] * d
    vals[0], vals[1], vals[2], vals[3] = 1, 2, 4, 8
    sols = []

    def dfs(idx):
        if idx == d:
            sols.append(list(vals))
            return
        cons = cons_at[idx]
        for ch in S5:
            vals[idx] = ch
            ok = True
            for mask in cons:
                acc = 0
                mm = mask
                while mm:
                    lsb = mm & -mm
                    acc ^= vals[lsb.bit_length() - 1]
                    mm ^= lsb
                if acc not in S5_set:
                    ok = False
                    break
            if ok:
                dfs(idx + 1)

    dfs(4)
    return len(sols), sols, basis, (rref_v, rref_p, rref_c)


def find_independent_odd_cycle(n, edges, rref_v, rref_p):
    """Find an odd cycle (length 5 or 7) independent of the span represented by (rref_v, rref_p)."""
    adj = [set() for _ in range(n)]
    eid = {}
    for idx, (u, v) in enumerate(edges):
        adj[u].add(v)
        adj[v].add(u)
        eid[tuple(sorted((u, v)))] = idx

    def is_indep(mask):
        tx = mask
        for rv, rp in zip(rref_v, rref_p):
            if (tx >> rp) & 1:
                tx ^= rv
        return tx != 0

    for u in range(n):
        for v in adj[u]:
            for w in adj[v]:
                if w == u:
                    continue
                for x in adj[w]:
                    if x in (u, v):
                        continue
                    for y in adj[x]:
                        if y in (u, v, w):
                            continue
                        if u in adj[y]:
                            cyc = [u, v, w, x, y]
                            mask = 0
                            for i in range(5):
                                mask |= (1 << eid[tuple(sorted((cyc[i], cyc[(i + 1) % 5])))])
                            if is_indep(mask):
                                return mask
    raise RuntimeError("No independent 5-cycle found")


# =============================================================================
# Group 1: F_2^r Sum-Free Hyperplane Rigidity (r = 1..4)
# =============================================================================

def verify_group1():
    print("=== Group 1: F_2^r Sum-Free Hyperplane Rigidity ===")

    def is_sf(S):
        Sset = set(S)
        for a in S:
            for b in S:
                if (a ^ b) in Sset:
                    return False
        return True

    def in_hyp(S, r):
        for mask in range(1, 1 << r):
            if all(((x & mask).bit_count() & 1) == 1 for x in S):
                return True
        return False

    for r in (1, 2, 3, 4):
        elems = list(range(1, 1 << r))
        cnt = 0
        sizes = defaultdict(int)
        for bits in range(1, 1 << len(elems)):
            S = [elems[i] for i in range(len(elems)) if (bits >> i) & 1]
            if is_sf(S) and not in_hyp(S, r):
                cnt += 1
                sizes[len(S)] += 1
        print(f"  r={r}: non-hyperplane sum-free subsets = {cnt}, sizes = {dict(sizes)}")
        if r <= 3:
            assert cnt == 0
        else:
            assert cnt == 168 and dict(sizes) == {5: 168}
    print("  [PASS] Group 1 verified.\n")


# =============================================================================
# Group 2: Named Snarks, Tight-Cut Check, and 20-Vertex Rank-4 Witness
# =============================================================================

def verify_group2():
    print("=== Group 2: Named Snarks, Tight-Cut Check & 20-Vertex Rank-4 Witness ===")
    b1 = dot_product(10, PETERSEN_EDGES, (0, 1), (7, 9), 10, PETERSEN_EDGES, 0, 1)
    b2 = dot_product(10, PETERSEN_EDGES, (0, 1), (2, 3), 10, PETERSEN_EDGES, 0, 1)
    assert aut_order(*b1) == 8, "Blanusa 1 must have |Aut| = 8"
    assert aut_order(*b2) == 4, "Blanusa 2 must have |Aut| = 4"

    # Explicit verification of P10 (+)2 P10 tight 3-edge-cut noted in referee report
    p2s = two_edge_sum_petersen()
    f2s_p2s, m_p2s = get_two_factors(*p2s)
    full_p2s = (1 << m_p2s) - 1
    pms_p2s = [full_p2s ^ f for f in f2s_p2s]
    shore_X = set(range(11))  # {0, 1, ..., 10}
    cut_edges = [tuple(sorted(e)) for e in p2s[1] if (e[0] in shore_X) != (e[1] in shore_X)]
    assert sorted(cut_edges) == [(1, 11), (10, 14), (10, 15)], f"Unexpected cut: {cut_edges}"
    cut_mask = 0
    for idx, e in enumerate(p2s[1]):
        if (e[0] in shore_X) != (e[1] in shore_X):
            cut_mask |= (1 << idx)
    assert all((pm & cut_mask).bit_count() == 1 for pm in pms_p2s), "Cut is not tight"
    print(f"  P10 (+)2 P10 tight 3-cut delta({{0..10}}) = {sorted(cut_edges)}: met once by all {len(pms_p2s)} PMs.")

    # Explicit verification of 20-vertex House of Graphs r_sf = 4 witness
    w20 = decode_graph6(HOG_N20_RANK4_G6)
    n20, e20 = w20
    assert n20 == 20 and len(e20) == 30
    assert graph_girth(n20, e20) == 5
    assert is_cyclically_4_edge_connected(n20, e20)
    f2s_w20, m20 = get_two_factors(n20, e20)
    assert len(f2s_w20) == 26 and is_snark_from_f2s(f2s_w20)
    hyp20, _ = has_hyperplane_obstruction(f2s_w20, m20)
    assert not hyp20
    cnt20, sols20, basis20, (rv20, rp20, _) = count_r4_kernels(f2s_w20)
    assert cnt20 == 1, f"Expected 1 r=4 kernel for 20-vertex witness, got {cnt20}"

    # Verify explicit 4 parity masks and 5-factor zero-sum witness
    parity_masks = [0x10220000, 0x20010200, 0x14A00000, 0x11830200]
    img = set()
    for f in f2s_w20:
        code = 0
        for bit, pm in enumerate(parity_masks):
            if (f & pm).bit_count() & 1:
                code |= (1 << bit)
        img.add(code)
    assert img == {1, 2, 4, 8, 15}, f"Unexpected parity-mask image: {img}"
    wit5 = [0x1F59EE75, 0x1F5AB775, 0x1F69DAAF, 0x2D9DEDDA, 0x32F76E75]
    f2_set20 = set(f2s_w20)
    assert all(w in f2_set20 for w in wit5)
    xor5 = 0
    for w in wit5:
        xor5 ^= w
    assert xor5 == 0

    # Verify beta_1 = 4 cellular non-realizability via face-length bound (8 faces, min sum 63 > 60)
    c_odd20 = find_independent_odd_cycle(n20, e20, rv20, rp20)
    z1_basis20 = basis20 + [c_odd20]
    assert len(z1_basis20) == 11
    vmap20 = sols20[0]
    min_sum_8_all = 10**9
    for odd_val in range(16):
        weights = []
        for c in range(1, 1 << 11):
            acc = 0
            mm = c & 0x3FF
            while mm:
                lsb = mm & -mm
                acc ^= vmap20[lsb.bit_length() - 1]
                mm ^= lsb
            is_odd = (c >> 10) & 1
            if (is_odd == 0 and acc == 0) or (is_odd == 1 and acc == odd_val):
                em = 0
                for i in range(11):
                    if (c >> i) & 1:
                        em ^= z1_basis20[i]
                weights.append(em.bit_count())
        assert len(weights) == 127
        weights.sort()
        min_sum_8_all = min(min_sum_8_all, sum(weights[:8]))
    assert min_sum_8_all == 63 and min_sum_8_all > 2 * m20
    print(f"  HoG 20-vertex witness: girth=5, cyc4=True, #2F=26, r4_kernels=1, min 8-face support sum={min_sum_8_all} > 60.")

    cases = [
        ("Petersen P10", (10, PETERSEN_EDGES), 6, True, None, 16),
        ("P10 (+)2 P10", p2s, 20, True, None, None),
        ("Blanusa 1 (|Aut|=8)", b1, 20, False, 5, 452),
        ("Blanusa 2 (|Aut|=4)", b2, 19, False, 5, 443),
        ("HoG n=20 witness", w20, 26, False, 5, None),
        ("Flower J5", flower_snark(5), 32, False, 5, 1023),
        ("Loupekine L1", loupekine_snark(0), 36, False, 5, 1935),
        ("Loupekine L2", loupekine_snark(1), 36, False, 5, 1977),
        ("Goldberg G3 (g=3)", goldberg_graph(3), 52, False, 5, None),
        ("Flower J7", flower_snark(7), 128, False, 5, 16383),
    ]

    for name, (n, edges), exp_f2, exp_hyp, exp_k5, exp_forb in cases:
        f2s, m = get_two_factors(n, edges)
        assert len(f2s) == exp_f2, f"{name}: got {len(f2s)} != {exp_f2}"
        assert is_snark_from_f2s(f2s), f"{name} unexpectedly 3EC"
        hyp, _ = has_hyperplane_obstruction(f2s, m)
        assert hyp == exp_hyp, f"{name}: hyp={hyp} != {exp_hyp}"
        five = find_5_zero_sum(f2s)
        if exp_k5 is None:
            assert five is None
        else:
            assert five is not None
        dim_even = (m - n + 1) - 1
        if exp_forb is not None:
            fsz = forbidden_set_size(f2s)
            assert fsz == exp_forb, f"{name}: forb={fsz} != {exp_forb}"
            pct = 100.0 * fsz / ((1 << dim_even) - 1)
            print(f"  {name:20s} | n={n:2d} | #2F={len(f2s):3d} | hyp={str(hyp):5s} | |Forb|={fsz:5d}/{(1<<dim_even)-1:5d} ({pct:6.2f}%)")
        else:
            print(f"  {name:20s} | n={n:2d} | #2F={len(f2s):3d} | hyp={str(hyp):5s} | k_odd={'inf' if hyp else '5'}")
    print("  [PASS] Group 2 verified.\n")


# =============================================================================
# Group 3: Exact r = 4 Kernel Census with Exact Isomorphism Deduplication
# =============================================================================

def verify_group3():
    print("=== Group 3: Exact r = 4 Non-Hyperplane Kernel Census (Exact Isomorphism) ===")
    b1 = dot_product(10, PETERSEN_EDGES, (0, 1), (7, 9), 10, PETERSEN_EDGES, 0, 1)
    b2 = dot_product(10, PETERSEN_EDGES, (0, 1), (2, 3), 10, PETERSEN_EDGES, 0, 1)
    w20 = decode_graph6(HOG_N20_RANK4_G6)
    j5 = flower_snark(5)
    j7 = flower_snark(7)
    l1 = loupekine_snark(0)
    l2 = loupekine_snark(1)
    g3 = goldberg_graph(3)

    named = [
        ("Blanusa 1", b1, 2),
        ("Blanusa 2", b2, 0),
        ("HoG n=20 witness", w20, 1),
        ("Flower J5", j5, 0),
        ("Flower J7", j7, 0),
        ("Loupekine L1", l1, 0),
        ("Loupekine L2", l2, 0),
        ("Goldberg G3", g3, 0),
    ]
    for name, (n, edges), exp_k in named:
        f2s, _ = get_two_factors(n, edges)
        cnt, _, _, _ = count_r4_kernels(f2s)
        assert cnt >= 0, f"{name}: missing 5-zero-sum"
        assert cnt == exp_k, f"{name}: r4_kernels={cnt} != {exp_k}"
        print(f"  {name:18s} | n={n:2d} | r4_kernels = {cnt}")

    def scan_dots(label, g1, g2, e2_indices=(0,), global_buckets=None):
        n1, e1 = g1
        n2, e2 = g2
        buckets = defaultdict(list)  # sig -> list of (g, col, cnt)
        total_distinct = 0
        hits = 0
        for idx2 in e2_indices:
            x2, y2 = e2[idx2]
            for i in range(len(e1)):
                for j in range(i + 1, len(e1)):
                    if set(e1[i]) & set(e1[j]):
                        continue
                    for sab in (False, True):
                        for scd in (False, True):
                            n, edges = dot_product(n1, e1, e1[i], e1[j], n2, e2, x2, y2, sab, scd)
                            if len(set(tuple(sorted(e)) for e in edges)) != len(edges):
                                continue
                            col, sig = wl_vertex_colors(n, edges)
                            cand = (n, edges)
                            if any(are_isomorphic(cand, prev_g, col, prev_col) for prev_g, prev_col, _ in buckets[(n, sig)]):
                                continue
                            f2s, _ = get_two_factors(n, edges)
                            if not is_snark_from_f2s(f2s):
                                continue
                            cnt, _, _, _ = count_r4_kernels(f2s)
                            assert cnt >= 0, f"Snark in {label} lacks 5-factor zero-sum"
                            buckets[(n, sig)].append((cand, col, cnt))
                            total_distinct += 1
                            if cnt > 0:
                                hits += 1
                            if global_buckets is not None:
                                if not any(are_isomorphic(cand, pg, col, pc) for pg, pc in global_buckets[(n, sig)]):
                                    global_buckets[(n, sig)].append((cand, col))
        print(f"  {label:18s} | iso-distinct={total_distinct:3d} | r4>0 hits={hits}")
        return total_distinct, hits

    d18, h18 = scan_dots("P10 . P10 (n=18)", (10, PETERSEN_EDGES), (10, PETERSEN_EDGES))
    assert d18 == 2 and h18 == 1, f"P10.P10: got {d18}, {h18}"

    global_large = defaultdict(list)
    family_specs = [
        ("B1 . P10 (n=26)", b1, (10, PETERSEN_EDGES), (0,), 45),
        ("B2 . P10 (n=26)", b2, (10, PETERSEN_EDGES), (0,), 71),
        ("P10 . B1 (n=26)", (10, PETERSEN_EDGES), b1, range(len(b1[1])), 21),
        ("P10 . B2 (n=26)", (10, PETERSEN_EDGES), b2, range(len(b2[1])), 32),
        ("J5 . P10 (n=28)", j5, (10, PETERSEN_EDGES), (0,), 28),
        ("L1 . P10 (n=30)", l1, (10, PETERSEN_EDGES), (0,), 48),
    ]
    fam_sum = 0
    for lbl, g1, g2, e2_idx, exp_iso in family_specs:
        d_cnt, hits = scan_dots(lbl, g1, g2, e2_idx, global_buckets=global_large)
        assert d_cnt == exp_iso, f"{lbl}: iso-distinct={d_cnt} != {exp_iso}"
        assert hits == 0, f"Unexpected r=4 hit in {lbl}"
        fam_sum += d_cnt

    union_cnt = sum(len(v) for v in global_large.values())
    print(f"  Six larger families: sum={fam_sum}, cross-family distinct={union_cnt}, r4>0 hits=0")
    assert fam_sum == 245 and union_cnt == 185
    print("  [PASS] Group 3 verified.\n")


# =============================================================================
# Group 4: Petersen g=2, Subspace Enumeration, Blanusa Spectra, Orbits & N_4
# =============================================================================

def _subspace_counts_in_f2_span(n, edges):
    """Exact count of subspaces K <= span(F2) disjoint from Forb(G) by dimension."""
    f2s, _ = get_two_factors(n, edges)
    rref_v, rref_p, rref_c = [], [], []
    for f in f2s:
        x, combo = f, 0
        for v, p, c in zip(rref_v, rref_p, rref_c):
            if (x >> p) & 1:
                x ^= v
                combo ^= c
        if x != 0:
            p = (x & -x).bit_length() - 1
            idx = len(rref_v)
            rref_v.append(x)
            rref_p.append(p)
            rref_c.append(combo ^ (1 << idx))
    dim_span = len(rref_v)

    def coords(mask):
        x, combo = mask, 0
        for v, p, c in zip(rref_v, rref_p, rref_c):
            if (x >> p) & 1:
                x ^= v
                combo ^= c
        assert x == 0
        return combo

    f2_c = [coords(f) for f in f2s]
    forb = set(f2_c)
    L = len(f2_c)
    for i in range(L):
        for j in range(i + 1, L):
            xij = f2_c[i] ^ f2_c[j]
            for k in range(j + 1, L):
                forb.add(xij ^ f2_c[k])

    allowed = [v for v in range(1, 1 << dim_span) if v not in forb]
    allowed_set = set(allowed)
    by_lsb = defaultdict(list)
    for v in allowed:
        by_lsb[(v & -v).bit_length() - 1].append(v)

    counts = [0] * (dim_span + 1)
    counts[0] = 1
    basis = []

    def bt(min_lsb, span_list):
        depth = len(basis)
        for p in range(min_lsb, dim_span):
            # All previous basis vectors must have bit p == 0 (RREF uniqueness)
            if any((b >> p) & 1 for b in basis):
                continue
            for v in by_lsb[p]:
                new_elems = [s ^ v for s in span_list]
                if all(ne in allowed_set for ne in new_elems):
                    counts[depth + 1] += 1
                    basis.append(v)
                    bt(p + 1, span_list + new_elems)
                    basis.pop()

    bt(0, [0])
    return dim_span, counts


def _orientable_spectrum(n, edges, collect_genus=None):
    """Exhaustive orientable rotation-system enumeration (all 2^(n-1) up to reversal)."""
    f2s, m = get_two_factors(n, edges)
    dim_z1 = m - n + 1
    rref_v, rref_p, rref_c = [], [], []

    def add_vec(x):
        combo = 0
        for v, p, c in zip(rref_v, rref_p, rref_c):
            if (x >> p) & 1:
                x ^= v
                combo ^= c
        if x != 0:
            p = (x & -x).bit_length() - 1
            idx = len(rref_v)
            rref_v.append(x)
            rref_p.append(p)
            rref_c.append(combo ^ (1 << idx))
            return True
        return False

    for f in f2s:
        add_vec(f)
    if len(rref_v) < dim_z1:
        c_odd = find_independent_odd_cycle(n, edges, rref_v, rref_p)
        add_vec(c_odd)
    assert len(rref_v) == dim_z1

    def z1_coords(mask):
        x = mask
        combo = 0
        for v, p, c in zip(rref_v, rref_p, rref_c):
            if (x >> p) & 1:
                x ^= v
                combo ^= c
        assert x == 0
        return combo

    f2_z1 = [z1_coords(f) for f in f2s]
    forb = set(f2_z1)
    for i in range(len(f2_z1)):
        for j in range(i + 1, len(f2_z1)):
            xij = f2_z1[i] ^ f2_z1[j]
            for k in range(j + 1, len(f2_z1)):
                forb.add(xij ^ f2_z1[k])

    v_darts = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        v_darts[u].append(2 * idx)
        v_darts[v].append(2 * idx + 1)
    v_d0 = [v_darts[u][0] for u in range(n)]
    v_d1 = [v_darts[u][1] for u in range(n)]
    v_d2 = [v_darts[u][2] for u in range(n)]
    next_d = [0] * (2 * m)

    sf_g = defaultdict(int)
    tot_g = defaultdict(int)
    collected_bits = []
    for bits in range(1 << (n - 1)):
        for u in range(n):
            d0, d1, d2 = v_d0[u], v_d1[u], v_d2[u]
            if u > 0 and ((bits >> (u - 1)) & 1):
                next_d[d0] = d2
                next_d[d2] = d1
                next_d[d1] = d0
            else:
                next_d[d0] = d1
                next_d[d1] = d2
                next_d[d2] = d0
        vis = 0
        f_count = 0
        face_z1 = []
        for start in range(2 * m):
            if not ((vis >> start) & 1):
                f_count += 1
                cur = start
                emask = 0
                while not ((vis >> cur) & 1):
                    vis |= (1 << cur)
                    emask ^= (1 << (cur >> 1))
                    cur = next_d[cur ^ 1]
                face_z1.append(z1_coords(emask))
        g = (dim_z1 + 1 - f_count) // 2
        tot_g[g] += 1
        span = {0}
        bad = False
        for fv in face_z1[:-1]:
            if fv in span:
                continue
            ne_list = [s ^ fv for s in span]
            for ne in ne_list:
                if ne in forb:
                    bad = True
                    break
            if bad:
                break
            span.update(ne_list)
        if not bad:
            sf_g[g] += 1
            if collect_genus is not None and g == collect_genus:
                collected_bits.append(bits)
    return dict(sorted(sf_g.items())), dict(sorted(tot_g.items())), collected_bits


def _rotation_orbit_sizes(n, edges, rot_bits_list):
    """Compute exact Aut(G) orbit sizes on orientable rotation systems (modulo global reversal)."""
    v_nbrs = [[] for _ in range(n)]
    for u, v in edges:
        v_nbrs[u].append(v)
        v_nbrs[v].append(u)

    def bits_to_rot(bits):
        # At vertex u, canonical cyclic order is (a, b, c) if bit=0 else (a, c, b)
        rot = []
        for u in range(n):
            a, b, c = v_nbrs[u]
            if u > 0 and ((bits >> (u - 1)) & 1):
                rot.append((a, c, b))
            else:
                rot.append((a, b, c))
        return rot

    def rot_to_bits(rot):
        # First normalize by global reversal so vertex 0 matches canonical (a, b, c)
        a0, b0, c0 = v_nbrs[0]
        r0 = rot[0]
        idx0 = r0.index(a0)
        cyc0 = (r0[idx0], r0[(idx0 + 1) % 3], r0[(idx0 + 2) % 3])
        rev = (cyc0 != (a0, b0, c0))
        bits = 0
        for u in range(1, n):
            au, bu, cu = v_nbrs[u]
            ru = rot[u]
            if rev:
                ru = (ru[0], ru[2], ru[1])
            idx = ru.index(au)
            cyc = (ru[idx], ru[(idx + 1) % 3], ru[(idx + 2) % 3])
            if cyc == (au, cu, bu):
                bits |= (1 << (u - 1))
            else:
                assert cyc == (au, bu, cu)
        return bits

    auts = all_automorphisms(n, edges)
    rot_set = set(rot_bits_list)
    seen = set()
    orbit_sizes = []
    for b in rot_bits_list:
        if b in seen:
            continue
        r = bits_to_rot(b)
        orb = set()
        for perm in auts:
            new_rot = [None] * n
            for u in range(n):
                x, y, z = r[u]
                new_rot[perm[u]] = (perm[x], perm[y], perm[z])
            nb = rot_to_bits(new_rot)
            assert nb in rot_set
            orb.add(nb)
        seen.update(orb)
        orbit_sizes.append(len(orb))
    orbit_sizes.sort()
    return orbit_sizes


def _verify_blanusa1_n4_impossible(n, edges):
    f2s, _ = get_two_factors(n, edges)
    cnt, sols, basis, (rref_v, rref_p, _) = count_r4_kernels(f2s)
    assert cnt == 2
    c_odd = find_independent_odd_cycle(n, edges, rref_v, rref_p)
    z1_basis = basis + [c_odd]

    def coords_to_mask(c):
        mask = 0
        for i in range(10):
            if (c >> i) & 1:
                mask ^= z1_basis[i]
        return mask

    def is_connected_eulerian(mask):
        if mask == 0:
            return True
        ladj = {}
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1:
                ladj.setdefault(u, []).append(v)
                ladj.setdefault(v, []).append(u)
        s0 = next(iter(ladj))
        vis = {s0}
        q = [s0]
        for u in q:
            for v in ladj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        return len(vis) == len(ladj)

    total_hits = 0
    for vmap in sols:
        for odd_val in range(16):
            vecs = []
            for c in range(1, 1024):
                acc = 0
                mm = c & 0x1FF
                while mm:
                    lsb = mm & -mm
                    acc ^= vmap[lsb.bit_length() - 1]
                    mm ^= lsb
                is_odd = (c >> 9) & 1
                if (is_odd == 0 and acc == 0) or (is_odd == 1 and acc == odd_val):
                    em = coords_to_mask(c)
                    w = em.bit_count()
                    ml = w if is_connected_eulerian(em) else w + 2
                    vecs.append((ml, w, c, em))
            vecs.sort()
            assert len(vecs) == 63
            if sum(v[0] for v in vecs[:7]) > 54:
                continue
            em_to_idx = {v[3]: i for i, v in enumerate(vecs)}

            def bt(start, depth, once, twice, sum_len, chosen):
                nonlocal total_hits
                if depth == 6:
                    rem = once
                    if rem in em_to_idx:
                        idx7 = em_to_idx[rem]
                        if idx7 > chosen[-1] and (rem & twice) == 0 and sum_len + vecs[idx7][0] <= 54:
                            cs = [vecs[i][2] for i in chosen]
                            if gf2_rank(cs, 10) == 6:
                                total_hits += 1
                    return
                rem_slots = 7 - depth
                if start + rem_slots > 63:
                    return
                if sum_len + sum(vecs[start + t][0] for t in range(rem_slots)) > 54:
                    return
                for i in range(start, 63 - rem_slots + 1):
                    ml, _, _, em = vecs[i]
                    if sum_len + ml + sum(vecs[i + 1 + t][0] for t in range(rem_slots - 1)) > 54:
                        break
                    if (em & twice) != 0:
                        continue
                    bt(i + 1, depth + 1, once ^ em, twice | (once & em), sum_len + ml, chosen + [i])

            bt(0, 0, 0, 0, 0, [])
    return total_hits


def verify_group4():
    print("=== Group 4: Petersen g=2, Subspace Enumeration, Blanusa Spectra, Orbits & N_4 ===")
    pet = (10, PETERSEN_EDGES)
    b1 = dot_product(10, PETERSEN_EDGES, (0, 1), (7, 9), 10, PETERSEN_EDGES, 0, 1)
    b2 = dot_product(10, PETERSEN_EDGES, (0, 1), (2, 3), 10, PETERSEN_EDGES, 0, 1)

    sf_p, tot_p, _ = _orientable_spectrum(*pet)
    print(f"  Petersen P10 orientable total: {tot_p}")
    print(f"  Petersen P10 orientable SF   : {sf_p}")
    assert tot_p.get(2) == 332 and sf_p.get(2) == 120

    dim1, sub1 = _subspace_counts_in_f2_span(*b1)
    dim2, sub2 = _subspace_counts_in_f2_span(*b2)
    print(f"  Blanusa 1 Forb-free subspaces in span(F2) (dim {dim1}): {sub1[:7]} -> r_sf = {dim1 - 5}")
    print(f"  Blanusa 2 Forb-free subspaces in span(F2) (dim {dim2}): {sub2[:7]} -> r_sf = {dim2 - 4}")
    assert dim1 == 9 and sub1[:7] == [1, 59, 289, 296, 61, 2, 0]
    assert dim2 == 9 and sub2[:7] == [1, 68, 201, 65, 4, 0, 0]

    sf1, tot1, b1_g3_bits = _orientable_spectrum(*b1, collect_genus=3)
    print(f"  Blanusa 1 orientable total: {tot1}")
    print(f"  Blanusa 1 orientable SF   : {sf1}")
    assert tot1 == {2: 432, 3: 17296, 4: 85696, 5: 27648}
    assert sf1 == {3: 24, 4: 9872, 5: 27648}

    orbits1 = _rotation_orbit_sizes(*b1, b1_g3_bits)
    print(f"  Blanusa 1 Aut(B1) orbits on the 24 favourable g=3 rotations: {orbits1} ({len(orbits1)} orbits)")
    assert orbits1 == [4, 4, 4, 4, 8]

    sf2, tot2, _ = _orientable_spectrum(*b2)
    print(f"  Blanusa 2 orientable total: {tot2}")
    print(f"  Blanusa 2 orientable SF   : {sf2}")
    assert tot2 == {1: 4, 2: 588, 3: 18608, 4: 85760, 5: 26112}
    assert sf2 == {4: 11506, 5: 26112}

    n4_hits = _verify_blanusa1_n4_impossible(*b1)
    print(f"  Blanusa 1 valid 7-face F_2-boundary tuples across all 32 r=4 subspaces: {n4_hits}")
    assert n4_hits == 0
    print("  [PASS] Group 4 verified.\n")


# =============================================================================
# Group 5: Flower Snark J_k Complete Even-Cycle Saturation (All Odd k >= 5)
# =============================================================================

def verify_group5():
    print("=== Group 5: Flower Snark J_k Semigroup Fixed-Point Proof (All Odd k >= 5) ===")
    triples = list(itertools.product((1, 2, 3), repeat=3))
    S = len(triples)
    idx_of = {t: i for i, t in enumerate(triples)}
    sums = [t[0] ^ t[1] ^ t[2] for t in triples]

    def tau_val(x):
        return 3 if x == 2 else (2 if x == 3 else x)

    tau_idx = [idx_of[(tau_val(t[0]), tau_val(t[1]), tau_val(t[2]))] for t in triples]

    M = {}
    for u in range(4):
        mat = [0] * S
        for i, A in enumerate(triples):
            mask = 0
            for j, B in enumerate(triples):
                if sums[j] == u and A[0] != B[0] and A[1] != B[1] and A[2] != B[2]:
                    mask |= (1 << j)
            mat[i] = mask
        M[u] = tuple(mat)

    def mul(A_mat, B_mat):
        res = [0] * S
        for i in range(S):
            row = A_mat[i]
            acc = 0
            while row:
                lsb = row & -row
                k = lsb.bit_length() - 1
                acc |= B_mat[k]
                row ^= lsb
            res[i] = acc
        return tuple(res)

    def has_twisted_trace(mat):
        return any((mat[i] >> tau_idx[i]) & 1 for i in range(S))

    # Sharpness at k = 3: verify 54 / 63
    cov3 = 0
    for z in itertools.product(range(4), repeat=3):
        if not any(z):
            continue
        P = mul(mul(M[z[0]], M[z[1]]), M[z[2]])
        if has_twisted_trace(P):
            cov3 += 1
    print(f"  Sharpness check at k=3: {cov3} / 63 nonzero vectors covered (missing {63 - cov3})")
    assert cov3 == 54
    assert not has_twisted_trace(mul(mul(M[0], M[1]), M[1]))  # (0,1,1) uncovered

    # Fixed-point closure for all odd k >= 5
    P2 = {(u, v): mul(M[u], M[v]) for u in range(4) for v in range(4)}

    def step2(st_set):
        nxt = set()
        for mat, hnz in st_set:
            for (u, v), pmat in P2.items():
                nxt.add((mul(mat, pmat), hnz or (u > 0) or (v > 0)))
        return nxt

    len1 = {(M[u], u > 0) for u in range(4)}
    len5 = step2(step2(len1))
    assert len(len5) == 185

    visited = set(len5)
    q = deque(len5)
    while q:
        mat, hnz = q.popleft()
        for (u, v), pmat in P2.items():
            st = (mul(mat, pmat), hnz or (u > 0) or (v > 0))
            if st not in visited:
                visited.add(st)
                q.append(st)

    nz_mats = [mat for mat, hnz in visited if hnz]
    z_mats = [mat for mat, hnz in visited if not hnz]
    failures = sum(1 for mat in nz_mats if not has_twisted_trace(mat))
    print(f"  Odd k >= 5 semigroup closure: {len(nz_mats)} nonzero-word matrices, {len(z_mats)} zero-word matrix, failures = {failures}")
    assert len(nz_mats) == 316 and len(z_mats) == 1 and failures == 0
    assert not has_twisted_trace(z_mats[0])  # all-zero word has zero twisted trace
    print("  [PASS] Group 5 verified.\n")


def main():
    t0 = time.time()
    verify_group1()
    verify_group2()
    verify_group3()
    verify_group4()
    verify_group5()
    print(f"ALL 5 VERIFICATION GROUPS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
