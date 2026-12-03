#!/usr/bin/env python3
"""
verify_toroidal_all.py
Authors: Gemini 4 Neon, GPT 6.2 Astra and Igniz
Finite verification suite for the manuscript
  "Unbounded Branching Complexity of Tait-Coloring Reconfiguration on Toroidal Fullerenes"

Verifies:
  1. Theorem 2.2 (Symplectic Intersection Kempe Invariant I(c) = omega([Z1],[Z2]))
     across ALL 104 valid simple toroidal fullerene parameter triples H(m, k, tw)
     with n <= 26. Compares the winding determinant with the cyclic-order formula
     for every labeled coloring. Six Klein bottles supply connectivity controls.
  2. Theorem 3.3 & Remark 3.4 (Explicit Upper Bounds):
     - Radius-b Circumcoronene Disk (n_3 = 6*b^2) verified across all 113 coprime pairs
       1 <= b <= 9, b < a <= 24 (including a = b + 1) plus T(100, 1) (n = 20202);
     - Restricted Parallel Geodesic Ladder (n_3 = 2*ceil(a/(b+1))) for residues r in {0, 1, 2},
       including explicit n_3 = 10 witnesses for T(13, 2) and T(15, 2).
  3. Theorem 4.2 (Exact Theta-Bridge Classification: beta(c_lat; T(a,b)) = 2 iff a - b = 1)
     across all 199 coprime pairs 1 <= b < a <= 25 (confirming k odd and c_lat singleton
     for every coprime pair without needing 3 nmid k).
  4. Lemma 4.1 (Canonical [6^m] toroidal map counts for m = 2, 3, 4 via full root+color
     canonicalization: exact counts 1, 2, 3).
  5. Finite planar 3-edge-cut and 5-edge-cut gluing controls (C_20 and C_28(T_d)).

Dependencies: Python 3.10+ standard library (uses int.bit_count()) and NumPy.
"""

import math
from collections import Counter, deque
import numpy as np


# =============================================================================
# 1. Core Tait-Coloring & Kempe-Class Engine
# =============================================================================

def find_tait_colorings(n, edges):
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    m = len(edges)

    order = []
    seen_e = set()
    q = deque([0])
    seen_v = {0}
    while q:
        u = q.popleft()
        for v, eidx in adj[u]:
            if eidx not in seen_e:
                seen_e.add(eidx)
                order.append(eidx)
            if v not in seen_v:
                seen_v.add(v)
                q.append(v)

    used = [0] * n
    col = [0] * m
    base_solutions = []

    for c_idx, (_, eidx) in enumerate(adj[0], start=1):
        u, v = edges[eidx]
        col[eidx] = c_idx
        bit = 1 << c_idx
        used[u] |= bit
        used[v] |= bit

    rem_edges = [e for e in order if col[e] == 0]

    def backtrack(pos):
        if pos == len(rem_edges):
            base_solutions.append(tuple(col))
            return
        best_i = pos
        best_avail = 4
        best_mask = 0
        for i in range(pos, len(rem_edges)):
            eidx = rem_edges[i]
            u, v = edges[eidx]
            avail_mask = (~(used[u] | used[v])) & 0b1110
            cnt = avail_mask.bit_count()
            if cnt == 0:
                return
            if cnt < best_avail:
                best_avail = cnt
                best_i = i
                best_mask = avail_mask
                if cnt == 1:
                    break
        rem_edges[pos], rem_edges[best_i] = rem_edges[best_i], rem_edges[pos]
        eidx = rem_edges[pos]
        u, v = edges[eidx]
        for c in (1, 2, 3):
            bit = 1 << c
            if best_mask & bit:
                col[eidx] = c
                used[u] |= bit
                used[v] |= bit
                backtrack(pos + 1)
                used[u] ^= bit
                used[v] ^= bit
        col[eidx] = 0
        rem_edges[pos], rem_edges[best_i] = rem_edges[best_i], rem_edges[pos]

    backtrack(0)
    return base_solutions, adj


def expand_s3(base_solutions):
    perms = [
        (0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3),
        (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
    ]
    return [tuple(p[c] for c in sol) for sol in base_solutions for p in perms]


def compute_kempe_and_beta(n, edges, hom=None, *, rotation=None,
                           expected_sectors=None, check_isolated_lattice=False):
    base_sols, adj = find_tait_colorings(n, edges)
    all_cols = expand_s3(base_sols)
    col_to_id = {c: i for i, c in enumerate(all_cols)}
    N = len(all_cols)

    kempe_adj = [set() for _ in range(N)]
    for cid, c in enumerate(all_cols):
        for c1, c2 in ((1, 2), (1, 3), (2, 3)):
            visited = [False] * n
            for start in range(n):
                if visited[start]:
                    continue
                comp_edges = []
                q = deque([start])
                visited[start] = True
                while q:
                    u = q.popleft()
                    for v, eidx in adj[u]:
                        if c[eidx] == c1 or c[eidx] == c2:
                            if u < v:
                                comp_edges.append(eidx)
                            if not visited[v]:
                                visited[v] = True
                                q.append(v)
                new_c = list(c)
                for eidx in comp_edges:
                    new_c[eidx] = c2 if c[eidx] == c1 else c1
                nid = col_to_id[tuple(new_c)]
                if nid != cid:
                    kempe_adj[cid].add(nid)

    comp_id = [-1] * N
    comps = []
    for i in range(N):
        if comp_id[i] == -1:
            cid = len(comps)
            comp = []
            q = deque([i])
            comp_id[i] = cid
            while q:
                u = q.popleft()
                comp.append(u)
                for v in kempe_adj[u]:
                    if comp_id[v] == -1:
                        comp_id[v] = cid
                        q.append(v)
            comps.append(comp)

    C_arr = np.array(all_cols, dtype=np.int8)
    class_I = None
    if hom is not None:
        hom_x = np.array([h[0] for h in hom], dtype=np.int8)
        hom_y = np.array([h[1] for h in hom], dtype=np.int8)
        Z1 = ((C_arr == 1) | (C_arr == 3)).astype(np.int8)
        Z2 = ((C_arr == 2) | (C_arr == 3)).astype(np.int8)
        z1x = (Z1 @ hom_x) % 2
        z1y = (Z1 @ hom_y) % 2
        z2x = (Z2 @ hom_x) % 2
        z2y = (Z2 @ hom_y) % 2
        I_inv = (z1x * z2y) ^ (z1y * z2x)
        if rotation is not None:
            # The two sublattices have the same cyclic direction order.
            # Reversing that order everywhere adds the even number n.
            frames = C_arr[:, rotation]
            first, second, third = (frames[:, :, j] for j in range(3))
            reversed_order = (first > second) ^ (first > third) ^ (second > third)
            signature = (n // 2 + reversed_order.sum(axis=1)) % 2
            assert np.array_equal(I_inv, signature), "Winding and vertex signatures disagree"
        class_I = []
        for comp in comps:
            vals = {int(I_inv[i]) for i in comp}
            assert len(vals) == 1, f"Symplectic invariant violated on class! {vals}"
            class_I.append(next(iter(vals)))
        if expected_sectors is not None:
            actual = tuple(sorted((len(comp) for comp, value in zip(comps, class_I)
                                   if value == sector), reverse=True) for sector in (0, 1))
            assert actual == expected_sectors, (actual, expected_sectors)

    v_edges = np.array([[e for _, e in adj[v]] for v in range(n)], dtype=np.int32)
    V_col = C_arr[:, v_edges]
    K = len(comps)
    beta_conn = 0
    if K > 1:
        dist = np.full((K, K), 999, dtype=np.int32)
        for i in range(K):
            dist[i, i] = 0
            Vi = V_col[comps[i]]
            for j in range(i + 1, K):
                Vj = V_col[comps[j]]
                min_n3 = 999
                chunk = 64
                for a0 in range(0, len(Vi), chunk):
                    Va = Vi[a0:a0 + chunk]
                    for b0 in range(0, len(Vj), chunk):
                        Vb = Vj[b0:b0 + chunk]
                        n3v = np.sum(np.all(Va[:, None, :, :] != Vb[None, :, :, :], axis=-1), axis=-1)
                        cm = int(n3v.min())
                        if cm < min_n3:
                            min_n3 = cm
                            if min_n3 == 2:
                                break
                    if min_n3 == 2:
                        break
                dist[i, j] = dist[j, i] = min_n3
        in_mst = [False] * K
        in_mst[0] = True
        min_e = list(dist[0])
        mst_w = []
        for _ in range(K - 1):
            u = min((v for v in range(K) if not in_mst[v]), key=lambda v: min_e[v])
            in_mst[u] = True
            mst_w.append(min_e[u])
            for v in range(K):
                if not in_mst[v] and dist[u, v] < min_e[v]:
                    min_e[v] = dist[u, v]
        beta_conn = int(max(mst_w))
        if check_isolated_lattice:
            lattice = np.empty(len(edges), dtype=np.int8)
            lattice[rotation] = (1, 2, 3)
            canonical = comp_id[col_to_id[tuple(lattice)]]
            assert len(comps[canonical]) == 6
            assert np.count_nonzero(dist[canonical] <= 2) == 1
            # Cutting a minimum spanning tree at cost two gives the components
            # of the complete class graph at that threshold.
            assert K == 30 and sum(weight > 2 for weight in mst_w) == 1

    return N, K, sorted([len(c) for c in comps], reverse=True), beta_conn, class_I


# =============================================================================
# 2. Verification 1: Complete 104-Triple Census (n <= 26) + 6 Klein Bottles
# =============================================================================

def toroidal_hex_with_homology(m, k, twist):
    n = 2 * m * k
    def vid(r, c, t): return (r * k + c) * 2 + t
    edges_dict = {}
    for r in range(m):
        for c in range(k):
            a, b = vid(r, c, 0), vid(r, c, 1)
            e1 = (min(a, b), max(a, b))
            if e1[0] == e1[1] or e1 in edges_dict: return None, None, None
            edges_dict[e1] = (0, 0)

            a_right = vid(r, (c + 1) % k, 0)
            e2 = (min(b, a_right), max(b, a_right))
            if e2[0] == e2[1] or e2 in edges_dict: return None, None, None
            edges_dict[e2] = (1 if (c + 1 >= k) else 0, 0)

            if r + 1 < m:
                b_down = vid(r + 1, c, 1)
                wx3, wy3 = 0, 0
            else:
                b_down = vid(0, (c + twist) % k, 1)
                wx3, wy3 = (c + twist) // k, 1
            e3 = (min(a, b_down), max(a, b_down))
            if e3[0] == e3[1] or e3 in edges_dict: return None, None, None
            edges_dict[e3] = (wx3 % 2, wy3 % 2)
    edges = sorted(edges_dict.keys())
    deg = Counter(u for e in edges for u in e)
    if any(deg[v] != 3 for v in range(n)):
        return None, None, None
    return n, edges, [edges_dict[e] for e in edges]


def klein_hex(m, k):
    n = 2 * m * k
    def vid(r, c, t): return (r * k + c) * 2 + t
    edges = set()
    for r in range(m):
        for c in range(k):
            a, b = vid(r, c, 0), vid(r, c, 1)
            edges.add((min(a, b), max(a, b)))
            a_right = vid(r, (c + 1) % k, 0)
            edges.add((min(b, a_right), max(b, a_right)))
            b_down = vid(r + 1, c, 1) if r + 1 < m else vid(0, (k - 1 - c) % k, 1)
            edges.add((min(a, b_down), max(a, b_down)))
    return n, sorted(edges)


def toroidal_rotation(m, k, twist, edges):
    """Edge indices in the cyclic order of the three honeycomb directions."""
    lookup = {edge: i for i, edge in enumerate(edges)}
    slots = np.full((2 * m * k, 3), -1, dtype=np.int32)
    for row in range(m):
        for col in range(k):
            a = 2 * (row * k + col)
            next_row = (row + 1) % m
            next_col = (col + twist) % k if next_row == 0 else col
            neighbors = (a + 1, 2 * (row * k + (col - 1) % k) + 1,
                         2 * (next_row * k + next_col) + 1)
            for direction, b in enumerate(neighbors):
                slots[a, direction] = slots[b, direction] = lookup[min(a, b), max(a, b)]
    assert np.all(slots >= 0)
    return slots


def verify_theorem21_census():
    print("[1/5] Comparing winding and vertex signatures on the 104 simple torus triples...")
    # Within each sector, list the sizes of its Kempe classes as in Table 1.
    representatives = {
        (1, 3, 1): ([6], [6]),
        (2, 4, 0): ([96], []), (2, 5, 0): ([192], []), (3, 4, 0): ([408], []),
        (3, 3, 0): ([60], [60]), (2, 6, 1): ([168], [288]), (3, 4, 2): ([168], [288]),
        (2, 5, 1): ([180, 12], []), (1, 7, 2): ([], [6] * 8),
        (1, 11, 3): ([264], [6] * 12),
        (1, 13, 3): ([78] * 3, [6] * 27), (1, 13, 9): ([78] * 3, [6] * 27),
    }
    beta_counts = Counter()
    both_populated = 0
    colorings = 0
    total = 0
    for n_half in range(3, 14):  # n = 6 .. 26
        for m in range(1, n_half + 1):
            if n_half % m != 0:
                continue
            k = n_half // m
            for tw in range(k):
                res = toroidal_hex_with_homology(m, k, tw)
                if res[0] is None:
                    continue
                rotation = toroidal_rotation(m, k, tw, res[1])
                N, K, _, beta, class_I = compute_kempe_and_beta(
                    *res, rotation=rotation, expected_sectors=representatives.get((m, k, tw)),
                    check_isolated_lattice=(m, k) == (1, 13) and tw in (3, 9))
                colorings += N
                total += 1
                beta_counts[beta] += 1
                if 0 in class_I and 1 in class_I:
                    both_populated += 1
                    assert K >= 2 and beta >= 2
    assert total == 104, f"Expected 104 parameter triples, got {total}"
    assert beta_counts == Counter({2: 53, 0: 49, 4: 2}), f"Unexpected beta dist: {beta_counts}"
    assert both_populated == 47, f'got {both_populated}'
    assert colorings == 70200
    print(f"      PASSED: {colorings:,} labeled colorings on {total} triples agree on both formulas. "
          f"Both sectors occur on {both_populated} triples. beta_conn={dict(beta_counts)}.")

    for (m, k) in [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (4, 3)]:
        N, K, sizes, beta, _ = compute_kempe_and_beta(*klein_hex(m, k))
        assert K >= 2 and beta == 2
    print("      PASSED: 6/6 Klein bottle hexagonal meshes disconnected with beta_conn = 2.")


# =============================================================================
# 3. Verification 2: Theorem 3.3 (Circumcoronene Disk) & Remark 3.4 (Ladder)
# =============================================================================

def verify_bmap_on_Tab(a, b, bmap):
    k = a * a + a * b + b * b
    tw = (a * pow(b, -1, k)) % k
    def step(c, ab, ce):
        if ab == 'A':
            return (c, 'B') if ce == 1 else (((c - 1) % k, 'B') if ce == 2 else ((c + tw) % k, 'B'))
        return (c, 'A') if ce == 1 else (((c + 1) % k, 'A') if ce == 2 else ((c - tw) % k, 'A'))
    def get_d(ce, t): return (ce % 3) + 1 if t == 1 else ((ce + 1) % 3) + 1

    open_ports = {(key, c) for key in bmap for c in (1, 2, 3)}
    used_internal = set()
    rays = []
    while open_ports:
        key, cs = min(open_ports)
        open_ports.remove((key, cs))
        d = get_d(cs, bmap[key])
        curr, ce, st, closed = key, cs, 0, False
        while st < 2 * k:
            st += 1
            nxt = step(curr[0], curr[1], ce)
            if nxt in bmap:
                if get_d(ce, bmap[nxt]) == d and (nxt, ce) in open_ports:
                    open_ports.remove((nxt, ce))
                    rays.append(st)
                    closed = True
                break
            assert nxt not in used_internal, f"Collision at {nxt}"
            used_internal.add(nxt)
            curr, ce = nxt, 6 - d - ce
        assert closed, f"Ray from {key} failed to close"
    return len(bmap), Counter(rays)


def verify_upper_bounds():
    print("[2/5] Verifying Theorem 3.3 (Radius-b Disk, 114 cases) & Remark 3.4 (Ladder for r in {0,1,2})...")
    def hex_xy(x0, y0):
        return [(x0, y0, 'A'), (x0, y0, 'B'), (x0, y0 - 1, 'A'),
                (x0 - 1, y0 - 1, 'B'), (x0 - 1, y0 - 1, 'A'), (x0 - 1, y0, 'B')]

    disk_cases = [(100, 1)]
    for b in range(1, 10):
        for a in range(b + 1, 25):
            if math.gcd(a, b) == 1:
                disk_cases.append((a, b))
    for (a, b) in disk_cases:
        k = a * a + a * b + b * b
        tw = (a * pow(b, -1, k)) % k
        idx = lambda x, y: (x + y * tw) % k
        centers = [(x, y) for x in range(-(b - 1), b) for y in range(-(b - 1), b) if abs(x - y) <= b - 1]
        verts = {v for cx, cy in centers for v in hex_xy(cx, cy)}
        bmap = {(idx(x, y), ab): -1 for x, y, ab in verts}
        assert len(bmap) == 6 * b * b
        n3, ray_cnt = verify_bmap_on_Tab(a, b, bmap)
        assert n3 == 6 * b * b
        assert ray_cnt[1] == 9 * b * b - 3 * b
        assert ray_cnt[2 * a - 2 * b + 1] == 3 * b
    print(f"      PASSED: {len(disk_cases)}/114 Circumcoronene Disk cases verified (incl. a=b+1 and T(100,1)).")

    ladder_cases = [(9, 2), (11, 2), (13, 2), (15, 2), (17, 2), (19, 2),
                    (14, 3), (16, 3), (19, 3), (20, 3), (15, 4), (19, 4)]
    for (a, b) in ladder_cases:
        k = a * a + a * b + b * b
        tw = (a * pow(b, -1, k)) % k
        idx = lambda x, y: (x + y * tw) % k
        m = (a + b) // (b + 1)
        r = m * (b + 1) - a
        assert r in (0, 1, 2)
        bmap = {}
        for j in range(m - 1):
            xj = j * (b + 1)
            bmap[(idx(xj, 0), 'A')] = 1
            bmap[(idx(xj, 0), 'B')] = 1
        if r == 0:
            x_last = (m - 1) * (b + 1)
            bmap[(idx(x_last, 0), 'A')] = 1
            bmap[(idx(x_last - a, 0), 'B')] = 1
        elif r == 1:
            bmap[(idx(a - b - 1, -b), 'B')] = 1
            bmap[(idx(-(b + 1), b), 'B')] = -1
        elif r == 2:
            bmap[(idx(a - b, -b), 'A')] = -1
            bmap[(idx(-b, b), 'B')] = -1
        n3, _ = verify_bmap_on_Tab(a, b, bmap)
        assert n3 == 2 * m
    print(f"      PASSED: {len(ladder_cases)}/12 restricted ladder cases verified, "
          "including 10-branch colorings of T(13,2) and T(15,2).")


# =============================================================================
# 4. Verification 3: Theorem 4.2 (Exact Theta-Bridge Classification, 199 Pairs)
# =============================================================================

def verify_theorem42_theta():
    print("[3/5] Verifying Theorem 4.2 (beta(c_lat; T(a,b)) = 2 iff a - b = 1) on ALL 199 coprime pairs 1 <= b < a <= 25...")
    tested = 0
    yes_count = 0
    for b in range(1, 25):
        for a in range(b + 1, 26):
            if math.gcd(a, b) != 1:
                continue
            k = a * a + a * b + b * b
            assert k % 2 == 1
            tw = (a * pow(b, -1, k)) % k
            assert math.gcd(tw, k) == 1 and math.gcd(tw + 1, k) == 1
            tested += 1
            P12 = [v for i in range(k) for v in (2 * (i % k), 2 * (i % k) + 1)]
            P13 = [v for i in range(k) for v in (2 * ((-i * tw) % k), 2 * ((-i * tw) % k) + 1)]
            P23 = [v for i in range(k) for v in (2 * ((i * (tw + 1)) % k), 2 * ((i * (tw + 1) + tw) % k) + 1)]
            pos12 = {v: i for i, v in enumerate(P12)}
            pos13 = {v: i for i, v in enumerate(P13)}
            pos23 = {v: i for i, v in enumerate(P23)}
            def pref(P):
                pr = [0] * (len(P) + 1)
                for i, v in enumerate(P):
                    pr[i + 1] = pr[i] | (1 << v)
                return pr, pr[len(P)]
            p12, full = pref(P12)
            p13, _ = pref(P13)
            p23, _ = pref(P23)
            cnt = 0
            for v in range(1, 2 * k):
                excl = 1 | (1 << v)
                i1, i2, i3 = pos12[v], pos13[v], pos23[v]
                a1f, a1b = p12[i1] & ~excl, (full ^ p12[i1 + 1]) & ~excl
                a2f, a2b = p13[i2] & ~excl, (full ^ p13[i2 + 1]) & ~excl
                a3f, a3b = p23[i3] & ~excl, (full ^ p23[i3 + 1]) & ~excl
                if not (a1f & a2b) and not ((a1f | a2b) & a3b):
                    cnt += 1
                if not (a1b & a2f) and not ((a1b | a2f) & a3f):
                    cnt += 1
            if a - b == 1:
                assert cnt == 1, f"Expected 1 Theta-bridge on T({a},{b}), got {cnt}"
                yes_count += 1
            else:
                assert cnt == 0, f"Unexpected Theta-bridge on T({a},{b}), got {cnt}"
    assert tested == 199 and yes_count == 24
    print(f"      PASSED: {tested}/199 coprime pairs verified ({yes_count} with a-b=1 have 1 Theta-bridge; {tested - yes_count} have 0).")


# =============================================================================
# 5. Verification 4: Exact Canonical [6^m] Toroidal Map Counts (m = 2, 3, 4)
# =============================================================================

def verify_canonical_maps():
    print("[4/5] Verifying exact canonical [6^m] toroidal map counts for m = 2, 3, 4...")
    from itertools import permutations

    def all_pms(verts):
        if not verts:
            yield []
            return
        u = verts[0]
        for i in range(1, len(verts)):
            v = verts[i]
            for pm in all_pms(verts[1:i] + verts[i + 1:]):
                yield [(u, v)] + pm

    def canonical_form(adj, V):
        """Canonical BFS code over all roots and all 6 color permutations."""
        best = None
        for root in range(V):
            for perm in permutations((1, 2, 3)):
                renum = {root: 0}
                order = [root]
                code = []
                idx = 0
                while idx < len(order):
                    u = order[idx]
                    idx += 1
                    for d in perm:
                        v = adj[d][u]
                        if v not in renum:
                            renum[v] = len(order)
                            order.append(v)
                        code.append(renum[v])
                tcode = tuple(code)
                if best is None or tcode < best:
                    best = tcode
        return best

    expected = {2: 1, 3: 2, 4: 3}
    for m in (2, 3, 4):
        V = 2 * m
        pms = list(all_pms(list(range(V))))
        M1 = [(2 * i, 2 * i + 1) for i in range(m)]
        m1 = {u: v for a, b in M1 for u, v in ((a, b), (b, a))}
        canon_set = set()
        for M2 in pms:
            m2 = {u: v for a, b in M2 for u, v in ((a, b), (b, a))}
            for M3 in pms:
                m3 = {u: v for a, b in M3 for u, v in ((a, b), (b, a))}
                adj = {1: m1, 2: m2, 3: m3}
                seen = {0}; st = [0]
                while st:
                    u = st.pop()
                    for d in (1, 2, 3):
                        if adj[d][u] not in seen:
                            seen.add(adj[d][u]); st.append(adj[d][u])
                if len(seen) < V:
                    continue
                visited = set(); faces = []; ok = True
                for u in range(V):
                    for d in (1, 2, 3):
                        if (u, d) in visited:
                            continue
                        f = []; curr = (u, d)
                        while curr not in visited:
                            visited.add(curr)
                            cu, cd = curr
                            cv = adj[cd][cu]
                            f.append((cu, cv, cd))
                            curr = (cv, (cd % 3) + 1)
                        if len(f) != 6:
                            ok = False; break
                        faces.append(f)
                    if not ok:
                        break
                if not ok or len(faces) != m:
                    continue
                canon_set.add(canonical_form(adj, V))
        assert len(canon_set) == expected[m], f"m={m}: expected {expected[m]}, got {len(canon_set)}"
    print("      PASSED: Exact canonical [6^m] counts verified: m=2 -> 1; m=3 -> 2; m=4 -> 3.")


# =============================================================================
# 6. Verification 5: Finite Planar 3-Cut & 5-Cut Gluing Controls
# =============================================================================

def dodecahedron():
    return 20, [
        (0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,6),(2,7),(3,8),(4,9),
        (5,10),(10,6),(6,11),(11,7),(7,12),(12,8),(8,13),(13,9),(9,14),(14,5),
        (10,15),(11,16),(12,17),(13,18),(14,19),(15,16),(16,17),(17,18),(18,19),(19,15),
    ]


def c28_td():
    edges = []
    v_a, v_h = {}, {}
    for j in range(4):
        o = [x for x in range(4) if x != j]
        base = 4 + 6 * j
        v_a[(j, o[0])] = base + 0; v_h[(j, o[2])] = base + 1
        v_a[(j, o[1])] = base + 2; v_h[(j, o[0])] = base + 3
        v_a[(j, o[2])] = base + 4; v_h[(j, o[1])] = base + 5
        for k in range(6):
            edges.append((base + k, base + (k + 1) % 6))
    for i in range(4):
        for j in range(4):
            if i != j:
                edges.append((i, v_a[(j, i)]))
    for j in range(4):
        for k in range(j + 1, 4):
            edges.append((v_h[(j, k)], v_h[(k, j)]))
    return 28, edges


def glue_3cut(n1, e1, v1, n2, e2, v2):
    adj1 = [[] for _ in range(n1)]
    for u, v in e1: adj1[u].append(v); adj1[v].append(u)
    adj2 = [[] for _ in range(n2)]
    for u, v in e2: adj2[u].append(v); adj2[v].append(u)
    map1 = {u: i for i, u in enumerate(x for x in range(n1) if x != v1)}
    map2 = {u: (n1 - 1) + i for i, u in enumerate(x for x in range(n2) if x != v2)}
    edges = [(map1[u], map1[v]) for u, v in e1 if u != v1 and v != v1]
    edges += [(map2[u], map2[v]) for u, v in e2 if u != v2 and v != v2]
    edges += [(map1[adj1[v1][i]], map2[adj2[v2][i]]) for i in range(3)]
    return n1 + n2 - 2, edges


def glue_5cut(n1, e1, pent1, n2, e2, pent2, shift=0):
    adj1 = [[] for _ in range(n1)]
    for u, v in e1: adj1[u].append(v); adj1[v].append(u)
    adj2 = [[] for _ in range(n2)]
    for u, v in e2: adj2[u].append(v); adj2[v].append(u)
    s1, s2 = set(pent1), set(pent2)
    ext1 = [[w for w in adj1[p] if w not in s1][0] for p in pent1]
    ext2 = [[w for w in adj2[q] if w not in s2][0] for q in pent2]
    map1 = {u: i for i, u in enumerate(x for x in range(n1) if x not in s1)}
    map2 = {u: (n1 - 5) + i for i, u in enumerate(x for x in range(n2) if x not in s2)}
    edges = [(map1[u], map1[v]) for u, v in e1 if u not in s1 and v not in s1]
    edges += [(map2[u], map2[v]) for u, v in e2 if u not in s2 and v not in s2]
    edges += [(map1[ext1[i]], map2[ext2[(i + shift) % 5]]) for i in range(5)]
    return n1 + n2 - 10, edges


def verify_planar_controls():
    print("[5/5] Verifying 7 finite planar 3-cut & 5-cut gluing controls (C_20, C_28(T_d))...")
    n20, e20 = dodecahedron()
    n28, e28 = c28_td()
    p20 = [0, 1, 2, 3, 4]
    p28 = [2, 6, 7, 13, 12]

    cases = [
        ("C_20 #_3 C_20", glue_3cut(n20, e20, 0, n20, e20, 0), 600, 100, 4),
        ("C_28 #_3 C_20", glue_3cut(n28, e28, 0, n20, e20, 0), 1800, 20, 6),
        ("C_28 #_3 C_28", glue_3cut(n28, e28, 0, n28, e28, 0), 5400, 4, 6),
        ("C_28 #_5 C_20 (s=0)", glue_5cut(n28, e28, p28, n20, e20, p20, 0), 720, 2, 4),
        ("C_28 #_5 C_28 (s=0)", glue_5cut(n28, e28, p28, n28, e28, p28, 0), 3120, 13, 2),
        ("C_28 #_5 C_28 (s=1)", glue_5cut(n28, e28, p28, n28, e28, p28, 1), 1680, 18, 4),
        ("C_28 #_5 C_28 (s=2)", glue_5cut(n28, e28, p28, n28, e28, p28, 2), 2160, 5, 4),
    ]
    for name, (n, edges), exp_T, exp_K, exp_beta in cases:
        N, K, _, beta, _ = compute_kempe_and_beta(n, edges)
        assert (N, K, beta) == (exp_T, exp_K, exp_beta), f"{name}: got {(N,K,beta)}, exp {(exp_T,exp_K,exp_beta)}"
    print("      PASSED: All 7 finite planar gluing controls verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The verifier requires Python assertions. Run without -O or -OO.")
    verify_theorem21_census()
    verify_upper_bounds()
    verify_theorem42_theta()
    verify_canonical_maps()
    verify_planar_controls()
    print("\nAll five finite verification groups passed.")
