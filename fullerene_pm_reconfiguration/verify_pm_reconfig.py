#!/usr/bin/env python3
"""
verify_pm_reconfig.py
Authors: Gemini 4 Neon, GPT 6.3 Astra and Igniz

Independent Python + NumPy + SymPy verification suite for:
  "Exact Alternating-Cycle Reconfiguration Thresholds for Perfect Matchings
   of Fullerene Nanotubes"

Run without -O (assertions must be enabled):
  python3 verify_pm_reconfig.py

Verifies 6 groups:
  Group 1: Symbolic transfer matrices, 2x2 quotient identity Q = [[2,1],[1,3]],
           and closed-form sector counts for G_{5,k} and G_{6,k}.
  Group 2: Constructive Phi=1 sweep proof on G_{5,4} (all 4 cut indices r=0,1,2,3
           and explicit single-cycle verification on every move).
  Group 3: Explicit 4k-cycle inter-sector bridges for p in {5,6}, k=2..12
           (continuity, vertex simplicity, pairwise disjointness, degree-1 validity).
  Group 4: Independent all-11-graph census using a distinct algorithm (minimum-degree
           exact-cover enumeration + NumPy vectorized pairwise XOR/popcount + line-graph
           single-cycle check), checking all profiles, G_{6,2} L=10 components, and
           G_{6,5} c(G;6)=248, c(G;16)=10.
  Group 5: Finite Dijkstra barrier certificates for (5,2), (6,2), (6,4), Type O-E
           bridge verification, G_{6,2} 54-matching witness, and 52-vertex single-sector
           counterexample.
  Group 6: Local checks for both prefix inductions, parity classes and transfer quotients.
"""

if not __debug__:
    raise SystemExit("Assertions must be enabled (run without -O).")

from collections import Counter, defaultdict
from heapq import heapify, heappop, heappush
from itertools import combinations, product
import numpy as np
import sympy as sp

POP8 = np.array([bin(i).count("1") for i in range(256)], dtype=np.uint8)


def build_nanotube(p, k):
    n = 2 * p * k
    edges = []
    for i in range(p):
        edges.append((i, (i + 1) % p))
    cuts = []
    c0 = []
    for i in range(p):
        c0.append(len(edges))
        edges.append((i, p + 2 * i))
    cuts.append(c0)
    for r in range(k - 1):
        b = p + 2 * p * r
        for j in range(2 * p):
            edges.append((b + j, b + (j + 1) % (2 * p)))
        if r < k - 2:
            nb = p + 2 * p * (r + 1)
            cr = []
            for i in range(p):
                cr.append(len(edges))
                edges.append((b + 2 * i + 1, nb + 2 * i))
            cuts.append(cr)
    lb, zb = p + 2 * p * (k - 2), p + 2 * p * (k - 1)
    cl = []
    for i in range(p):
        cl.append(len(edges))
        edges.append((lb + 2 * i + 1, zb + i))
    cuts.append(cl)
    for i in range(p):
        edges.append((zb + i, zb + (i + 1) % p))
    return n, edges, cuts


def build_C28_Td():
    face_verts = {0: [1, 2, 3], 1: [0, 3, 2], 2: [0, 1, 3], 3: [0, 2, 1]}
    edges = []
    edge_port = {}
    for f in range(4):
        base = 4 + 6 * f
        for j in range(6):
            edges.append((base + j, base + (j + 1) % 6))
        x, y, z = face_verts[f]
        edges.append((base + 0, x))
        edges.append((base + 2, y))
        edges.append((base + 4, z))
        edge_port[(f, z)] = base + 1
        edge_port[(f, x)] = base + 3
        edge_port[(f, y)] = base + 5
    for f in range(4):
        for g in range(f + 1, 4):
            edges.append((edge_port[(f, g)], edge_port[(g, f)]))
    return 28, edges, []


def build_C60_Ih():
    ico_e = []
    for i in range(5):
        ico_e.append((0, 1 + i))
        ico_e.append((1 + i, 1 + (i + 1) % 5))
        ico_e.append((1 + i, 6 + i))
        ico_e.append((1 + (i + 1) % 5, 6 + i))
        ico_e.append((6 + i, 6 + (i + 1) % 5))
        ico_e.append((6 + i, 11))
    cyc = [None] * 12
    cyc[0] = [1, 2, 3, 4, 5]
    for i in range(5):
        ip, im = (i + 1) % 5, (i + 4) % 5
        cyc[1 + i] = [0, 1 + im, 6 + im, 6 + i, 1 + ip]
        cyc[6 + i] = [1 + i, 1 + ip, 6 + ip, 11, 6 + im]
    cyc[11] = [6, 10, 9, 8, 7]
    vid = {}
    idx = 0
    for u in range(12):
        for v in cyc[u]:
            vid[(u, v)] = idx
            idx += 1
    edges = []
    for u in range(12):
        for i in range(5):
            edges.append((vid[(u, cyc[u][i])], vid[(u, cyc[u][(i + 1) % 5])]))
    for u, v in ico_e:
        edges.append((vid[(u, v)], vid[(v, u)]))
    return 60, edges, []


def build_line_graph_adj(n, edges):
    inc = [0] * n
    for i, (u, v) in enumerate(edges):
        inc[u] |= 1 << i
        inc[v] |= 1 << i
    linked = [inc[u] | inc[v] for u, v in edges]
    return inc, linked


def is_single_cycle(x, linked):
    """Test whether a nonempty 2-regular edge bitmask x is connected (a single cycle)."""
    if x == 0:
        return False
    rem = x
    frontier = rem & -rem
    while frontier:
        b = frontier & -frontier
        rem ^= b
        frontier = (frontier | linked[b.bit_length() - 1]) & rem
    return rem == 0


def enum_pms_exact_cover(n, edges):
    """Exact-cover enumeration with minimum remaining degree pivot (distinct from C++ DFS)."""
    inc, linked = build_line_graph_adj(n, edges)
    dest = edges
    masks = []

    def cover(free, available, result):
        if not free:
            masks.append(result)
            return
        left = free
        deg = 4
        choices = 0
        while left:
            bit = left & -left
            left ^= bit
            cand = inc[bit.bit_length() - 1] & available
            if not cand:
                return
            bc = cand.bit_count()
            if bc < deg:
                choices, deg = cand, bc
                if deg == 1:
                    break
        while choices:
            bit = choices & -choices
            choices ^= bit
            r = bit.bit_length() - 1
            x, y = dest[r]
            cover(free ^ (1 << x) ^ (1 << y), available & ~linked[r], result | bit)

    cover((1 << n) - 1, (1 << len(edges)) - 1, 0)
    assert len(masks) == len(set(masks))
    for m in masks:
        assert all((m & a).bit_count() == 1 for a in inc)
    return masks, inc, linked


# ============================================================
# GROUP 1: Symbolic transfer matrices & 2x2 quotient identity
# ============================================================
def verify_group1():
    print("[Group 1] Symbolic transfer matrices, Q=[[2,1],[1,3]] quotient & closed forms...")

    # Symbolic diagonalization of Q = [[2,1],[1,3]] -> 5 * (Q^{k-1})_{11}
    k_sym = sp.Symbol("k", integer=True, positive=True)
    Q = sp.Matrix([[2, 1], [1, 3]])
    P_mat, D_mat = Q.diagonalize()
    Qk1 = P_mat * (D_mat ** (k_sym - 1)) * P_mat.inv()
    phi3_from_Q = sp.simplify(5 * Qk1[0, 0])
    r1 = (5 + sp.sqrt(5)) / 2
    r2 = (5 - sp.sqrt(5)) / 2
    c1 = (3 - sp.sqrt(5)) / 2
    c2 = (3 + sp.sqrt(5)) / 2
    phi3_closed = c1 * r1 ** k_sym + c2 * r2 ** k_sym
    assert sp.simplify(phi3_from_Q - phi3_closed) == 0, "Symbolic Q-matrix identity failed!"

    def build_tm(p):
        N = 1 << p
        cap = np.zeros(N, dtype=np.int64)
        for m in range(N):
            used = [(m >> i) & 1 for i in range(p)]
            tot = 0
            for wrap in (False, True):
                u = list(used)
                if wrap:
                    if u[p - 1] or u[0]:
                        continue
                    u[p - 1] = u[0] = 1
                ok, j = True, 0
                while j < p:
                    if u[j]:
                        j += 1
                    elif j + 1 < p and not u[j + 1]:
                        u[j] = u[j + 1] = 1
                        j += 2
                    else:
                        ok = False
                        break
                if ok:
                    tot += 1
            cap[m] = tot

        T = np.zeros((N, N), dtype=np.int64)
        for mi in range(N):
            for mo in range(N):
                used = [0] * (2 * p)
                for i in range(p):
                    if (mi >> i) & 1:
                        used[2 * i] = 1
                    if (mo >> i) & 1:
                        used[2 * i + 1] = 1
                tot = 0
                for wrap in (False, True):
                    u = list(used)
                    if wrap:
                        if u[2 * p - 1] or u[0]:
                            continue
                        u[2 * p - 1] = u[0] = 1
                    ok, j = True, 0
                    while j < 2 * p:
                        if u[j]:
                            j += 1
                        elif j + 1 < 2 * p and not u[j + 1]:
                            u[j] = u[j + 1] = 1
                            j += 2
                        else:
                            ok = False
                            break
                    if ok:
                        tot += 1
                if tot > 0:
                    assert mi.bit_count() == mo.bit_count()
                T[mi, mo] = tot
        return cap, T

    cap5, T5 = build_tm(5)
    # Verify exact quotient Q on Phi=3 (2-hole) states of T5
    adj_states = [m for m in range(32) if m.bit_count() == 3 and cap5[m] == 1]
    sep_states = [m for m in range(32) if m.bit_count() == 3 and cap5[m] == 0]
    assert len(adj_states) == 5 and len(sep_states) == 5
    for s in adj_states:
        assert int(sum(T5[s, t] for t in adj_states)) == 2
        assert int(sum(T5[s, t] for t in sep_states)) == 1
    for s in sep_states:
        assert int(sum(T5[s, t] for t in adj_states)) == 1
        assert int(sum(T5[s, t] for t in sep_states)) == 3

    vec = cap5.copy()
    for k in range(2, 11):
        vec = vec @ T5
        sec = {phi: int(sum(vec[m] * cap5[m] for m in range(32) if m.bit_count() == phi))
               for phi in (1, 3, 5)}
        assert int(vec @ cap5) == sum(sec.values())
        assert sec[1] == 5 ** k and sec[5] == 1
        assert sec[3] == int(sp.simplify(phi3_closed.subs(k_sym, k)))

    cap6, T6 = build_tm(6)
    expected_c12 = {2: 54, 3: 272, 4: 1782, 5: 12740}
    vec6 = cap6.copy()
    for k in range(2, 9):
        vec6 = vec6 @ T6
        sec6 = {phi: int(sum(vec6[m] * cap6[m] for m in range(64) if m.bit_count() == phi))
                for phi in (0, 2, 4, 6)}
        total6 = int(vec6 @ cap6)
        assert total6 == sum(sec6.values())
        assert sec6[0] == 2 ** (k + 1) and sec6[6] == 1
        if k in expected_c12:
            assert total6 == expected_c12[k]
    print("  PASSED: Symbolic Q-matrix identity & transfer-matrix sector counts verified.")


# ============================================================
# GROUP 2: Constructive Phi=1 sweep proof (all 4 cut indices + single-cycle)
# ============================================================
def verify_group2():
    print("[Group 2] Constructive Phi=1 sweep proof on G_{5,4} (all 4 indices + single-cycle)...")
    n, edges, cuts = build_nanotube(5, 4)
    pms, _, linked = enum_pms_exact_cover(n, edges)
    phi1 = {}
    for pm in pms:
        if sum((pm >> ei) & 1 for ei in cuts[0]) == 1:
            sig = tuple(next(i for i, ei in enumerate(cut) if (pm >> ei) & 1) for cut in cuts)
            phi1[sig] = pm
    assert len(phi1) == 5 ** 4

    # Check ALL FOUR cut indices r = 0, 1, 2, 3 and single-cycle condition
    for sig, pm in phi1.items():
        i0, i1, i2, i3 = sig
        # r = 0 (top cap)
        d0 = pm ^ phi1[((i0 + 1) % 5, i1, i2, i3)]
        assert d0.bit_count() == (14 if (i0 - i1) % 5 == 0 else 8)
        assert is_single_cycle(d0, linked)
        # r = 1 (interior)
        d1 = pm ^ phi1[(i0, (i1 + 1) % 5, i2, i3)]
        exp1 = 6 + (6 if (i1 - i0) % 5 == 4 else 0) + (6 if (i1 - i2) % 5 == 0 else 0)
        assert d1.bit_count() == exp1 and is_single_cycle(d1, linked)
        # r = 2 (interior)
        d2 = pm ^ phi1[(i0, i1, (i2 + 1) % 5, i3)]
        exp2 = 6 + (6 if (i2 - i1) % 5 == 4 else 0) + (6 if (i2 - i3) % 5 == 0 else 0)
        assert d2.bit_count() == exp2 and is_single_cycle(d2, linked)
        # r = 3 (bottom cap)
        d3 = pm ^ phi1[(i0, i1, i2, (i3 + 1) % 5)]
        assert d3.bit_count() == (14 if (i3 - i2) % 5 == 4 else 8)
        assert is_single_cycle(d3, linked)

    # Execute sweep from all 625 starting matchings
    for start_sig in phi1:
        cur = list(start_sig)
        for r in range(3):
            while cur[r] != cur[r + 1]:
                for j in range(r, -1, -1):
                    nxt = list(cur)
                    nxt[j] = (nxt[j] + 1) % 5
                    diff = phi1[tuple(cur)] ^ phi1[tuple(nxt)]
                    assert diff.bit_count() in (6, 8) and is_single_cycle(diff, linked)
                    cur = nxt
        while cur[0] != 0:
            nxt = list(cur)
            nxt[3] = (nxt[3] + 1) % 5
            diff = phi1[tuple(cur)] ^ phi1[tuple(nxt)]
            assert diff.bit_count() == 8 and is_single_cycle(diff, linked)
            cur = nxt
            for j in range(2, -1, -1):
                nxt = list(cur)
                nxt[j] = (nxt[j] + 1) % 5
                diff = phi1[tuple(cur)] ^ phi1[tuple(nxt)]
                assert diff.bit_count() in (6, 8) and is_single_cycle(diff, linked)
                cur = nxt
        assert tuple(cur) == (0, 0, 0, 0)
    print("  PASSED: All 4 indices, single-cycle checks, and 625 sweep trajectories verified.")


# ============================================================
# GROUP 3: Explicit 4k-cycle inter-sector bridges
# ============================================================
def verify_group3():
    print("[Group 3] Explicit 4k-cycle inter-sector bridges (continuity, simplicity, disjointness)...")
    for p in (5, 6):
        for k in range(2, 13):
            n, edges, cuts = build_nanotube(p, k)
            inc, _ = build_line_graph_adj(n, edges)
            eidx = {(min(u, v), max(u, v)): ei for ei, (u, v) in enumerate(edges)}
            M = 0
            for cut in cuts:
                for ei in cut:
                    M |= 1 << ei
            assert all((M & a).bit_count() == 1 for a in inc)

            used_vertices_all_bridges = set()
            for t in range(p // 2):
                cA, cB = 2 * t, 2 * t + 1
                cyc_edges = [(cA, p + 2 * cA)]
                for r in range(k - 1):
                    b = p + 2 * p * r
                    cyc_edges.append((b + 2 * cA, b + 2 * cA + 1))
                    if r < k - 2:
                        nb = p + 2 * p * (r + 1)
                        cyc_edges.append((b + 2 * cA + 1, nb + 2 * cA))
                lb, zb = p + 2 * p * (k - 2), p + 2 * p * (k - 1)
                cyc_edges.append((lb + 2 * cA + 1, zb + cA))
                cyc_edges.append((zb + cA, zb + cB))
                cyc_edges.append((zb + cB, lb + 2 * cB + 1))
                for r in range(k - 2, -1, -1):
                    b = p + 2 * p * r
                    cyc_edges.append((b + 2 * cB + 1, b + 2 * cB))
                    if r > 0:
                        pb = p + 2 * p * (r - 1)
                        cyc_edges.append((b + 2 * cB, pb + 2 * cB + 1))
                cyc_edges.append((p + 2 * cB, cB))
                cyc_edges.append((cB, cA))

                assert len(cyc_edges) == 4 * k
                # Continuity & vertex simplicity
                verts = []
                for idx_e, (u, v) in enumerate(cyc_edges):
                    nxt_u, _ = cyc_edges[(idx_e + 1) % (4 * k)]
                    assert v == nxt_u, "Bridge cycle not continuous!"
                    verts.append(u)
                assert len(set(verts)) == 4 * k, "Bridge cycle not simple!"
                assert used_vertices_all_bridges.isdisjoint(verts), "Bridges not vertex-disjoint!"
                used_vertices_all_bridges.update(verts)

                cmask = 0
                for idx_e, (u, v) in enumerate(cyc_edges):
                    ei = eidx[(min(u, v), max(u, v))]
                    assert ((M >> ei) & 1) == (1 if idx_e % 2 == 0 else 0)
                    cmask |= 1 << ei
                assert cmask.bit_count() == 4 * k
                M ^= cmask
                # Exact degree-1 matching validity at every vertex after flip
                assert all((M & a).bit_count() == 1 for a in inc)
                for cut in cuts:
                    assert sum((M >> ei) & 1 for ei in cut) == p - 2 * (t + 1)
    print("  PASSED: Disjoint simple 4k-cycle bridges verified for all p in {5,6}, k=2..12.")


# ============================================================
# GROUP 4: Independent all-11-graph census (vectorized pairwise XOR + line graph)
# ============================================================
def verify_group4():
    print("[Group 4] Independent all-11-graph census (pairwise XOR + line-graph connectivity)...")

    def dsu_find(parent, x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def examine_graph(n, edges, cuts, upper):
        assert len(edges) <= 128, "Pairwise census has two 64-bit mask banks"
        masks, _, linked = enum_pms_exact_cover(n, edges)
        m = len(masks)
        cut_masks = [sum(1 << ei for ei in c) for c in cuts]
        flux = []
        for pm in masks:
            if cut_masks:
                vals = {(pm & cm).bit_count() for cm in cut_masks}
                assert len(vals) == 1
                flux.append(vals.pop())
            else:
                flux.append(-1)

        if n == 24 and cuts:
            # Distinguish a direct crossing from a path using a cap flip.
            zero = [i for i, f in enumerate(flux) if f == 0]
            def move(i, j, size):
                diff = masks[i] ^ masks[j]
                return diff.bit_count() == size and is_single_cycle(diff, linked)
            exits = {i: [j for j in range(m) if flux[j] and move(i, j, 8)]
                     for i in zero}
            assert sorted(map(len, exits.values())) == [0]*4 + [3]*4
            assert all(exits[i] or any(exits[j] and move(i, j, 6) for j in zero)
                       for i in zero)

        # Split masks into two uint64 arrays for fast vectorized pairwise XOR + popcount
        MASK64 = (1 << 64) - 1
        lo = np.array([pm & MASK64 for pm in masks], dtype=np.uint64)
        hi = np.array([pm >> 64 for pm in masks], dtype=np.uint64)

        parents = {(L, cross): list(range(m))
                   for L in range(4, upper + 1, 2) for cross in (False, True)}
        forests = defaultdict(list)

        for i in range(1, m):
            xlo = np.bitwise_xor(lo[:i], lo[i])
            xhi = np.bitwise_xor(hi[:i], hi[i])
            # Vectorized popcount via 8-bit lookup
            c_lo = POP8[xlo.view(np.uint8)].reshape(i, 8).sum(axis=1)
            c_hi = POP8[xhi.view(np.uint8)].reshape(i, 8).sum(axis=1)
            sizes = c_lo + c_hi
            cand = np.flatnonzero(sizes <= upper)
            if cand.size == 0:
                continue
            fi = flux[i]
            mi = masks[i]
            for j in cand.tolist():
                sz = int(sizes[j])
                key = (sz, fi != flux[j])
                par = parents[key]
                ri, rj = dsu_find(par, i), dsu_find(par, j)
                if ri != rj and is_single_cycle(mi ^ masks[j], linked):
                    par[ri] = rj
                    forests[key].append((i, j))

        total = list(range(m))
        within = list(range(m))
        counts = Counter(flux)
        intra = {f: 0 for f, c in counts.items() if c == 1}
        first_cross = None
        profiles = {}
        c24_L10 = None
        for L in range(4, upper + 1, 2):
            for cross in (False, True):
                for a, b in forests[(L, cross)]:
                    total[dsu_find(total, a)] = dsu_find(total, b)
                    if cross:
                        first_cross = first_cross or L
                    else:
                        within[dsu_find(within, a)] = dsu_find(within, b)
            groups = defaultdict(set)
            for i, f in enumerate(flux):
                groups[f].add(dsu_find(within, i))
            for f in groups:
                if len(groups[f]) == 1:
                    intra.setdefault(f, L)
            profiles[L] = len({dsu_find(total, i) for i in range(m)})
            if n == 24 and cuts and L == 10:
                hist = defaultdict(Counter)
                for i, f in enumerate(flux):
                    hist[dsu_find(total, i)][f] += 1
                c24_L10 = list(hist.values())
        assert profiles[upper] == 1 and len(intra) == len(counts)
        L_conn = min(L for L, c in profiles.items() if c == 1)
        return m, L_conn, first_cross, profiles, counts, intra, c24_L10

    expected = {
        (5,2): [36, 36, 1],
        (5,3): [151, 61, 3, 3, 1],
        (5,4): [701, 91, 8, 8, 8, 3, 1],
        (5,5): [3376, 121, 4, 4, 4, 3, 3, 3, 1],
        (5,6): [16501, 151, 4, 4, 4, 3, 3, 3, 3, 3, 1],
        (6,2): [54, 48, 4, 4, 1],
        (6,3): [272, 110, 8, 8, 1],
        (6,4): [1782, 174, 12, 12, 4, 4, 1],
        (6,5): [12740, 248, 26, 26, 10, 10, 10, 4, 1],
    }
    exp_c6 = {5: {2: 36, 3: 61, 4: 91, 5: 121, 6: 151},
              6: {2: 48, 3: 110, 4: 174, 5: 248}}
    exp_f3_5 = {2: 10, 3: 25, 4: 75, 5: 250, 6: 875}
    exp_f2_6 = {2: 33, 3: 225, 4: 1665, 5: 12417}
    exp_f4_6 = {2: 12, 3: 30, 4: 84, 5: 258}

    for p, k in [(5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (6, 2), (6, 3), (6, 4), (6, 5)]:
        n, edges, cuts = build_nanotube(p, k)
        lim = max(12, 4 * k) if p == 6 else 4 * k
        m, L_conn, L_cross, prof, counts, intra, c24_L10 = examine_graph(n, edges, cuts, lim)
        row = expected[p,k]
        assert n == 2*p*k and m == row[0]
        assert set(counts) == set(intra) == set(range(p % 2, p+1, 2))
        assert prof == {4 + 2*i: value for i,value in enumerate(row)}
        assert L_conn == lim and L_cross == 4 * k
        assert prof[4] == m and prof[6] == exp_c6[p][k]
        assert intra[p] == 0 and counts[p] == 1
        if p == 5:
            assert counts[1] == 5 ** k and counts[3] == exp_f3_5[k]
            assert intra[1] == 8 and intra[3] == (8 if k < 4 else 14)
        else:
            assert counts[0] == 2 ** (k + 1) and counts[2] == exp_f2_6[k] and counts[4] == exp_f4_6[k]
            assert intra[0] == 12 and intra[2] == 12 and intra[4] == (8 if k < 5 else 18)
            if k == 2:
                assert sorted(sum(c.values()) for c in c24_L10) == [1, 1, 1, 51]
                assert c24_L10.count(Counter({2: 1})) == 3
                assert Counter({0: 8, 2: 30, 4: 12, 6: 1}) in c24_L10
            if k == 5:
                assert prof == {4: 12740, 6: 248, 8: 26, 10: 26, 12: 10, 14: 10, 16: 10, 18: 4, 20: 1}
        print(f"  Verified G_{{{p},{k}}} (|V|={n}): |PM|={m}, L_conn={L_conn}, c(6)={prof[6]}")

    # Benchmarks: C_28(T_d) and C_60(I_h)
    m28, L28, _, prof28, _, _, _ = examine_graph(*build_C28_Td(), 12)
    assert m28 == 75 and L28 == 12 and prof28 == {4: 75, 6: 51, 8: 4, 10: 4, 12: 1}
    print(f"  Verified C_28(T_d): |PM|={m28}, L_conn={L28}, profile={prof28}")

    m60, L60, _, prof60, _, _, _ = examine_graph(*build_C60_Ih(), 12)
    assert m60 == 12500 and L60 == 12 and prof60 == {4: 12500, 6: 583, 8: 583, 10: 583, 12: 1}
    print(f"  Verified C_60(I_h): |PM|={m60}, L_conn={L60}, profile={prof60}")
    print("  PASSED: All 11 graphs, full profiles, and G_{6,2}/G_{6,5} diagnostics verified.")


# ============================================================
# GROUP 5: Finite Dijkstra barrier certificates, bridges, witness & counterexample
# ============================================================
def verify_group5():
    print("[Group 5] Finite Dijkstra barrier certificates, bridges, G_{6,2} witness & counterexample...")

    def catalogue(p, q):
        caps = {}
        layers = defaultdict(list)
        for subset in combinations(range(p), q // 2):
            h = sum(1 << i for i in subset)
            s = h | sum(1 << ((i - 1) % p) for i in subset)
            if s.bit_count() == q:
                assert s not in caps
                caps[s] = h
        for subset in combinations(range(p), q):
            a = sum(1 << i for i in subset)
            for steps in product((0, 1), repeat=q):
                b, h = 0, 0
                for i, d in zip(subset, steps):
                    b |= 1 << ((i - d) % p)
                    h |= 1 << (2 * i + 1 - d)
                if b.bit_count() == q:
                    layers[a].append((b, h))
        return caps, layers

    # 5a. Dijkstra certificates for (5,2), (6,2), (6,4)
    expected_cert = {(5, 2): (200, 2450, 14), (6, 2): (450, 5832, 18), (6, 4): (450, 22050, 12)}
    for (p, q), (exp_states, exp_arcs, exp_best) in expected_cert.items():
        caps, layers = catalogue(p, q)
        starts, ends, edges = {}, {}, defaultdict(list)
        for a, b in product(caps, repeat=2):
            h = caps[a] ^ caps[b]
            starts[(a, b, h & 1)] = h.bit_count() + (a ^ b).bit_count()
            ends[(a, b, 1 ^ (h & 1))] = h.bit_count()
        for a, b, bit in product(layers, layers, range(2)):
            for (c, x), (d, y) in product(layers[a], layers[b]):
                target = (c, d, bit ^ ((x ^ y) & 1))
                edges[(a, b, bit)].append((target, (x ^ y).bit_count() + (c ^ d).bit_count()))
        dist = dict(starts)
        heap = [(cost, s) for s, cost in starts.items()]
        heapify(heap)
        while heap:
            val, u = heappop(heap)
            if val != dist[u]:
                continue
            for v, cost in edges[u]:
                if v not in dist or dist[v] > val + cost:
                    dist[v] = val + cost
                    heappush(heap, (dist[v], v))
        assert set(dist) == set(edges)
        assert len(dist) == exp_states and sum(map(len, edges.values())) == exp_arcs
        assert all(dist[u] <= cost for u, cost in starts.items())
        assert all(dist[v] <= dist[u] + w for u in edges for v, w in edges[u])
        best = min(dist[u] + w for u, w in ends.items())
        assert best == exp_best
        print(f"  Certificate (p={p}, q={q}): states={len(dist)}, arcs={exp_arcs}, min_odd_cost={best}")

        # 5b. Type O-E bridge verification
        s, m = 2 * p // q, 2 * p // q - 2
        for n_rings in (m, m + 1, m + 5):
            for offset in range(p):
                def build_path(progress):
                    rows = [[(offset + j * s + d) % p for j in range(q // 2) for d in (-progress(t), 1)]
                            for t in range(n_rings + 1)]
                    masks = [sum(1 << x for x in row) for row in rows]
                    assert all(len(set(row)) == q for row in rows)
                    horiz = []
                    for t, (row, nxt) in enumerate(zip(rows, rows[1:])):
                        h = sum(1 << (2 * i + 1 - ((i - j) % p)) for i, j in zip(row, nxt))
                        assert (masks[t + 1], h) in layers[masks[t]]
                        horiz.append(h)
                    return masks, [caps[masks[0]], *horiz, caps[masks[-1]]]

                a_m, a_h = build_path(lambda t: min(t, m))
                b_m, b_h = build_path(lambda t: m)
                assert a_m[m:] == b_m[m:] and a_h[m + 1:] == b_h[m + 1:]
                diff = [i ^ j for i, j in zip(a_h, b_h)]
                assert sum(d & 1 for d in diff) % 2 == 1
                assert (sum(d.bit_count() for d in diff) +
                        sum((i ^ j).bit_count() for i, j in zip(a_m, b_m))) == 4 * p - 3 * q

    # 5c. G_{6,2} (C_24) 54-matching witness check
    p = 6
    caps_all, rings_all = defaultdict(list), defaultdict(list)
    full = (1 << p) - 1
    for m_bits in range(1 << p):
        shifted = (m_bits >> 1) | ((m_bits & 1) << (p - 1))
        if m_bits & shifted == 0:
            caps_all[m_bits | shifted].append(m_bits)
    for q in (0, 2, 4, 6):
        if q == 6:
            rings_all[full] = [(full, 0x555), (full, 0xAAA)]
        else:
            for a, opts in catalogue(p, q)[1].items():
                rings_all[a].extend(opts)
    all_c24 = [(x, a, h, b, y) for a in caps_all for b, h in rings_all[a] if b in caps_all
               for x in caps_all[a] for y in caps_all[b]]
    assert len(set(all_c24)) == len(all_c24) == 54
    witness = (0b010010, 0b011011, 0b001001001001, 0b110110, 0b100100)
    assert witness in all_c24
    hist = Counter(sum((v ^ w).bit_count() for v, w in zip(witness, other)) for other in all_c24)
    assert hist == {0: 1, 12: 12, 14: 8, 16: 9, 18: 16, 20: 4, 24: 4}
    print(f"  G_{{6,2}} witness distance histogram: {sorted(hist.items())}")

    # 5d. 52-vertex single-sector (Phi=2) counterexample to unconditional lower bound
    # Base belt: p=6, k=3 (3 cuts, 2 belt rings = 24 belt vertices + 12 port vertices)
    # Replace each cap 6-cycle by a 12-cycle (6 ports + 6 white subdividers) + 2 interior vertices
    # (one joined to W0,W1,W2 and one to W3,W4,W5) -> 36 + 12 + 4 = 52 vertices.
    n_base, base_edges, base_cuts = build_nanotube(6, 3)
    # Remove the 6 top cap edges (indices 0..5) and 6 bottom cap edges (last 6 edges)
    # Top ports are 0..5; bottom ports are 30..35.
    top_ports = list(range(6))
    bot_ports = list(range(30, 36))
    cap_edge_set = ({(min(i, (i + 1) % 6), max(i, (i + 1) % 6)) for i in range(6)} |
                    {(min(30 + i, 30 + (i + 1) % 6), max(30 + i, 30 + (i + 1) % 6)) for i in range(6)})
    ce_edges = [e for e in base_edges if (min(e[0], e[1]), max(e[0], e[1])) not in cap_edge_set]
    # Re-index cuts
    ce_eidx = {(min(u, v), max(u, v)): ei for ei, (u, v) in enumerate(ce_edges)}
    ce_cuts = [[ce_eidx[(min(base_edges[ei][0], base_edges[ei][1]),
                         max(base_edges[ei][0], base_edges[ei][1]))] for ei in c] for c in base_cuts]
    # Add 6 white + 2 black vertices for top cap (36..43) and bottom cap (44..51)
    face_cycles = []
    for side, ports, w_base, b_base in [(0, top_ports, 36, 42), (1, bot_ports, 44, 50)]:
        for i in range(6):
            w = w_base + i
            ce_edges.append((ports[(i - 1) % 6], w))
            ce_edges.append((w, ports[i]))
            ce_edges.append((w, b_base + i // 3))
        # Each cap contains four squares and one octagon.
        for b_off, w_start in [(0, 0), (1, 3)]:
            b_v = b_base + b_off
            face_cycles.append([b_v, w_base + w_start, ports[w_start], w_base + w_start + 1])
            face_cycles.append([b_v, w_base + w_start + 1, ports[w_start + 1], w_base + w_start + 2])
        face_cycles.append([b_base + 0, w_base + 2, ports[2], w_base + 3,
                            b_base + 1, w_base + 5, ports[5], w_base + 0])
        # Six hexagons at each cap-belt interface.
        for i in range(6):
            im = (i - 1) % 6
            if side == 0:
                face_cycles.append([ports[im], w_base + i, ports[i], 6 + 2 * i, 6 + 2 * im + 1, 6 + 2 * im])
            else:
                face_cycles.append([ports[im], w_base + i, ports[i], 18 + 2 * i + 1, 18 + 2 * i, 18 + 2 * im + 1])
    # Middle belt hexagons (between ring 0 and ring 1)
    for i in range(6):
        ip = (i + 1) % 6
        face_cycles.append([6 + 2 * i + 1, 6 + 2 * ip, 6 + 2 * ip + 1, 18 + 2 * ip, 18 + 2 * i + 1, 18 + 2 * i])

    assert len(ce_edges) == 78  # 52 * 3 / 2
    ce_eidx = {(min(u, v), max(u, v)): ei for ei, (u, v) in enumerate(ce_edges)}
    ce_masks, _, _ = enum_pms_exact_cover(52, ce_edges)
    assert len(ce_masks) == 19161
    # Check all 19,161 PMs have Phi = 2 across all 3 cuts
    ce_cut_masks = [sum(1 << ei for ei in c) for c in ce_cuts]
    for pm in ce_masks:
        for cm in ce_cut_masks:
            assert (pm & cm).bit_count() == 2
    # Check connectivity using ONLY the facial flips of length <= 8
    assert Counter(map(len, face_cycles)) == {4: 8, 6: 18, 8: 2}
    assert all(len(set(fc)) == len(fc) for fc in face_cycles)
    face_masks = []
    for fc in face_cycles:
        fm = 0
        for j in range(len(fc)):
            u, v = fc[j], fc[(j + 1) % len(fc)]
            fm |= 1 << ce_eidx[(min(u, v), max(u, v))]
        face_masks.append(fm)
    assert all(sum((fm >> ei) & 1 for fm in face_masks) == 2 for ei in range(78))
    unseen = set(ce_masks)
    stack = [unseen.pop()]
    while stack:
        cur = stack.pop()
        for fm in face_masks:
            nxt = cur ^ fm
            if nxt in unseen:
                unseen.remove(nxt)
                stack.append(nxt)
    assert not unseen, "52-vertex single-sector counterexample not connected at L<=8!"
    print("  Verified 52-vertex single-sector counterexample: 19,161 PMs, Phi=2 only, connected at L<=8.")
    print("  PASSED: All Group 5 finite certificates, bridges, witness & counterexample verified.")


def verify_group6():
    """Rebuild the prefix induction and transfer quotients from cycle edge subsets."""
    print("[Group 6] Prefix trees, local moves, end caps and transfer quotients...")

    def choices(n, size):
        for idx in combinations(range(n), size):
            covered = {j for i in idx for j in (i, (i+1) % n)}
            if len(covered) == 2*size:
                yield covered, sum(1 << i for i in idx)

    def bits(xs):
        return sum(1 << x for x in xs)

    def distance(a, b):
        assert len(a) == len(b)
        return sum((x^y).bit_count() for x,y in zip(a,b))

    def connected(rows, bound):
        unseen = set(rows)
        assert len(unseen) == len(rows) > 0
        stack = [unseen.pop()]
        while stack:
            x = stack.pop()
            targets = [y for y in unseen if distance(x,y) <= bound]
            unseen.difference_update(targets)
            stack.extend(targets)
        assert not unseen

    systems = {
        (5,2): ((2,1), (1,3)),
        (6,2): ((2,1,0), (1,2,1), (0,2,2)),
        (6,4): ((2,2,1), (2,4,2), (2,4,3)),
    }
    for p,q,d,bound,total in [(5,2,1,14,50), (5,4,0,8,25),
                                (6,2,2,18,210), (6,4,1,12,417)]:
        # Use physical edge order v0,w0,v1,w1,... rather than Lean's two banks.
        cap = {bits(covered): h for covered,h in choices(p,q//2)}
        opt = defaultdict(list)
        for covered,h in choices(2*p,q):
            a = bits(i//2 for i in covered if not i%2)
            b = bits(i//2 for i in covered if i%2)
            opt[a].append((b,h))

        def cls(a):
            if (p,q) == (5,4):
                return 1
            i,j = [t for t in range(p) if ((a>>t)&1) == (q==2)]
            return min(j-i, p+i-j)

        def rank(h):
            return bits(i for i in range(p) if (h>>((2*i-1)%(2*p)))&1)

        for a, moves in opt.items():
            if (p,q) in systems:
                target_row = systems[p,q][cls(a)-1]
                hist = Counter(cls(b) for b,_ in moves)
                assert tuple(hist[i+1] for i in range(len(target_row))) == target_row
                assert (a in cap) == (cls(a) == 1 or (p==6 and q==4 and cls(a)==3))
            else:
                assert len(moves) == 5 and a in cap
            idle, = [h for b,h in moves if b==a]
            for b,h in moves:
                if h != idle:
                    assert any(f==b and rank(j)<rank(h)
                               and ((p,q) not in systems or (i^j^h) >> (2*p-1)==0)
                               and distance((idle,a,h),(i,c,j))<=6
                               for c,i in moves for f,j in opt[c])
        for e,ce in cap.items():
            # Least cap mask in the incoming-edge convention.
            def incoming(mask):
                return ((mask<<1) % (1<<p)) | (mask>>(p-1))
            if incoming(ce) == min(map(incoming,cap.values())):
                continue
            assert any(b==e and f in cap and incoming(cap[f])<incoming(ce)
                       and distance((i,b,ce),(j,f,cap[f]))<=8
                       for a in opt for (b,i),(f,j) in product(opt[a],repeat=2))
        pre = [(h,a) for a,h in cap.items()]
        for n in range(1,d+2):
            if n == d+1:
                assert {r[-1] for r in pre} == set(opt)
            pre = [r+(i,b) for r in pre for b,i in opt[r[-1]]]
            if n == 1 and bound != 12:
                assert all(a[0]==b[0] or distance(a,b)>=8 for a,b in product(pre,repeat=2))
            if q == 2 or n <= d:
                connected([r+(cap[r[-1]],) for r in pre if r[-1] in cap],
                          8 if q==2 else 12)
        assert len(pre) == total
        for a in opt:
            connected([r for r in pre if r[-1]==a],bound)
        print(f"  p={p}, q={q}, d={d}, {len(pre)} prefixes, {len(opt)} terminal fibres")
        if (p,q) in systems:
            m = 2*p//q-2
            depth = max(m,2)
            def seam(row):
                cap_bit = row[0] >> (p-1)
                return (cap_bit + sum(h >> (2*p-1) for h in row[2::2])) % 2
            pre = [(h,a) for a,h in cap.items()]
            for n in range(1,depth+2):
                pre = [r+(h,b) for r in pre for b,h in opt[r[-1]]]
                if m <= n <= depth:
                    even, odd = ([r+(cap[r[-1]],) for r in pre if r[-1] in cap and
                                  seam(r) ^ (cap[r[-1]] >> (p-1)) == s] for s in (0,1))
                    connected(even,8)
                    if n==m:
                        assert len(odd)==m+2
                        assert all(distance(x,y)>8 for x,y in combinations(odd,2))
                        assert all(any(x[-2:]==y[-2:] and distance(x,y)==bound
                                       for y in even) for x in odd)
                    else:
                        connected(odd,8)
                if n>=depth:
                    groups = defaultdict(list)
                    for r in pre:
                        groups[r[-1],seam(r)].append(r)
                    assert len(groups)==2*len(opt)
                    if n>depth:
                        for rows in groups.values():
                            connected(rows,8)
            assert len(pre)=={(5,2):625,(6,2):2766,(6,4):3105}[p,q]
            print(f"    Signed fibres at depth {depth+1} cover {len(pre)} prefixes.")
    print("  PASSED: All local induction and quotient checks.")


if __name__ == "__main__":
    verify_group1()
    verify_group2()
    verify_group3()
    verify_group4()
    verify_group5()
    verify_group6()
    print("\n[ALL 6 VERIFICATION GROUPS PASSED]")
