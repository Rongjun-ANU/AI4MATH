#!/usr/bin/env python3
r"""
verify_snark_sum_free_rank_bounds.py

Zero-dependency standalone Python 3 independent verifier for:
  "Bounded and Unbounded Homological Sum-Free Obstructions on Snarks:
   Four-Pole Saturation, Exact Blanuša Plateaux, Goldberg Linear Divergence,
   and Orthogonality with Oddness and Resistance"
  Authors: Gemini 4 Neon, GPT 6.3 Astra and Igniz

Refuses -O (optimized mode) and enforces every verification via runtime check().
Independently verifies:
  [Check 1] Exact minimum-rank quotient solver (starting at r = 1, rejecting
            forbidden zero on 3-edge-colorable K_4) with full image-size
            distributions on all 15 snarks (P_10, J_3, J_5, B^1_2..B^1_5,
            B^2_2..B^2_5, Loupekine_1, Loupekine_2, Goldberg G_3, TG_3)
            and both 4-poles F_{B^1}, F_{B^2}.
  [Check 2] Explicit local maps Phi_{B^1} (rank 5, |I|=9) and Phi_{B^2} (rank 6,
            |I|=17): inclusion-maximality, aperiodicity, global validity on
            B^1_2..B^1_5 and B^2_2..B^2_4, and strict containment on the 24-PM
            (p,q)-closure (image sizes 5 and 9).
  [Check 3] Reflected-block pullback (rho = (0 2)(3 4)(5 7)): all 20 block
            replacement positions and 5,952 individual 2-factor lifts across
            B^1_k and B^2_k for k = 2, 3, 4, 5.
  [Check 4] Goldberg G_k reachable odd nonzero-word products (odd k >= 5):
            22 local PMs (21 transitions), nnz(M_0)=24, nnz(M_1)=32, 10 reachable
            odd nonzero-word products (0 zero-trace) verified by both length-5 +
            2-letter closure and full 32-word single-letter closure (and verifying
            that 9 of 100 pairwise products leave the 10-element set).
  [Check 5] 18m-vertex ring construction R_2 (m = 2, n = 36): simple cubic,
            girth 5, and Phi_{B^1} sum-free image of size 9 in F_2^5.
"""

import sys
from collections import Counter, deque


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


if not __debug__:
    raise RuntimeError("Refusing to run under optimized Python (-O); run without -O.")


# ----------------------------------------------------------------------------
# Graph constructors (Paper I / submitted numbering)
# ----------------------------------------------------------------------------
def petersen_edges():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
        edges.append((i, i + 5))
    return edges


def block_B_edges():
    P = petersen_edges()
    b_idx = {}
    cur = 0
    for v in range(10):
        if v in (0, 1):
            b_idx[v] = -1
        else:
            b_idx[v] = cur
            cur += 1
    return [(b_idx[u], b_idx[v]) for (u, v) in P if b_idx[u] != -1 and b_idx[v] != -1]


def build_K4():
    return "K_4", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def build_flower(k):
    edges = []
    for i in range(k):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        edges.extend([(a, b), (a, c), (a, d)])
        nxt = (i + 1) % k
        nb, nc, nd = 4 * nxt + 1, 4 * nxt + 2, 4 * nxt + 3
        edges.append((b, nb))
        if i < k - 1:
            edges.extend([(c, nc), (d, nd)])
        else:
            edges.extend([(c, nd), (d, nc)])
    return f"J_{k}", 4 * k, edges


def build_gen_blanusa(k, type1=True):
    P = petersen_edges()
    B = block_B_edges()
    e1 = (0, 1)
    e2 = (7, 9) if type1 else (2, 3)
    edges = []
    lbl_map = {}
    ai = 0
    for e in P:
        if e in (e1, (e1[1], e1[0]), e2, (e2[1], e2[0])):
            continue
        lbl_map[f"A{ai}"] = len(edges)
        edges.append(e)
        ai += 1
    for j in range(k - 1):
        off = 10 + 8 * j
        for bi, (u, v) in enumerate(B):
            if j == k - 2:
                lbl_map[f"B_{bi}"] = len(edges)
            edges.append((off + u, off + v))
    lbl_map["L0_a"] = len(edges)
    edges.append((e1[0], 10 + 2))
    lbl_map["L0_b"] = len(edges)
    edges.append((e1[1], 10 + 3))
    for j in range(k - 2):
        off = 10 + 8 * j
        nxt = 10 + 8 * (j + 1)
        if j == k - 3:
            lbl_map["M_a"] = len(edges)
        edges.append((off + 0, nxt + 2))
        if j == k - 3:
            lbl_map["M_b"] = len(edges)
        edges.append((off + 4, nxt + 3))
    if k == 2:
        lbl_map["M_a"] = lbl_map["L0_a"]
        lbl_map["M_b"] = lbl_map["L0_b"]
    last = 10 + 8 * (k - 2)
    lbl_map["R_a"] = len(edges)
    edges.append((last + 0, e2[0]))
    lbl_map["R_b"] = len(edges)
    edges.append((last + 4, e2[1]))
    name = f"{'B^1_' if type1 else 'B^2_'}{k}"
    return name, 10 + 8 * (k - 1), edges, lbl_map


def build_loupekine(type2=False):
    P = petersen_edges()
    idx = {v: (-1 if v <= 2 else v - 3) for v in range(10)}
    B = [(idx[u], idx[v]) for (u, v) in P if idx[u] != -1 and idx[v] != -1]
    edges = []
    center = 21
    for t in range(3):
        off = 7 * t
        for u, v in B:
            edges.append((off + u, off + v))
        edges.append((center, off + 3))
        nxt = 7 * ((t + 1) % 3)
        if type2 and t == 2:
            edges.append((off + 0, nxt + 2))
            edges.append((off + 4, nxt + 1))
        else:
            edges.append((off + 0, nxt + 1))
            edges.append((off + 4, nxt + 2))
    return ("Loupekine_2" if type2 else "Loupekine_1"), 22, edges


def build_goldberg(k, twisted=False):
    inter = [(0, 1), (2, 3), (2, 4), (3, 5), (4, 1), (4, 7), (1, 5), (5, 6), (6, 7)]
    edges = []
    for i in range(k):
        for u, v in inter:
            edges.append((8 * i + u, 8 * i + v))
        nxt = (i + 1) % k
        if twisted and i == k - 1:
            edges.append((8 * i + 7, 8 * nxt + 2))
            edges.append((8 * i + 3, 8 * nxt + 6))
            edges.append((8 * i + 0, 8 * nxt + 0))
        else:
            edges.append((8 * i + 7, 8 * nxt + 6))
            edges.append((8 * i + 3, 8 * nxt + 2))
            edges.append((8 * i + 0, 8 * nxt + 0))
    return f"{'TG_' if twisted else 'G_'}{k}", 8 * k, edges


def build_4pole(type1=True):
    P = petersen_edges()
    B = block_B_edges()
    e1 = (0, 1)
    e2 = (7, 9) if type1 else (2, 3)
    edges = []
    lbl_idx = {}
    ai = 0
    for e in P:
        if e in (e1, (e1[1], e1[0]), e2, (e2[1], e2[0])):
            continue
        lbl_idx[f"A{ai}"] = len(edges)
        edges.append(e)
        ai += 1
    for bi, (u, v) in enumerate(B):
        lbl_idx[f"B_{bi}"] = len(edges)
        edges.append((10 + u, 10 + v))
    lbl_idx["R_a"] = len(edges)
    edges.append((10 + 0, e2[0]))
    lbl_idx["R_b"] = len(edges)
    edges.append((10 + 4, e2[1]))
    lbl_idx["L0_a"] = 25
    lbl_idx["L0_b"] = 26
    lbl_idx["M_a"] = 27
    lbl_idx["M_b"] = 28
    return edges, lbl_idx


def enumerate_global_pms(n, edges):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    pms = []
    used = [False] * n

    def bt(start, mask):
        u = start
        while u < n and used[u]:
            u += 1
        if u == n:
            pms.append(mask)
            return
        used[u] = True
        for v, eidx in adj[u]:
            if not used[v]:
                used[v] = True
                bt(u + 1, mask | (1 << eidx))
                used[v] = False
        used[u] = False

    bt(0, 0)
    return pms


def enumerate_local_4pole_f2s(int_edges):
    adj = [[] for _ in range(18)]
    for i, (u, v) in enumerate(int_edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    bverts = [0, 1, 12, 13]
    full29 = (1 << 29) - 1
    f2s = []
    counts = []
    for bm in range(16):
        if bin(bm).count("1") % 2 != 0:
            continue
        used = [False] * 18
        base = 0
        for bi in range(4):
            if (bm >> bi) & 1:
                used[bverts[bi]] = True
                base |= 1 << (25 + bi)
        before = len(f2s)

        def bt(start, pm):
            u = start
            while u < 18 and used[u]:
                u += 1
            if u == 18:
                f2s.append(full29 ^ pm)
                return
            used[u] = True
            for v, eidx in adj[u]:
                if not used[v]:
                    used[v] = True
                    bt(u + 1, pm | (1 << eidx))
                    used[v] = False
            used[u] = False

        bt(0, base)
        counts.append(len(f2s) - before)
    return f2s, counts


# ----------------------------------------------------------------------------
# Independent exact minimum-rank solver (column-assignment, starting at r = 1)
# ----------------------------------------------------------------------------
def solve_exact_rsf(f2s):
    rref = []
    pivs = []
    for v in f2s:
        x = v
        for p, rv in zip(pivs, rref):
            if (x >> p) & 1:
                x ^= rv
        if x:
            p = x.bit_length() - 1
            for i in range(len(rref)):
                if (rref[i] >> p) & 1:
                    rref[i] ^= x
            pivs.append(p)
            rref.append(x)
    D = len(pivs)
    coords = []
    for v in f2s:
        c = 0
        for i, p in enumerate(pivs):
            if (v >> p) & 1:
                c |= 1 << i
        coords.append(c)

    N = 1 << D
    is_forb = bytearray(N)
    pairs = set()
    for i in range(len(coords)):
        ci = coords[i]
        for j in range(i, len(coords)):
            pairs.add(ci ^ coords[j])
    for px in pairs:
        for c in coords:
            is_forb[px ^ c] = 1

    if is_forb[0]:
        return D, len(f2s), 0, None, 0, {}

    avail = sum(1 for v in range(1, N) if not is_forb[v])

    for r in range(1, D + 1):
        total = 0
        dist = Counter()
        kernel = [0]
        col_img = [0] * D
        rep_vec = [0]

        def bt(col, rank):
            nonlocal total
            if col == D:
                if rank == r:
                    total += 1
                    imgs = set()
                    for c in coords:
                        y = 0
                        m = c
                        while m:
                            lb = m & -m
                            y ^= col_img[lb.bit_length() - 1]
                            m ^= lb
                        imgs.add(y)
                    dist[len(imgs)] += 1
                return
            rem = D - col
            if rank < r:
                col_img[col] = 1 << rank
                old_len = len(rep_vec)
                bit_c = 1 << col
                rep_vec.extend(v | bit_c for v in rep_vec[:old_len])
                bt(col + 1, rank + 1)
                del rep_vec[old_len:]
            if rem - 1 >= r - rank:
                ksz = len(kernel)
                bit_c = 1 << col
                for val in range(1 << rank):
                    v_new = bit_c ^ rep_vec[val]
                    ok = True
                    for k in kernel:
                        if is_forb[v_new ^ k]:
                            ok = False
                            break
                    if not ok:
                        continue
                    col_img[col] = val
                    kernel.extend(v_new ^ k for k in kernel[:ksz])
                    bt(col + 1, rank)
                    del kernel[ksz:]

        bt(0, 0)
        if total > 0:
            return D, len(f2s), avail, r, total, dict(sorted(dist.items()))
    raise RuntimeError("No quotient found")


# ============================================================================
# [Check 1] Independent exact minimum-rank census (r >= 1, rejecting 0)
# ============================================================================
def check_1_exact_census():
    # Verify 3-edge-colorable K_4 has no finite sum-free quotient (0 forbidden)
    _, n4, e4 = build_K4()
    f4 = [((1 << len(e4)) - 1) ^ pm for pm in enumerate_global_pms(n4, e4)]
    _, _, _, r4, _, _ = solve_exact_rsf(f4)
    check(r4 is None, "K_4 should have no finite r_sf")

    cases = [
        ("P_10", 10, petersen_edges(), 5, 6, 15, 1, 1, {1: 1}),
        (*build_flower(3), 6, 8, 9, 4, 6, {5: 6}),
        (*build_flower(5), 10, 32, 0, 10, 1, {32: 1}),
        (*build_gen_blanusa(2, True)[:3], 9, 20, 59, 4, 2, {5: 2}),
        (*build_gen_blanusa(3, True)[:3], 13, 56, 1671, 5, 8, {9: 8}),
        (*build_gen_blanusa(4, True)[:3], 17, 176, 43279, 5, 24, {9: 24}),
        (*build_gen_blanusa(5, True)[:3], 21, 576, 840991, 5, 64, {9: 64}),
        (*build_gen_blanusa(2, False)[:3], 9, 19, 68, 5, 4, {9: 4}),
        (*build_gen_blanusa(3, False)[:3], 13, 57, 1952, 6, 16, {17: 16}),
        (*build_gen_blanusa(4, False)[:3], 17, 177, 45120, 6, 18, {17: 18}),
        (*build_gen_blanusa(5, False)[:3], 21, 581, 897120, 6, 24, {17: 24}),
        (*build_loupekine(False), 11, 36, 112, 9, 188, {32: 12, 33: 45, 34: 60, 35: 39, 36: 32}),
        (*build_loupekine(True), 11, 36, 70, 9, 24, {33: 4, 35: 12, 36: 8}),
        (*build_goldberg(3, False), 12, 52, 148, 10, 166, {46: 3, 49: 21, 50: 24, 51: 30, 52: 88}),
        (*build_goldberg(3, True), 12, 50, 242, 10, 398, {44: 3, 47: 4, 48: 57, 49: 18, 50: 316}),
    ]
    for name, n, edges, exp_D, exp_pm, exp_av, exp_r, exp_k, exp_dist in cases:
        pms = enumerate_global_pms(n, edges)
        full = (1 << len(edges)) - 1
        f2s = [full ^ pm for pm in pms]
        D, nf, av, r, kcnt, dist = solve_exact_rsf(f2s)
        check((D, nf, av, r, kcnt, dist) == (exp_D, exp_pm, exp_av, exp_r, exp_k, exp_dist),
              f"{name} mismatch: got {(D, nf, av, r, kcnt, dist)}")

    # Also independently verify both 4-poles F_{B^1} and F_{B^2}
    for type1, exp_sc, exp_av, exp_r, exp_k, exp_dist in [
        (True,  [8, 4, 4, 4, 4, 4, 6, 4], 221, 5, 4, {9: 4}),
        (False, [8, 4, 4, 4, 4, 4, 7, 3], 205, 6, 6, {17: 6}),
    ]:
        F_edges, _ = build_4pole(type1)
        f2s, sc = enumerate_local_4pole_f2s(F_edges)
        check(sc == exp_sc, f"4-pole state counts mismatch: {sc}")
        D, nf, av, r, kcnt, dist = solve_exact_rsf(f2s)
        check((D, nf, av, r, kcnt, dist) == (11, 38, exp_av, exp_r, exp_k, exp_dist),
              f"4-pole mismatch: got {(D, nf, av, r, kcnt, dist)}")

    print(f"[Check 1] PASS: Independent exact solver (from r=1, rejecting K_4) verified {len(cases)} snarks + both 4-poles with full image-size distributions.")


# ============================================================================
# [Check 2] Explicit local maps, maximality, global validity & (p,q)-closure
# ============================================================================
def check_2_four_pole_maps():
    phi_B1 = [
        ["M_b", "B_9", "R_b", "B_8"],
        ["M_b", "M_a"],
        ["M_b", "R_b", "B_7"],
        ["R_b", "A12", "A10", "A8"],
        ["A9"],
    ]
    phi_B2 = [
        ["M_b", "B_9", "R_b", "B_8"],
        ["A12", "R_b", "L0_b"],
        ["M_b", "M_a"],
        ["A12", "A11", "R_b", "A8"],
        ["M_b", "R_b", "B_7"],
        ["A12", "R_b", "A10"],
    ]

    def eval_map(f2, funcs, lbl_idx):
        code = 0
        for fi, flist in enumerate(funcs):
            bit = 0
            for lbl in flist:
                bit ^= (f2 >> lbl_idx[lbl]) & 1
            code |= bit << fi
        return code

    for type1, name, funcs, exp_loc, exp_pq, k_range in [
        (True,  "F_{B^1}", phi_B1,  9, 5, (2, 3, 4, 5)),
        (False, "F_{B^2}", phi_B2, 17, 9, (2, 3, 4)),
    ]:
        r = len(funcs)
        F_edges, lbl_idx = build_4pole(type1)
        f2s, _ = enumerate_local_4pole_f2s(F_edges)
        img = {eval_map(f2, funcs, lbl_idx) for f2 in f2s}
        check(0 not in img and all((x ^ y) not in img for x in img for y in img), f"{name} not sum-free")
        check(len(img) == exp_loc, f"{name} local image size mismatch")
        # Inclusion-maximality & aperiodicity (odd cardinality)
        cover = img | {x ^ y for x in img for y in img}
        check(len(cover) == (1 << r) and (len(img) % 2 == 1), f"{name} not maximal aperiodic")

        # Global validity along generalized Blanuša family
        for k in k_range:
            _, n, edges, g_lbl = build_gen_blanusa(k, type1)
            full = (1 << len(edges)) - 1
            g_img = {eval_map(full ^ pm, funcs, g_lbl) for pm in enumerate_global_pms(n, edges)}
            check(g_img.issubset(img), f"{name} global image not contained in local image at k={k}")

        # (p, q)-closure strict containment test (20 vertices, 24 PMs)
        pq_edges = list(F_edges) + [(0, 18), (1, 18), (12, 19), (13, 19), (18, 19)]
        pq_pms = enumerate_global_pms(20, pq_edges)
        check(len(pq_pms) == 24, f"{name} (p,q)-closure PM count != 24")
        full30 = (1 << 30) - 1
        pq_img = {eval_map(full30 ^ pm, funcs, lbl_idx) for pm in pq_pms}
        check(len(pq_img) == exp_pq and pq_img.issubset(img), f"{name} (p,q)-closure image size mismatch")

    print("[Check 2] PASS: Both local maps verified (inclusion-maximal, aperiodic, globally valid, strict containment 5 & 9 on 24-PM (p,q)-closure).")


# ============================================================================
# [Check 3] Reflected-block pullback: 20 positions, 5,952 individual lifts
# ============================================================================
def check_3_reflected_block_pullback():
    B = block_B_edges()
    rho = [2, 1, 0, 4, 3, 7, 6, 5]  # (0 2)(3 4)(5 7)
    check((rho[2], rho[3], rho[0], rho[4]) == (0, 4, 2, 3), "rho port swap failed")
    b_map = {tuple(sorted(e)): i for i, e in enumerate(B)}
    edge_rho = [b_map[tuple(sorted((rho[u], rho[v])))] for (u, v) in B]

    def left_link(kk, pos):
        base = 13 + 10 * (kk - 1)
        return (base, base + 1) if pos == 0 else (base + 2 + 2 * (pos - 1), base + 3 + 2 * (pos - 1))

    def right_link(kk, pos):
        base = 13 + 10 * (kk - 1)
        return (base + 2 * (kk - 1), base + 2 * (kk - 1) + 1) if pos == kk - 2 else (base + 2 + 2 * pos, base + 3 + 2 * pos)

    positions = 0
    lifts = 0
    for type1 in (True, False):
        for k in (2, 3, 4, 5):
            _, n_old, e_old, _ = build_gen_blanusa(k, type1)
            _, n_new, e_new, _ = build_gen_blanusa(k + 2, type1)
            m_old, m_new = len(e_old), len(e_new)
            pms_old = enumerate_global_pms(n_old, e_old)
            full_old = (1 << m_old) - 1

            old_stars = [[] for _ in range(n_old)]
            for idx, (u, v) in enumerate(e_old):
                old_stars[u].append(idx)
                old_stars[v].append(idx)
            old_star_set = {tuple(sorted(st)) for st in old_stars}

            for pos in range(k - 1):
                positions += 1
                src = [-1] * m_new
                for i in range(13):
                    src[i] = i
                for j in range(pos):
                    for i in range(10):
                        src[13 + 10 * j + i] = 13 + 10 * j + i
                for j in range(pos + 1, k - 1):
                    for i in range(10):
                        src[13 + 10 * (j + 2) + i] = 13 + 10 * j + i
                for i in range(10):
                    src[13 + 10 * pos + i] = 13 + 10 * pos + i
                    src[13 + 10 * (pos + 1) + i] = 13 + 10 * pos + edge_rho[i]
                    src[13 + 10 * (pos + 2) + i] = 13 + 10 * pos + i

                oldL0, oldL1 = left_link(k, pos)
                oldR0, oldR1 = right_link(k, pos)
                for j in range(pos):
                    n0, n1 = left_link(k + 2, j)
                    o0, o1 = left_link(k, j)
                    src[n0], src[n1] = o0, o1
                n0, n1 = left_link(k + 2, pos)
                src[n0], src[n1] = oldL0, oldL1
                s1_0, s1_1 = right_link(k + 2, pos)
                src[s1_0], src[s1_1] = oldR0, oldR1
                s2_0, s2_1 = right_link(k + 2, pos + 1)
                src[s2_0], src[s2_1] = oldL0, oldL1
                r0, r1 = right_link(k + 2, pos + 2)
                src[r0], src[r1] = oldR0, oldR1
                for j in range(pos + 1, k - 1):
                    n0, n1 = right_link(k + 2, j + 2)
                    o0, o1 = right_link(k, j)
                    src[n0], src[n1] = o0, o1

                check(-1 not in src, "Unassigned edge in pullback")
                new_stars = [[] for _ in range(n_new)]
                for idx, (u, v) in enumerate(e_new):
                    new_stars[u].append(src[idx])
                    new_stars[v].append(src[idx])
                for st in new_stars:
                    check(tuple(sorted(st)) in old_star_set, "Invalid vertex-star mapping")

                for pm in pms_old:
                    f2_old = full_old ^ pm
                    deg = [0] * n_new
                    wt = 0
                    for idx, (u, v) in enumerate(e_new):
                        if (f2_old >> src[idx]) & 1:
                            deg[u] += 1
                            deg[v] += 1
                            wt += 1
                    check(all(d == 2 for d in deg) and (wt % 2 == 0), "Invalid lifted 2-factor")
                    lifts += 1

    check(positions == 20 and lifts == 5952, f"Expected 20 positions / 5952 lifts, got {positions}/{lifts}")
    print(f"[Check 3] PASS: Reflected-block pullback verified on {positions} positions and {lifts} individual 2-factor lifts (0 errors).")


# ============================================================================
# [Check 4] Goldberg G_k reachable odd nonzero-word products (Methods A & B)
# ============================================================================
def check_4_goldberg_reachable():
    inter = [(0, 1), (2, 3), (2, 4), (3, 5), (4, 1), (4, 7), (1, 5), (5, 6), (6, 7)]
    adj = [[] for _ in range(8)]
    for i, (u, v) in enumerate(inter):
        adj[u].append((v, i))
        adj[v].append((u, i))
    Lvert, Rvert = [6, 2, 0], [7, 3, 0]
    pstates = [[0, 3, 5, 6], [1, 2, 4, 7]]
    s2idx = {s: i for p in range(2) for i, s in enumerate(pstates[p])}

    steps = {0: [], 1: []}
    distinct_pairs = set()
    for sL in range(8):
        for sR in range(8):
            if (sL & 4) and (sR & 4):
                continue
            used = [False] * 8
            ok = True
            for b in range(3):
                if (sL >> b) & 1:
                    if used[Lvert[b]]:
                        ok = False
                    used[Lvert[b]] = True
                if (sR >> b) & 1:
                    if used[Rvert[b]]:
                        ok = False
                    used[Rvert[b]] = True
            if not ok:
                continue
            par = bin(sL).count("1") & 1

            def bt(start, mask):
                u = start
                while u < 8 and used[u]:
                    u += 1
                if u == 8:
                    steps[par].append((sL, sR, s2idx[sL], s2idx[sR], mask))
                    distinct_pairs.add((sL, sR))
                    return
                used[u] = True
                for v, eidx in adj[u]:
                    if not used[v]:
                        used[v] = True
                        bt(u + 1, mask | (1 << eidx))
                        used[v] = False
                used[u] = False

            bt(0, 0)

    check(len(steps[0]) == 12 and len(steps[1]) == 10 and len(distinct_pairs) == 21, "Goldberg block counts mismatch")
    C6_mask = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 5) | (1 << 7) | (1 << 8)

    M = [[0] * 64, [0] * 64]
    for bit in (0, 1):
        target_int = 0x1FF ^ (C6_mask if bit else 0)
        for t1 in steps[0]:
            for t2 in steps[0]:
                for t3 in steps[1]:
                    if (t1[0] ^ t2[0] ^ t3[0]) != 7 or (t1[1] ^ t2[1] ^ t3[1]) != 7:
                        continue
                    if (t1[4] ^ t2[4] ^ t3[4]) != target_int:
                        continue
                    stL = (t1[2] << 4) | (t2[2] << 2) | t3[2]
                    stR = (t1[3] << 4) | (t2[3] << 2) | t3[3]
                    M[bit][stL] |= 1 << stR
    nnz0 = sum(bin(x).count("1") for x in M[0])
    nnz1 = sum(bin(x).count("1") for x in M[1])
    check(nnz0 == 24 and nnz1 == 32, f"nnz mismatch: {nnz0}, {nnz1}")

    def mul(A, B):
        C = [0] * 64
        for i in range(64):
            r = A[i]
            acc = 0
            while r:
                lb = r & -r
                acc |= B[lb.bit_length() - 1]
                r ^= lb
            C[i] = acc
        return tuple(C)

    def has_pos_trace(A):
        return any((A[i] >> i) & 1 for i in range(64))

    M = [tuple(M[0]), tuple(M[1])]

    # Method A: 31 nonzero length-5 prefixes closed under length-2 extensions
    visA = set()
    qA = deque()
    for w in range(1, 32):
        cur = M[w & 1]
        for t in range(1, 5):
            cur = mul(cur, M[(w >> t) & 1])
        check(has_pos_trace(cur), "Zero trace in Method A seed")
        if cur not in visA:
            visA.add(cur)
            qA.append(cur)
    step2 = [mul(M[a], M[b]) for a in (0, 1) for b in (0, 1)]
    while qA:
        cur = qA.popleft()
        for s in step2:
            nxt = mul(cur, s)
            if nxt not in visA:
                check(has_pos_trace(nxt), "Zero trace in Method A closure")
                visA.add(nxt)
                qA.append(nxt)
    check(len(visA) == 10, f"Expected 10 reachable matrices, got {len(visA)}")

    # Method B: All 32 length-5 words with (len_parity, has_one) closed under single letters
    visB = set()
    qB = deque()
    for w in range(32):
        cur = M[w & 1]
        for t in range(1, 5):
            cur = mul(cur, M[(w >> t) & 1])
        st = (cur, 1, 1 if w != 0 else 0)
        if st not in visB:
            visB.add(st)
            qB.append(st)
    while qB:
        cur, par, has1 = qB.popleft()
        for b in (0, 1):
            nxt = (mul(cur, M[b]), par ^ 1, has1 | b)
            if nxt not in visB:
                visB.add(nxt)
                qB.append(nxt)
    odd_nz_B = {mat for (mat, par, has1) in visB if par == 1 and has1 == 1}
    check(odd_nz_B == visA and all(has_pos_trace(m) for m in odd_nz_B), "Method B mismatch")

    # Confirm 9 of 100 ordinary pairwise products leave the 10-element set
    outside = sum(1 for A in visA for B in visA if mul(A, B) not in visA)
    check(outside == 9, f"Expected 9 products outside set, got {outside}")
    print("[Check 4] PASS: Goldberg 10 reachable odd nonzero-word products verified (Methods A & B agree, 0 zero-trace, 9/100 ordinary products outside set).")


# ============================================================================
# [Check 5] 18m-vertex ring construction R_2 (m = 2, n = 36)
# ============================================================================
def check_5_ring_R2():
    F_edges, lbl_idx = build_4pole(True)
    edges = []
    for c in range(2):
        off = 18 * c
        for u, v in F_edges:
            edges.append((off + u, off + v))
    lbl_idx["M_a"] = len(edges);  edges.append((12, 18))
    lbl_idx["M_b"] = len(edges);  edges.append((13, 19))
    lbl_idx["L0_a"] = len(edges); edges.append((30, 0))
    lbl_idx["L0_b"] = len(edges); edges.append((31, 1))
    n = 36
    deg = [0] * n
    adj = [[] for _ in range(n)]
    for u, v in edges:
        deg[u] += 1; deg[v] += 1
        adj[u].append(v); adj[v].append(u)
    check(all(d == 3 for d in deg), "Ring R_2 not cubic")
    best_g = n + 1
    for s in range(n):
        dist = [-1] * n; par = [-1] * n
        dist[s] = 0; q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1; par[v] = u; q.append(v)
                elif par[u] != v:
                    best_g = min(best_g, dist[u] + dist[v] + 1)
    check(best_g == 5, f"Ring R_2 girth={best_g} != 5")

    phi_B1 = [
        ["M_b", "B_9", "R_b", "B_8"],
        ["M_b", "M_a"],
        ["M_b", "R_b", "B_7"],
        ["R_b", "A12", "A10", "A8"],
        ["A9"],
    ]
    pms = enumerate_global_pms(n, edges)
    full54 = (1 << 54) - 1
    img = set()
    for pm in pms:
        f2 = full54 ^ pm
        code = 0
        for fi, flist in enumerate(phi_B1):
            bit = 0
            for lbl in flist:
                bit ^= (f2 >> lbl_idx[lbl]) & 1
            code |= bit << fi
        img.add(code)
    check(0 not in img and all((x ^ y) not in img for x in img for y in img), "Ring R_2 image not sum-free")
    check(len(pms) == 192 and len(img) == 9, f"Ring R_2 unexpected |PM|={len(pms)}, |img|={len(img)}")
    print(f"[Check 5] PASS: 36-vertex ring R_2 (m=2) verified: girth=5, |PM|={len(pms)}, Phi_{{B^1}} sum-free image size {len(img)} in F_2^5.")


if __name__ == "__main__":
    check_1_exact_census()
    check_2_four_pole_maps()
    check_3_reflected_block_pullback()
    check_4_goldberg_reachable()
    check_5_ring_R2()
    print("\nALL 5 INDEPENDENT PYTHON VERIFICATION CHECKS PASSED 100%.")
