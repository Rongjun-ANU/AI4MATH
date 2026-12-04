#!/usr/bin/env python3
"""
Independent verification suite for the manuscript
"Parity Tunneling, Kempe Spectral Bottlenecks, and Reconfiguration
 Structure on Fullerenes and Plane Cubic Graphs"
Gemini 4 Neon, GPT 6.2 Astra and Igniz. Proof date: December 4, 2026.

Dependencies: Python 3.10+, NumPy, SciPy, SymPy.
Self-contained: requires NO external graph files.

The default run checks six groups of finite examples and exact identities:
  Group 1: Lemma 3.1 & Theorem 3.3 (C_40#11 -> 110-vertex G_1 = Trunc_U(C_40#11)):
           asserts BOTH minima n_3 >= 6 and |V_3 cap U_0| >= 4 (3 joint witnesses),
           direct 110-vertex verification and both protected seed certificates in Remark 3.4.
  Group 2: Theorem 3.5 (Le^2(K_4) = Trunc_{apex}(C_28(T_d))):
           explicit 36-vertex, 54-edge graph isomorphism + all 1,200 cross-class pairs -> beta_conn=8.
  Group 3: Lemma 4.1 & Theorem 4.2 (5-fold C_{10k}):
           600-transition conservation, exact 520-window counts (160/310/20/30 -> 360 marked),
           symmetric M_2 (min M_2^2 = 12), Hermitian M_{chi_1} exact characteristic polynomial
           factorization (rho_2 = 14+6*sqrt(5), mu_1 = (27+9*sqrt(5))/2), north cap annihilator,
           exact cap-conditioned four-state moment recurrence, bulk mean 4 - 7*sqrt(5)/5,
           ten-belt marked fraction 546/1135, exact (D_2..D_5)=(10,-40,-120,400),
           and numerical lam2 on C_30, C_40, C_50 (tol 1e-4).
  Group 4: Theorem 4.3 (odd-k 6-fold C_{12k}):
           complete finite-state boundary-pairing induction for S_42 (6 states, k=1==k=3, exact deg 4)
           and S_6 (2 states, k=2==k=4, 50/50 split 0 vs 6 outgoing), direct k=3 (C_36) exact volumes (56, 96, 624), and B_{k+2} >= 20 B_k (Group 5).
  Group 5: Theorem 4.4 (even-k 6-fold C_{12k} spectral-gap collapse O(1/k)):
           exact 90x90 integer matrices M, W (sum M=8616, sum W=5412, min M^2=9),
           exact rational fraction delta = min (MWM)/(M^3) = 1636/2251, polar hexagon 12/12 split,
           and direct polar-spoke cut check on C_48 (736 vs 256 states, vols 6184 vs 1808, 464 cut edges).
  Group 6: Section 5.3 (3-legged puncture examples):
           K_4 forces n_3^int = 3; Q_3, Prism_5, C_20, C_24, and ALL 28 punctures of C_28(T_d) admit 1.
"""

import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import permutations, product
import math
import subprocess
import time
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
import scipy.sparse.linalg as spla
import sympy as sym

EVEN_PERMS = {(1, 2, 3), (2, 3, 1), (3, 1, 2)}
ALL_S3 = list(permutations((1, 2, 3)))

C40_11_ROT = {
    0: (1, 6, 4), 1: (2, 5, 0), 2: (3, 8, 1), 3: (4, 10, 2),
    4: (0, 12, 3), 5: (1, 9, 7), 6: (7, 15, 0), 7: (5, 17, 6),
    8: (2, 11, 9), 9: (8, 19, 5), 10: (3, 13, 11), 11: (10, 21, 8),
    12: (4, 16, 14), 13: (14, 23, 10), 14: (12, 25, 13), 15: (6, 18, 16),
    16: (15, 27, 12), 17: (7, 20, 18), 18: (17, 29, 15), 19: (9, 22, 20),
    20: (19, 31, 17), 21: (11, 24, 22), 22: (21, 32, 19), 23: (13, 26, 24),
    24: (23, 34, 21), 25: (14, 28, 26), 26: (25, 36, 23), 27: (16, 30, 28),
    28: (27, 37, 25), 29: (18, 31, 30), 30: (29, 39, 27), 31: (20, 33, 29),
    32: (22, 35, 33), 33: (32, 39, 31), 34: (24, 36, 35), 35: (34, 38, 32),
    36: (26, 37, 34), 37: (28, 38, 36), 38: (39, 35, 37), 39: (30, 33, 38),
}


# House of Graphs planar-code records, in the original vertex order.
C36_6_ROT = (
    (4, 5, 1), (0, 7, 2), (1, 9, 3), (2, 11, 4), (3, 14, 0),
    (0, 16, 6), (5, 18, 7), (6, 8, 1), (7, 20, 9), (8, 10, 2),
    (9, 22, 11), (10, 12, 3), (11, 23, 13), (12, 26, 14), (13, 15, 4),
    (14, 27, 16), (15, 17, 5), (16, 29, 18), (17, 19, 6), (18, 31, 20),
    (19, 21, 8), (20, 32, 22), (21, 23, 10), (22, 24, 12), (23, 33, 25),
    (24, 35, 26), (25, 27, 13), (26, 28, 15), (27, 35, 29), (28, 30, 17),
    (29, 34, 31), (30, 32, 19), (31, 33, 21), (32, 34, 24), (33, 30, 35),
    (34, 28, 25),
)

C46_91_ROT = (
    (4, 5, 1), (0, 7, 2), (1, 9, 3), (2, 12, 4), (3, 15, 0),
    (0, 17, 6), (5, 20, 7), (6, 8, 1), (7, 22, 9), (8, 10, 2),
    (9, 24, 11), (10, 26, 12), (11, 13, 3), (12, 27, 14), (13, 30, 15),
    (14, 16, 4), (15, 32, 17), (16, 18, 5), (17, 33, 19), (18, 35, 20),
    (19, 21, 6), (20, 36, 22), (21, 23, 8), (22, 38, 24), (23, 25, 10),
    (24, 40, 26), (25, 27, 11), (26, 28, 13), (27, 40, 29), (28, 42, 30),
    (29, 31, 14), (30, 43, 32), (31, 33, 16), (32, 34, 18), (33, 44, 35),
    (34, 36, 19), (35, 37, 21), (36, 45, 38), (37, 39, 23), (38, 41, 40),
    (39, 28, 25), (39, 45, 42), (41, 43, 29), (42, 44, 31), (43, 45, 34),
    (44, 41, 37),
)


def check(cond: bool, msg: str = "Verification failed") -> None:
    if not cond:
        raise AssertionError(msg)


def verify_plane_cubic(rot, name="graph", expect_fullerene=False):
    V = len(rot)
    edges = [(u, v) for u in range(V) for v in rot[u] if u < v]
    E = len(edges)
    check(2 * E == 3 * V, f"{name}: 2E != 3V")
    vis, faces = set(), []
    for u in range(V):
        for v in rot[u]:
            if (u, v) in vis:
                continue
            f, cu, cv = [], u, v
            while (cu, cv) not in vis:
                vis.add((cu, cv))
                f.append(cu)
                nb = rot[cv]
                cu, cv = cv, nb[(nb.index(cu) + 1) % 3]
            faces.append(f)
    F = len(faces)
    check(V - E + F == 2, f"{name}: non-planar chi={V-E+F}")
    fs = Counter(len(f) for f in faces)
    if expect_fullerene:
        check(set(fs.keys()).issubset({5, 6}) and fs[5] == 12)
    return V, E, F, fs


def enumerate_tait_mod_s3(rot, fixed_v=0):
    V = len(rot)
    edges = [(u, v) for u in range(V) for v in rot[u] if u < v]
    E = len(edges)
    eidx = {e: i for i, e in enumerate(edges)}
    inc = [[eidx[(min(u, v), max(u, v))] for v in rot[u]] for u in range(V)]
    order, seen, q = [], {fixed_v}, deque([fixed_v])
    while q:
        u = q.popleft()
        order.append(u)
        for v in rot[u]:
            if v not in seen:
                seen.add(v); q.append(v)
    col, used, rem = [0] * E, [0] * V, [3] * V

    def assign(ei, c):
        u, v = edges[ei]; b = 1 << c
        if (used[u] & b) or (used[v] & b): return False
        col[ei] = c; used[u] |= b; used[v] |= b; rem[u] -= 1; rem[v] -= 1
        return True

    def unassign(ei, c):
        u, v = edges[ei]; b = 1 << c
        col[ei] = 0; used[u] ^= b; used[v] ^= b; rem[u] += 1; rem[v] += 1

    for ki, ei in enumerate(inc[fixed_v]):
        check(assign(ei, ki + 1))
    sols = []

    def bt():
        forced, ch = [], True
        while ch:
            ch = False
            for u in order:
                if rem[u] == 1:
                    mm = 14 ^ used[u]
                    c = 1 if mm == 2 else (2 if mm == 4 else 3)
                    for ei in inc[u]:
                        if col[ei] == 0:
                            if not assign(ei, c):
                                for fei, fc in reversed(forced): unassign(fei, fc)
                                return
                            forced.append((ei, c)); ch = True; break
        bei = next((ei for u in order if rem[u] == 2 for ei in inc[u] if col[ei] == 0), -1)
        if bei == -1: bei = next((ei for ei in range(E) if col[ei] == 0), -1)
        if bei == -1:
            sols.append(tuple(col))
            for fei, fc in reversed(forced): unassign(fei, fc)
            return
        u, v = edges[bei]; av = 14 ^ (used[u] | used[v])
        for c in (1, 2, 3):
            if av & (1 << c):
                if assign(bei, c): bt(); unassign(bei, c)
        for fei, fc in reversed(forced): unassign(fei, fc)

    bt()
    return edges, inc, sols


def vigneron_pi(rot, inc, c):
    V = len(rot)
    np_ = sum(1 for u in range(V) if (c[inc[u][0]], c[inc[u][1]], c[inc[u][2]]) in EVEN_PERMS)
    check((np_ - (V - np_)) % 4 == 0)
    return np_ % 4


def canon(inc, c, fixed_v=0):
    inv = [0, 0, 0, 0]
    inv[c[inc[fixed_v][0]]] = 1; inv[c[inc[fixed_v][1]]] = 2; inv[c[inc[fixed_v][2]]] = 3
    return tuple(inv[x] for x in c)


def kempe_graph_and_classes(rot, inc, cols, fixed_v=0):
    V = len(rot)
    c2i = {c: i for i, c in enumerate(cols)}
    N = len(cols)
    adj = [set() for _ in range(N)]
    for idx, c in enumerate(cols):
        for cA, cB in ((1, 2), (2, 3), (1, 3)):
            seen = [False] * V
            for st in range(V):
                if seen[st]: continue
                ce, cur, pe = [], st, -1
                while not seen[cur]:
                    seen[cur] = True
                    for ei, nb in zip(inc[cur], rot[cur]):
                        if ei != pe and (c[ei] == cA or c[ei] == cB):
                            ce.append(ei); pe = ei; cur = nb; break
                nc = list(c)
                for ei in ce: nc[ei] = cB if nc[ei] == cA else cA
                j = c2i[canon(inc, nc, fixed_v)]
                if j != idx:
                    adj[idx].add(j); adj[j].add(idx)
    vis, classes = [False] * N, []
    for i in range(N):
        if not vis[i]:
            comp, q = [], deque([i]); vis[i] = True
            while q:
                u = q.popleft(); comp.append(u)
                for w in adj[u]:
                    if not vis[w]: vis[w] = True; q.append(w)
            classes.append(sorted(comp))
    classes.sort(key=lambda cl: (-len(cl), cl[0]))
    return adj, classes


def min_branching_between(V, edges, cols, clA, clB, lb=0):
    best = V + 1
    for a in clA:
        c1 = cols[a]
        for b in clB:
            c2 = cols[b]
            for perm in ALL_S3:
                deg = [0] * V
                for ei, (u, v) in enumerate(edges):
                    if c1[ei] != perm[c2[ei] - 1]: deg[u] += 1; deg[v] += 1
                n3 = sum(1 for d in deg if d == 3)
                if n3 < best: best = n3
            if lb > 0 and best <= lb: return best
    return best


def check_secondary_seed(rot, frozen, sizes, lead):
    """Check all relative color names and both threshold graphs of Remark 3.4."""
    verify_plane_cubic(rot, expect_fullerene=True)
    _, inc, cols = enumerate_tait_mod_s3(rot)
    _, classes = kempe_graph_and_classes(rot, inc, cols)
    check([len(cl) for cl in classes] == sizes)
    residues = [{vigneron_pi(rot, inc, cols[i]) for i in cl} for cl in classes]
    check(all(len(r) == 1 for r in residues))
    check(all(r == residues[1] and r != residues[0] for r in residues[1:]))

    frames = np.asarray(cols, dtype=np.uint8)[:, np.asarray(inc)]
    frozen = sorted(frozen)
    satellites = range(1, len(classes))
    # Minimum lexicographic (unfrozen, frozen) profile for each satellite pair.
    price = {}
    for i, left in enumerate(classes):
        for j in range(i + 1, len(classes)):
            profiles = set()
            for right in classes[j]:
                for perm in ALL_S3:
                    renamed = np.asarray((0, *perm))[frames[right]]
                    branch = (frames[left] != renamed).all(axis=2)
                    protected = branch[:, frozen].sum(axis=1)
                    profiles.update(zip(branch.sum(axis=1) - protected, protected))
            if i == 0:
                check((0, 4) in profiles and min(u + f for u, f in profiles) >= 4)
            else:
                price[i, j] = min(profiles)

    def connected(inclusive):
        seen, todo = {1}, [1]
        while todo:
            i = todo.pop()
            for j in satellites:
                if j in seen:
                    continue
                profile = price[min(i, j), max(i, j)]
                if profile < (lead, 3) or (inclusive and profile == (lead, 3)):
                    seen.add(j)
                    todo.append(j)
        return len(seen) == len(satellites)

    check(not connected(False) and connected(True))


def partial_truncate(rot, U):
    new_id, nxt = {}, 0
    for v in sorted(rot):
        if v not in U: new_id[(v, -1)] = nxt; nxt += 1
        else:
            for k in range(3): new_id[(v, k)] = nxt; nxt += 1

    def ep(v, from_u):
        return new_id[(v, -1)] if v not in U else new_id[(v, rot[v].index(from_u))]

    out = {}
    for v in sorted(rot):
        if v not in U:
            out[new_id[(v, -1)]] = tuple(ep(w, v) for w in rot[v])
        else:
            ts = [new_id[(v, k)] for k in range(3)]
            for k in range(3):
                out[ts[k]] = (ep(rot[v][k], v), ts[(k + 1) % 3], ts[(k - 1) % 3])
    return out


def leapfrog(rot):
    V = len(rot)
    did = lambda u, k: 3 * u + k
    rev = lambda u, k: did(rot[u][k], rot[rot[u][k]].index(u))
    next_f = lambda u, k: did(rot[u][k], (rot[rot[u][k]].index(u) + 1) % 3)
    prev_f = {}
    for u in range(V):
        for k in range(3):
            prev_f[next_f(u, k)] = did(u, k)
    out = {did(u, k): (rev(u, k), next_f(u, k), prev_f[did(u, k)]) for u in range(V) for k in range(3)}
    verify_plane_cubic(out, "leapfrog")
    return out


def find_plane_isomorphism(rot1, rot2):
    """Find an explicit vertex bijection phi: V(rot1) -> V(rot2) preserving adjacency (and plane rotation up to sign)."""
    V = len(rot1)
    if V != len(rot2): return None
    u0, v0 = 0, rot1[0][0]
    for reverse in (False, True):
        for tu in range(V):
            for tv in rot2[tu]:
                phi = [-1] * V
                phi[u0] = tu; phi[v0] = tv
                q = deque([(u0, v0), (v0, u0)])
                ok = True
                while q and ok:
                    a, b = q.popleft()
                    pa, pb = phi[a], phi[b]
                    na, npa = rot1[a], rot2[pa]
                    ia, ipa = na.index(b), npa.index(pb)
                    for step in (1, 2):
                        c = na[(ia + step) % 3]
                        pc = npa[(ipa - step) % 3] if reverse else npa[(ipa + step) % 3]
                        if phi[c] == -1:
                            phi[c] = pc; q.append((a, c)); q.append((c, a))
                        elif phi[c] != pc:
                            ok = False; break
                if ok and -1 not in phi and len(set(phi)) == V:
                    if all(phi[y] in rot2[phi[x]] for x in range(V) for y in rot1[x]):
                        return tuple(phi)
    return None


def build_nanotube(w, k):
    L = 2 * k
    rot = {}
    v = lambda r, i: w * r + (i % w)
    for r in range(L):
        for i in range(w):
            u = v(r, i)
            if r == 0: rot[u] = (v(1, i), v(0, i + 1), v(0, i - 1))
            elif r == L - 1: rot[u] = (v(L - 2, i), v(L - 1, i - 1), v(L - 1, i + 1))
            elif r % 2 == 1:
                rot[u] = (v(r - 1, i), v(r + 1, i), v(r + 1, i + 1)) if ((r - 1) // 2) % 2 == 0 else (v(r - 1, i), v(r + 1, i - 1), v(r + 1, i))
            else:
                rot[u] = (v(r - 1, i - 1), v(r + 1, i), v(r - 1, i)) if ((r - 2) // 2) % 2 == 0 else (v(r - 1, i), v(r + 1, i), v(r - 1, i + 1))
    verify_plane_cubic(rot, f"C_{2*w*k}", expect_fullerene=True)
    return rot


def build_c28_td():
    T = [(1., 1., 1.), (1., -1., -1.), (-1., 1., -1.), (-1., -1., 1.)]
    add = lambda a, b: (a[0]+b[0], a[1]+b[1], a[2]+b[2])
    sub = lambda a, b: (a[0]-b[0], a[1]-b[1], a[2]-b[2])
    mul = lambda s, a: (s*a[0], s*a[1], s*a[2])
    dot = lambda a, b: a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
    cross = lambda a, b: (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
    norm = lambda a: mul(1.0 / math.sqrt(dot(a, a)), a)
    coords, vid, nxt = {}, {}, 0
    for i in range(4):
        vid[("A", i)] = nxt; coords[nxt] = norm(T[i]); nxt += 1
    for m in range(4):
        o = [x for x in range(4) if x != m]
        ctr = mul(1/3, add(add(T[o[0]], T[o[1]]), T[o[2]]))
        for a in o:
            vid[("P", m, a)] = nxt; coords[nxt] = norm(add(mul(0.55, ctr), mul(0.45, T[a]))); nxt += 1
        for i1 in range(3):
            for i2 in range(i1 + 1, 3):
                a, b = o[i1], o[i2]
                mid = mul(0.5, add(T[a], T[b]))
                vid[("Q", m, min(a, b), max(a, b))] = nxt
                coords[nxt] = norm(add(mul(0.55, ctr), mul(0.45, mid))); nxt += 1
    adj = defaultdict(list)
    def ae(k1, k2):
        u, v = vid[k1], vid[k2]; adj[u].append(v); adj[v].append(u)
    for a in range(4):
        for m in range(4):
            if m != a: ae(("A", a), ("P", m, a))
    for m in range(4):
        o = [x for x in range(4) if x != m]
        for i1 in range(3):
            for i2 in range(i1 + 1, 3):
                a, b = o[i1], o[i2]
                qk = ("Q", m, min(a, b), max(a, b))
                ae(("P", m, a), qk); ae(("P", m, b), qk)
    for a in range(4):
        for b in range(a + 1, 4):
            m1, m2 = [x for x in range(4) if x not in (a, b)]
            ae(("Q", m1, a, b), ("Q", m2, a, b))
    rot = {}
    for u in range(28):
        p = coords[u]
        e1 = norm(sub(coords[adj[u][0]], mul(dot(coords[adj[u][0]], p), p)))
        e2 = cross(p, e1)
        rot[u] = tuple(sorted(adj[u], key=lambda w: math.atan2(dot(sub(coords[w], p), e2), dot(sub(coords[w], p), e1))))
    verify_plane_cubic(rot, "C_28(T_d)", expect_fullerene=True)
    return rot


def z1_fillings(w, u, v, shift=1):
    sols = []
    for c0 in (c for c in (1, 2, 3) if c != u[0]):
        lf, rt = [0] * w, [0] * w
        lf[0] = c0; ok = True
        for step in range(w):
            i = (step * shift) % w
            if lf[i] == u[i]: ok = False; break
            rt[i] = 6 - u[i] - lf[i]
            j = (i + shift) % w
            if rt[i] == v[j]: ok = False; break
            nl = 6 - v[j] - rt[i]
            if lf[j] == 0: lf[j] = nl
            elif lf[j] != nl: ok = False; break
        if ok: sols.append((tuple(lf), tuple(rt)))
    return sols


def pentagon_caps(word):
    """Yield the outgoing rim colors and the north Vigneron residue of each cap."""
    for first in (1, 2, 3):
        if first == word[0]:
            continue
        rim = [first]
        for spoke in word[1:]:
            if rim[-1] == spoke:
                break
            rim.append(6 - spoke - rim[-1])
        if len(rim) == 5 and rim[-1] not in (first, word[0]):
            phase = sum((word[j], rim[j], rim[j - 1]) in EVEN_PERMS for j in range(5)) % 4
            yield rim, phase


def check_five_fold_moments(paths, marked, cycles, single, states):
    """Certify the marked-block fraction and reduce the physical graded transfer to four states."""
    squared = paths @ paths
    all_blocks = squared @ paths @ squared
    marked_blocks = squared @ marked @ squared
    difference = 1135 * marked_blocks - 546 * all_blocks
    check(np.all(difference >= 0) and np.any((all_blocks > 0) & (difference == 0)),
          "ten-belt minimum differs from 546/1135")

    north = np.zeros(80, dtype=np.int64)
    south = np.zeros((80, 4), dtype=np.int64)
    for i, word in enumerate(states):
        for rim, phase in pentagon_caps(word):
            if rim[0] == 1:  # fixed red majority lies on the outgoing north rim edge
                north[4*i + phase] += 1
            for start in range(4):
                south[4*i + start, (start + 5 - phase) % 4] += 1

    terminal = south[:, 1]
    counts = paths @ terminal
    totals = cycles @ terminal
    basis = np.zeros((80, 4), dtype=np.int64)
    for i in range(80):
        if terminal[i]:
            basis[i, 0] = 1
        elif counts[i] == 4:
            basis[i, 2] = 1
        elif counts[i] == 8:
            basis[i, 1 if totals[i] == 8 else 3] = 1

    transfer = np.array([[0, 8, 4, 8], [8, 0, 8, 4], [4, 8, 8, 12], [8, 4, 12, 8]])
    insertion = np.array([[0, 8, 4, 4], [8, 0, 4, 4], [4, 4, 4, 16], [4, 4, 16, 4]])
    check(np.array_equal(paths @ basis, basis @ transfer))
    check(np.array_equal(cycles @ basis, basis @ insertion))
    a = north @ basis
    check(np.array_equal(a, [2, 0, 0, 0]))
    mass = a @ transfer @ transfer
    moment = a @ (transfer @ insertion + insertion @ transfer)
    # Four closures and independent C++ sector counts at k=5 and k=6.
    for actual, boundary, population, total in [
        (south[:, 1], [1, 0, 0, 0], 144, 224),
        (south[:, 3], [0, 1, 0, 0], 64, 96),
        (single @ south[:, 0], [2, 0, 2, 0], 672, 1088),
        (single @ south[:, 2], [0, 2, 0, 2], 416, 672),
    ]:
        check(np.array_equal(actual, basis @ boundary))
        check(mass @ boundary == 2 * population and moment @ boundary == 2 * total)

    x = sym.Symbol("x")
    T, J = sym.Matrix(transfer), sym.Matrix(insertion)
    check(sym.expand(T.charpoly(x).as_expr() - ((x-14)**2-180)*((x+6)**2-20)) == 0)
    root = sym.sqrt(5)
    rho = 14 + 6*root
    h = sym.Matrix([1, 1, (1+root)/2, (1+root)/2])
    check((T*h - rho*h).applyfunc(sym.simplify) == sym.zeros(4, 1))
    check(sym.simplify(h.dot(J*h)/(rho*h.dot(h)) - (4-7*root/5)) == 0)


def spectral_gap(adj_full, comp):
    m = len(comp)
    idx_map = {u: i for i, u in enumerate(comp)}
    rr, cc = [], []
    for i, u in enumerate(comp):
        for w in adj_full[u]:
            if w in idx_map: rr.append(i); cc.append(idx_map[w])
    A = sp.csr_matrix((np.ones(len(rr)), (rr, cc)), shape=(m, m))
    degs = np.asarray(A.sum(axis=1)).ravel()
    L = sp.eye(m, format="csr") - sp.diags(1.0 / np.sqrt(degs)) @ A @ sp.diags(1.0 / np.sqrt(degs))
    if m <= 45:
        return float(np.linalg.eigvalsh(L.toarray())[1])
    ev = spla.eigsh(L, k=2, sigma=-1e-5, which="LM", tol=1e-9, return_eigenvectors=False)
    return float(np.sort(ev)[1])


def main():
    t0 = time.time()
    print("=" * 76)
    print("PARITY TUNNELING AND KEMPE SPECTRA — INDEPENDENT VERIFICATION")
    print("=" * 76)

    # -------------------------------------------------------------------------
    # GROUP 1: Lemma 3.1 & Theorem 3.3 (Unbounded Linear Parity-Tunneling Gap)
    # -------------------------------------------------------------------------
    print("\n[Group 1] Lemma 3.1 & Theorem 3.3: C_40#11 -> 110-vertex G_1")
    verify_plane_cubic(C40_11_ROT, "C_40#11", expect_fullerene=True)
    e40, i40, c40 = enumerate_tait_mod_s3(C40_11_ROT)
    adj40, cls40 = kempe_graph_and_classes(C40_11_ROT, i40, c40)
    pis40 = [vigneron_pi(C40_11_ROT, i40, c40[cl[0]]) for cl in cls40]
    check(len(c40) == 151 and [len(cl) for cl in cls40] == [92, 58, 1] and pis40 == [2, 0, 2])
    F_set = {8, 9, 12, 21, 25}
    U_set = set(range(40)) - F_set
    for ci, exp_b in [(0, {8, 9, 12, 21}), (2, {8, 12, 21, 25})]:
        found = False
        for u in cls40[ci]:
            for v in cls40[1]:
                for perm in ALL_S3:
                    deg = [0] * 40
                    for ei, (x, y) in enumerate(e40):
                        if c40[u][ei] != perm[c40[v][ei] - 1]: deg[x] += 1; deg[y] += 1
                    v3 = {x for x in range(40) if deg[x] == 3}
                    if v3 == exp_b: found = True; break
                if found: break
            if found: break
        check(found, f"Missing expected bridge {exp_b} for class {ci}")
    pairs_02 = Counter()
    for u in cls40[0]:
        for v in cls40[2]:
            for perm in ALL_S3:
                deg = [0] * 40
                for ei, (x, y) in enumerate(e40):
                    if c40[u][ei] != perm[c40[v][ei] - 1]: deg[x] += 1; deg[y] += 1
                v3 = {x for x in range(40) if deg[x] == 3}
                pairs_02[(len(v3 & U_set), len(v3))] += 1
    check(sum(pairs_02.values()) == 552)
    check(min(h for h, _ in pairs_02) == 4, "min |V_3 cap U_0| != 4")
    check(min(n3 for _, n3 in pairs_02) == 6, "min n_3 != 6")
    check(pairs_02[(4, 6)] == 3, "joint witnesses at (4,6) != 3")
    rot110 = partial_truncate(C40_11_ROT, U_set)
    V110, _, _, _ = verify_plane_cubic(rot110, "G_1=Trunc_U(C_40#11)")
    e110, i110, c110 = enumerate_tait_mod_s3(rot110)
    adj110, cls110 = kempe_graph_and_classes(rot110, i110, c110)
    pis110 = [vigneron_pi(rot110, i110, c110[cl[0]]) for cl in cls110]
    b01 = min_branching_between(V110, e110, c110, cls110[0], cls110[1], lb=4)
    b21 = min_branching_between(V110, e110, c110, cls110[2], cls110[1], lb=4)
    b02 = min_branching_between(V110, e110, c110, cls110[0], cls110[2])
    check(V110 == 110 and len(c110) == 151 and [len(cl) for cl in cls110] == [92, 58, 1])
    check(pis110 == [3, 1, 3] and b01 == 4 and b21 == 4 and b02 == 14)
    check(sorted(len(adj40[u]) for u in cls40[0]) == sorted(len(adj110[u]) for u in cls110[0]))
    print("  PASS: C_40#11 BOTH minima (n_3>=6, h>=4, 3 joint) + 110-vertex G_1 exact beta_conn=4, beta_same=14")

    check_secondary_seed(C36_6_ROT, {0, 1, 2, 3, 4, 6, 8, 10}, [56, 1, 1, 1, 1, 1, 1], 5)
    check_secondary_seed(C46_91_ROT, {0, 5, 6, 15, 21, 32, 34, 36}, [520, 2, 2, 2, 2], 7)
    print("  PASS: both secondary seeds have a cost-4 star and satellite thresholds (5,3) and (7,3)")

    # Group 2. Explicit 36-vertex plane isomorphism.
    print("\n[Group 2] Theorem 3.5: Explicit Isomorphism Le^2(K_4) == Trunc_apex(C_28(T_d))")
    K4 = {0: (1, 2, 3), 1: (0, 3, 2), 2: (0, 1, 3), 3: (0, 2, 1)}
    le2_k4 = leapfrog(leapfrog(K4))
    rot28 = build_c28_td()
    apices = {0, 1, 2, 3}
    trunc28 = partial_truncate(rot28, apices)
    iso = find_plane_isomorphism(le2_k4, trunc28)
    check(iso is not None and len(iso) == 36, "Explicit 36-vertex isomorphism failed!")
    e28, i28, c28 = enumerate_tait_mod_s3(rot28)
    _, cls28 = kempe_graph_and_classes(rot28, i28, c28)
    st28 = Counter()
    for a in cls28[0]:
        for b in cls28[1]:
            for perm in ALL_S3:
                deg = [0] * 28
                for ei, (u, v) in enumerate(e28):
                    if c28[a][ei] != perm[c28[b][ei] - 1]: deg[u] += 1; deg[v] += 1
                v3 = {u for u in range(28) if deg[u] == 3}
                st28[(len(v3), len(v3 & apices), len(v3) + 2 * len(v3 & apices))] += 1
    pis28 = [vigneron_pi(rot28, i28, c28[cl[0]]) for cl in cls28]
    check([len(cl) for cl in cls28] == [20, 10] and pis28 == [2, 0], f"Unexpected C_28(T_d) parities: {pis28}")
    e36, i36, c36 = enumerate_tait_mod_s3(le2_k4)
    _, cls36 = kempe_graph_and_classes(le2_k4, i36, c36)
    pis36 = [vigneron_pi(le2_k4, i36, c36[cl[0]]) for cl in cls36]
    check(len(c36) == 30 and [len(cl) for cl in cls36] == [20, 10] and pis36 == [2, 0], f"Unexpected Le^2(K_4) parities: {pis36}")
    check(sum(st28.values()) == 1200 and min(k[2] for k in st28) == 8)
    check(st28[(6, 1, 8)] == 96 and st28[(8, 0, 8)] == 168)
    print("  PASS: Explicit 36-v isomorphism + residues [2,0] on both + 1,200 pairs -> beta_conn(Le^2(K_4)) = 8")

    # -------------------------------------------------------------------------
    # GROUP 3: Lemma 4.1 & Theorem 4.2 (5-fold C_{10k} exact Hermitian transfer & windows)
    # -------------------------------------------------------------------------
    print("\n[Group 3] Lemma 4.1 & Theorem 4.2: 5-fold C_{10k} Exact Arithmetic & Windows")
    adm5 = [v for v in product((1, 2, 3), repeat=5) if (v[0]^v[1]^v[2]^v[3]^v[4]) == 0]
    maj5 = lambda v: 1 if v.count(1) == 3 else (2 if v.count(2) == 3 else 3)
    for sh in (1, -1):
        cnt = 0
        for u in adm5:
            for v in adm5:
                if z1_fillings(5, u, v, sh):
                    cnt += 1; check(maj5(u) == maj5(v))
        check(cnt == 300)
    states5 = [v for v in adm5 if maj5(v) == 1]

    def bpar5(u, v, sh):
        f = z1_fillings(5, u, v, sh)
        if not f: return None
        lf, rt = f[0]
        np_ = 0
        for j in range(5):
            tt = (u[j], lf[j], rt[j]) if sh == 1 else (u[j], rt[j], lf[j])
            tb = (rt[(j-1)%5], v[j], lf[j]) if sh == 1 else (lf[j], v[j], rt[(j+1)%5])
            if tt in EVEN_PERMS: np_ += 1
            if tb in EVEN_PERMS: np_ += 1
        return np_ % 4

    def count_internal_5(u, w, v):
        l1, r1 = z1_fillings(5, u, w, 1)[0]
        l2, r2 = z1_fillings(5, w, v, -1)[0]
        V = 20
        adj = [[] for _ in range(V)]; edges, eidx = [], {}
        def ae(a, b):
            if b < V and a > b: a, b = b, a
            if (a, b) not in eidx: eidx[(a, b)] = len(edges); edges.append((a, b))
            ei = eidx[(a, b)]; adj[a].append((b, ei))
            if b < V: adj[b].append((a, ei))
        for i in range(5):
            ae(i, V + i); ae(i, 5 + i); ae(i, 5 + (i + 1) % 5); ae(5 + i, 10 + i)
            ae(10 + i, 15 + (i - 1) % 5); ae(10 + i, 15 + i); ae(15 + i, V + 5 + i)
        col = [0] * len(edges)
        for i in range(5):
            col[eidx[(i, V+i)]] = u[i]; col[eidx[(i, 5+i)]] = l1[i]; col[eidx[(i, 5+(i+1)%5)]] = r1[i]
            col[eidx[(5+i, 10+i)]] = w[i]; col[eidx[(10+i, 15+(i-1)%5)]] = r2[i]; col[eidx[(10+i, 15+i)]] = l2[i]
            col[eidx[(15+i, V+5+i)]] = v[i]
        cycs = 0
        for cA, cB in ((1, 2), (2, 3), (1, 3)):
            seen = [False] * V
            for st in range(V):
                if seen[st]: continue
                hb = False; q = deque([st]); seen[st] = True
                while q:
                    x = q.popleft()
                    for nb, ei in adj[x]:
                        if col[ei] == cA or col[ei] == cB:
                            if nb >= V: hb = True
                            elif not seen[nb]: seen[nb] = True; q.append(nb)
                if not hb: cycs += 1
        return cycs

    M2_int = [[0]*20 for _ in range(20)]
    W2_int = [[0]*20 for _ in range(20)]
    M1_sym_rows = [[sym.Integer(0)]*20 for _ in range(20)]
    paths = np.zeros((80, 80), dtype=np.int64)
    marked = np.zeros_like(paths)
    cycles = np.zeros_like(paths)
    single = np.zeros_like(paths)
    win_hist = Counter()
    for i, u in enumerate(states5):
        for m, w in enumerate(states5):
            p1 = bpar5(u, w, 1)
            if p1 is None: continue
            for j, v in enumerate(states5):
                p2 = bpar5(w, v, -1)
                if p2 is None: continue
                M2_int[i][j] += 1
                M1_sym_rows[i][j] += sym.I ** ((p1 + p2) % 4)
                ci = count_internal_5(u, w, v)
                win_hist[ci] += 1
                W2_int[i][j] += ci
                for phase in range(4):
                    src = 4*i + phase
                    dst = 4*j + (phase + p1 + p2) % 4
                    paths[src, dst] += 1
                    marked[src, dst] += int(ci > 0)
                    cycles[src, dst] += ci

    check(dict(win_hist) == {0: 160, 1: 310, 2: 20, 3: 30}, f"Unexpected window hist: {win_hist}")
    M2_sym = sym.Matrix(M2_int)
    W2_sym = sym.Matrix(W2_int)
    M1_sym = sym.Matrix(M1_sym_rows)
    check(M2_sym == M2_sym.T and min(M2_sym * M2_sym) == 12, "M2 not symmetric/primitive(min 12)")
    check(M1_sym == M1_sym.H, "M_{chi_1} must be Hermitian in exact arithmetic!")

    # Exact characteristic polynomial of M_{chi_1} over Z[i][x] via exact Faddeev-LeVerrier
    # (exact integer arithmetic on (re, im) pairs — runs in <5ms with zero floating-point error)
    def gi_mul(A, B):
        n = len(A)
        C = [[(0, 0)] * n for _ in range(n)]
        for r in range(n):
            Ar = A[r]
            Cr = C[r]
            for k in range(n):
                ar, ai = Ar[k]
                if ar == 0 and ai == 0: continue
                Bk = B[k]
                for c in range(n):
                    br, bi = Bk[c]
                    if br == 0 and bi == 0: continue
                    cr, ci = Cr[c]
                    Cr[c] = (cr + ar * br - ai * bi, ci + ar * bi + ai * br)
        return C
    M1_gi = [[(int(sym.re(M1_sym_rows[r][c])), int(sym.im(M1_sym_rows[r][c]))) for c in range(20)] for r in range(20)]
    Bk = [[(1 if r == c else 0, 0) for c in range(20)] for r in range(20)]
    coeffs = [1]  # monic c_0 = 1, charpoly = sum_{k=0}^{20} c_k x^{20-k}
    for k in range(1, 21):
        Ak = gi_mul(M1_gi, Bk)
        tr_r = sum(Ak[j][j][0] for j in range(20))
        tr_i = sum(Ak[j][j][1] for j in range(20))
        check(tr_i == 0 and tr_r % k == 0, f"Non-integer trace at k={k}")
        ck = -(tr_r // k)
        coeffs.append(ck)
        Bk = [[(Ak[r][c][0] + (ck if r == c else 0), Ak[r][c][1]) for c in range(20)] for r in range(20)]
    x = sym.Symbol('x')
    cp_M1 = sum(sym.Integer(coeffs[k]) * x**(20 - k) for k in range(21))
    exp_cp = (x + 4)**2 * (x**2 + 3*x + 1)**4 * (x**2 + 7*x + 1)**2 * (x**2 + 12*x + 16) * (x**2 + 27*x + 81)**2
    check(sym.expand(cp_M1 - exp_cp) == 0, f"Symbolic charpoly mismatch: {sym.factor(cp_M1)}")

    # Exact north signed cap row vector a in Z[i]^20 and annihilator a(M1^2 + 12 M1 + 16 I) == 0
    a_entries = [sum(sym.I ** phase for _, phase in pentagon_caps(u)) for u in states5]
    a_row = sym.Matrix([a_entries])
    ann = a_row * (M1_sym**2 + 12 * M1_sym + 16 * sym.eye(20))
    check(ann == sym.zeros(1, 20), f"Signed north-cap annihilator failed: {ann}")

    # Exact symbolic Perron root rho2 = 14 + 6*sqrt(5) and exact bulk mean 4 - 7*sqrt(5)/5 over Q(sqrt(5))
    rho2_sym = 14 + 6 * sym.sqrt(5)
    K5 = sym.QQ.algebraic_field(sym.sqrt(5))
    dm = (M2_sym - rho2_sym * sym.eye(20)).to_DM(domain=K5)
    ns_dm = dm.nullspace()
    check(ns_dm.shape[0] == 1, "Unique Perron eigenvector expected")
    r_sym = ns_dm.to_Matrix().T
    # Certify strict positivity of Perron eigenvector (up to overall sign)
    if sym.simplify(r_sym[0, 0]) < 0:
        r_sym = -r_sym
    check(all(sym.simplify(r_sym[i, 0]) > 0 for i in range(20)), "Perron eigenvector not strictly positive!")
    bulk_sym = sym.simplify((r_sym.T * W2_sym * r_sym)[0, 0] / (rho2_sym * (r_sym.T * r_sym)[0, 0]))
    check(sym.simplify(bulk_sym - (4 - 7 * sym.sqrt(5) / 5)) == 0, f"Exact bulk mean mismatch: {bulk_sym}")

    # Exact closed-cap parity differences (D_2, D_3, D_4, D_5) = (10, -40, -120, 400)
    # Build single-belt signed matrices T1_p (shift=+1) and T1_m (shift=-1) and south signed cap col b_col
    T1p_rows = [[sym.Integer(0)]*20 for _ in range(20)]
    for i, u in enumerate(states5):
        for j, v in enumerate(states5):
            p1 = bpar5(u, v, 1)
            if p1 is not None:
                T1p_rows[i][j] = sym.I ** (p1 % 4)
                for phase in range(4):
                    single[4*i + phase, 4*j + (phase + p1) % 4] += 1
    T1p_sym = sym.Matrix(T1p_rows)
    check_five_fold_moments(paths, marked, cycles, single, states5)
    # South cap has reversed orientation relative to north cap, so sign flips: N_+(south) = 5 - N_+(north)
    b_entries = [sum(sym.I ** ((5-phase) % 4) for _, phase in pentagon_caps(u)) for u in states5]
    b_col = sym.Matrix(b_entries)
    # Full labelled signed count for C_{10k}: factor 3 for majority color choice, divide by 6 for S_3 quotient => factor 1/2
    # At k=2 the product uses T1p_sym; at k=3 it uses M1_sym.
    # k=4 (3 belts): a_row * M1_sym * T1p_sym * b_col; k=5 (4 belts): a_row * M1_sym**2 * b_col
    S2 = sym.simplify((a_row * T1p_sym * b_col)[0, 0])
    S3 = sym.simplify((a_row * M1_sym * b_col)[0, 0])
    S4 = sym.simplify((a_row * M1_sym * T1p_sym * b_col)[0, 0])
    S5 = sym.simplify((a_row * M1_sym**2 * b_col)[0, 0])
    # D_k = N_{k mod 2} - N_{(k mod 2)+2}; note sum_{c} i^{N_+(c)} = i^{k mod 2} * 2 * D_k (since 3/6 = 1/2)
    # Check: for k even, N_+ is even => i^{N_+} in {+1,-1}, so (3/6)*S_k = D_k.
    # For k odd, N_+ is odd => i^{N_+} in {+i,-i}, so (3/6)*S_k / i = D_k.
    D2 = sym.simplify(S2 / 2)
    D3 = sym.simplify(S3 / (2 * sym.I))
    D4 = sym.simplify(S4 / 2)
    D5 = sym.simplify(S5 / (2 * sym.I))
    check((D2, D3, D4, D5) == (10, -40, -120, 400), f"Unexpected (D2..D5): {(D2, D3, D4, D5)}")

    # Numerical spectral gap benchmarks on C_30, C_40, C_50 (labeled numerical)
    for k, exp_l2 in [(3, 0.10687), (4, 0.03624), (5, 0.02676)]:
        rk = build_nanotube(5, k)
        _, ik, ck = enumerate_tait_mod_s3(rk)
        ak, clsk = kempe_graph_and_classes(rk, ik, ck)
        l2_num = spectral_gap(ak, clsk[0])
        check(abs(l2_num - exp_l2) < 1e-4, f"C_{10*k} numerical gap mismatch: {l2_num}")
    print("  PASS: 520 windows, exact signed spectrum and cap annihilator, ten-belt fraction 546/1135")
    print("  PASS: graded transfer, four cap closures, four-state moment and bulk mean 4 - 7*sqrt(5)/5")

    # -------------------------------------------------------------------------
    # GROUP 4: Theorem 4.3 (Odd-k 6-fold C_{12k} finite-state induction + volume bound)
    # -------------------------------------------------------------------------
    print("\n[Group 4] Theorem 4.3: Odd-k 6-fold C_{12k} Finite-State Induction & Volume Growth")
    s42_cuts = [v for v in product((1, 2, 3), repeat=6) if v.count(1) == 4 and v.count(2) == 2]

    def cap_pairings(u, color_pairs=((1, 2), (2, 3), (1, 3))):
        res = []
        for c0 in (1, 2, 3):
            if c0 == u[0]: continue
            cyc = [c0]; ok = True
            for j in range(1, 6):
                if cyc[-1] == u[j]: ok = False; break
                cyc.append(6 - u[j] - cyc[-1])
            if not (ok and cyc[-1] != u[0] and cyc[-1] != cyc[0]): continue
            pmap = {}
            for cA, cB in color_pairs:
                ports = [j for j in range(6) if u[j] in (cA, cB)]
                adj_c = {j: [] for j in range(6)}
                for j in range(6):
                    if cyc[j] in (cA, cB):
                        adj_c[j].append((j + 1) % 6); adj_c[(j + 1) % 6].append(j)
                used, pairs = set(), []
                for p in ports:
                    if p in used: continue
                    prv, cur = -1, p
                    while True:
                        nbs = [x for x in adj_c[cur] if x != prv]
                        if not nbs: break
                        prv, cur = cur, nbs[0]
                        if cur in ports: break
                    used.add(p); used.add(cur)
                    pairs.append((min(p, cur), max(p, cur)))
                pmap[(cA, cB)] = tuple(sorted(pairs))
            res.append(pmap)
        return res

    def step_belt_pairing(u, pmap, v, f, sh, color_pairs=((1, 2), (2, 3), (1, 3))):
        lf, rt = f
        npm = {}
        for cA, cB in color_pairs:
            adj = {x: [] for x in range(12)}
            for a, b in pmap[(cA, cB)]: adj[a].append(b); adj[b].append(a)
            for j in range(6):
                if lf[j] in (cA, cB): adj[j].append(6 + j); adj[6 + j].append(j)
                nb = (j + sh) % 6
                if rt[j] in (cA, cB): adj[j].append(6 + nb); adj[6 + nb].append(j)
            bports = {6 + j for j in range(6) if v[j] in (cA, cB)}
            vis, pairs = set(), []
            for p in sorted(bports):
                if p in vis: continue
                prv, cur = -1, p; vis.add(cur)
                while True:
                    nbs = [x for x in adj[cur] if x != prv]
                    if not nbs: break
                    prv, cur = cur, nbs[0]; vis.add(cur)
                    if cur in bports: break
                a, b = p - 6, cur - 6
                pairs.append((min(a, b), max(a, b)))
            for x in range(12):
                check(not (adj[x] and x not in vis), "Internal cycle in non-balanced belt!")
            npm[(cA, cB)] = tuple(sorted(pairs))
        return npm

    def close_and_count(u, pmap, color_pairs=((1, 2), (2, 3), (1, 3))):
        out = []
        for scap in cap_pairings(u, color_pairs):
            counts = Counter()
            for cA, cB in color_pairs:
                ports = [j for j in range(6) if u[j] in (cA, cB)]
                adj = defaultdict(list)
                for a, b in pmap[(cA, cB)]: adj[a].append(b); adj[b].append(a)
                for a, b in scap[(cA, cB)]: adj[a].append(b); adj[b].append(a)
                vis, cycles = set(), []
                for p in ports:
                    if p in vis: continue
                    cyc, cur, prv = [], p, None
                    while cur not in vis:
                        vis.add(cur); cyc.append(cur)
                        nbs = adj[cur]
                        nxt = nbs[0] if nbs[0] != prv else nbs[1]
                        prv, cur = cur, nxt
                    cycles.append(cyc)
                if len(cycles) <= 1: continue
                eff = [cycles[0]] if len(cycles) == 2 else cycles
                for cyc in eff:
                    nu = list(u)
                    for p in cyc: nu[p] = cB if nu[p] == cA else cA
                    counts[tuple(sorted(Counter(nu).values(), reverse=True))] += 1
            out.append(dict(counts))
        return out

    # S_42 recurrence: k=1 == k=3 (6 states)
    st42 = {1: {(u, tuple(sorted(pm.items()))) for u in s42_cuts for pm in cap_pairings(u)}}
    for sk in range(2, 4):
        sh = 1 if (sk % 2 == 0) else -1
        nxt = set()
        for u, pmt in st42[sk - 1]:
            conts = 0
            for v in s42_cuts:
                for f in z1_fillings(6, u, v, sh):
                    conts += 1
                    nxt.add((v, tuple(sorted(step_belt_pairing(u, dict(pmt), v, f, sh).items()))))
            check(conts == 2)
        st42[sk] = nxt
    check(len(st42[1]) == 6 and st42[1] == st42[3])
    for u, pmt in st42[1]:
        res = close_and_count(u, dict(pmt))
        check(len(res) == 1 and res[0] == {(6,): 1, (4, 2): 2, (2, 2, 2): 1})

    # S_6 vertical recurrence: k=2 == k=4 (2 states)
    u6 = (1, 1, 1, 1, 1, 1)
    st6 = {1: {(u6, tuple(sorted(pm.items()))) for pm in cap_pairings(u6, ((1, 2), (1, 3)))}}
    for sk in range(2, 5):
        sh = 1 if (sk % 2 == 0) else -1
        nxt = set()
        for u, pmt in st6[sk - 1]:
            fs = z1_fillings(6, u, u6, sh)
            check(len(fs) == 2)
            for f in fs:
                nxt.add((u6, tuple(sorted(step_belt_pairing(u, dict(pmt), u6, f, sh, ((1, 2), (1, 3))).items()))))
        st6[sk] = nxt
    check(st6[2] == st6[4])
    for u, pmt in st6[3]:
        res = close_and_count(u, dict(pmt), ((1, 2), (1, 3)))
        check(sorted(tuple(sorted(r.items())) for r in res) == [(), (((4, 2), 6),)])
    # Direct k=3 (C_36) exact volume check: vol(S_6)=56, vol(S_42)=96, vol(B_3)=624 (|B_3|=120 < 152 < 624)
    r36 = build_nanotube(6, 3)
    e36_6, i36_6, c36_6 = enumerate_tait_mod_s3(r36)
    a36_6, cls36_6 = kempe_graph_and_classes(r36, i36_6, c36_6)
    check(len(cls36_6) == 1 and len(c36_6) == 152)
    spokes36 = [e36_6.index((j, 6 + j)) for j in range(6)]
    vol_s6 = vol_s42 = vol_b3 = n_b3 = 0
    for idx_c, col in enumerate(c36_6):
        cnts = sorted(Counter(col[ei] for ei in spokes36).values())
        d = len(a36_6[idx_c])
        if cnts == [6]: vol_s6 += d
        elif cnts == [2, 4]: vol_s42 += d
        elif cnts == [2, 2, 2]: vol_b3 += d; n_b3 += 1
        else: raise AssertionError(f"Unexpected spoke profile {cnts}")
    check(vol_s6 == 56 and vol_s42 == 96 and vol_b3 == 624 and n_b3 == 120,
          f"C_36 volumes mismatch: {vol_s6}, {vol_s42}, {vol_b3}, {n_b3}")
    print("  PASS: S_42 (deg 4) & S_6 (0/6 split) induction + direct C_36 volumes (56, 96, 624)")

    # -------------------------------------------------------------------------
    # GROUP 5: Theorem 4.4 (Even-k 6-fold C_{12k} O(1/k) Spectral-Gap Collapse)
    # -------------------------------------------------------------------------
    print("\n[Group 5] Theorem 4.4: Even-k 6-fold C_{12k} 90x90 Matrix & delta = 1636/2251")
    bal90 = sorted(set(permutations((1, 1, 2, 2, 3, 3))))
    check(len(bal90) == 90)
    tp6, tm6 = defaultdict(list), defaultdict(list)
    for i, u in enumerate(bal90):
        for j, v in enumerate(bal90):
            f1 = z1_fillings(6, u, v, 1)
            if f1: tp6[i].append((j, f1[0]))
            f2 = z1_fillings(6, u, v, -1)
            if f2: tm6[i].append((j, f2[0]))

    def has_int_6(u, w, v, f1, f2):
        l1, r1 = f1; l2, r2 = f2
        V = 24; adj = [[] for _ in range(V)]; edges, eidx = [], {}
        def ae(a, b):
            if b < V and a > b: a, b = b, a
            if (a, b) not in eidx: eidx[(a, b)] = len(edges); edges.append((a, b))
            ei = eidx[(a, b)]; adj[a].append((b, ei))
            if b < V: adj[b].append((a, ei))
        for i in range(6):
            ae(i, V+i); ae(i, 6+i); ae(i, 6+(i+1)%6); ae(6+i, 12+i)
            ae(12+i, 18+(i-1)%6); ae(12+i, 18+i); ae(18+i, V+6+i)
        col = [0] * len(edges)
        for i in range(6):
            col[eidx[(i, V+i)]] = u[i]; col[eidx[(i, 6+i)]] = l1[i]; col[eidx[(i, 6+(i+1)%6)]] = r1[i]
            col[eidx[(6+i, 12+i)]] = w[i]; col[eidx[(12+i, 18+(i-1)%6)]] = r2[i]; col[eidx[(12+i, 18+i)]] = l2[i]
            col[eidx[(18+i, V+6+i)]] = v[i]
        for cA, cB in ((1, 2), (2, 3), (1, 3)):
            seen = [False] * V
            for st in range(V):
                if seen[st]: continue
                hb = False; q = deque([st]); seen[st] = True
                while q:
                    x = q.popleft()
                    for nb, ei in adj[x]:
                        if col[ei] == cA or col[ei] == cB:
                            if nb >= V: hb = True
                            elif not seen[nb]: seen[nb] = True; q.append(nb)
                if not hb: return True
        return False

    M90 = np.zeros((90, 90), dtype=np.int64)
    W90 = np.zeros((90, 90), dtype=np.int64)
    for i in range(90):
        for m, f1 in tp6[i]:
            for j, f2 in tm6[m]:
                M90[i, j] += 1
                if has_int_6(bal90[i], bal90[m], bal90[j], f1, f2):
                    W90[i, j] += 1
    M90_2 = M90 @ M90
    M90_3 = M90_2 @ M90
    MWM = M90 @ W90 @ M90
    check(int(M90.sum()) == 8616 and int(W90.sum()) == 5412 and int(M90_2.min()) == 9)
    delta = min(Fraction(int(MWM[i, j]), int(M90_3[i, j])) for i in range(90) for j in range(90) if M90_3[i, j] > 0)
    check(delta == Fraction(1636, 2251), f"delta={delta}")
    # Also check B_{k+2} >= 20 B_k volume growth and 12/12 polar hexagon split
    cap90 = np.array([len(cap_pairings(u)) for u in bal90], dtype=np.int64)
    check(int(cap90.sum()) == 24)
    check(int(sum(cap90[i] for i in range(90) if bal90[i][0] == bal90[i][3])) == 12)
    check(min((M90 @ cap90)[i] // cap90[i] for i in range(90) if cap90[i] > 0) >= 20)
    check(min((M90.T @ cap90)[i] // cap90[i] for i in range(90) if cap90[i] > 0) >= 20)
    # Direct polar-spoke cut check on C_48 (k=4)
    rot48 = build_nanotube(6, 4)
    e48, i48, c48 = enumerate_tait_mod_s3(rot48)
    adj48, cls48 = kempe_graph_and_classes(rot48, i48, c48)
    B48 = cls48[0]
    eidx48 = {e: idx for idx, e in enumerate(e48)}
    sp0, sp3 = eidx48[(0, 6)], eidx48[(3, 9)]
    S48 = {u for u in B48 if c48[u][sp0] == c48[u][sp3]}
    T48 = set(B48) - S48
    volS = sum(len(adj48[u]) for u in S48)
    volT = sum(len(adj48[u]) for u in T48)
    cutST = sum(1 for u in S48 for v in adj48[u] if v in T48)
    max_cd = max(sum(1 for v in adj48[u] if (v in T48) != (u in T48)) for u in B48)
    check({len(S48), len(T48)} == {256, 736} and {volS, volT} == {1808, 6184} and cutST == 464 and max_cd == 4)
    print(f"  PASS: 90x90 sum(M)=8616, sum(W)=5412, delta={delta}, B_{{k+2}}>=20 B_k, C_48 polar cut exact (256/736, 464 edges)")

    # -------------------------------------------------------------------------
    # GROUP 6: Section 5.3 (3-legged puncture examples incl. ALL 28 vertices of C_28(T_d))
    # -------------------------------------------------------------------------
    print("\n[Group 6] Section 5.3: 3-Legged Puncture Multipliers (All 28 vertices of C_28(T_d))")
    def build_prism(m):
        return {i: (m+i, (i+1)%m, (i-1)%m) for i in range(m)} | {m+i: ((i+1)%m+m, i, (i-1)%m+m) for i in range(m)}
    def min_puncture_n3(rot, fv):
        V = len(rot)
        es, _, cs = enumerate_tait_mod_s3(rot, fixed_v=fv)
        mn = V + 1
        for c1 in cs:
            for c2 in cs:
                for perm in ((2, 3, 1), (3, 1, 2)):
                    deg = [0] * V
                    for ei, (u, v) in enumerate(es):
                        if c1[ei] != perm[c2[ei] - 1]: deg[u] += 1; deg[v] += 1
                    mn = min(mn, sum(1 for u in range(V) if u != fv and deg[u] == 3))
                    if mn == 1: return 1
        return mn
    check(min_puncture_n3(K4, 0) == 3)
    for rot_g in (build_prism(4), build_prism(5), build_nanotube(5, 2), build_nanotube(6, 2)):
        check(min_puncture_n3(rot_g, 0) == 1)
    for fv in range(28):
        check(min_puncture_n3(rot28, fv) == 1, f"C_28(T_d) puncture at {fv} != 1")
    print("  PASS: K_4 forces 3; Q_3, Prism_5, C_20, C_24, and all 28 punctures of C_28(T_d) admit 1")

    print("\n" + "=" * 76)
    print(f"ALL 6 VERIFICATION GROUPS PASSED in {time.time() - t0:.2f}s")
    print("=" * 76)


def run_catalogue_spectra(engine_bin: str, plc_file: str, indices: list[str]) -> None:
    """Invoke fullerene_kempe_census --export-kmax and compute numerical lambda_2
    with residual < 1e-10 and tie-rule statistics (min/max over all tied largest components)."""
    cmd = [engine_bin, "--export-kmax", plc_file] + indices
    out = subprocess.check_output(cmd, text=True)
    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
    i = 0
    while i < len(lines):
        if not lines[i].startswith("GRAPH "):
            i += 1; continue
        gmeta = dict(tok.split("=") for tok in lines[i].split()[1:])
        idx = int(gmeta["idx"]); V = int(gmeta["V"]); tmod6 = int(gmeta["T_mod6"])
        kmax = int(gmeta["Kmax"]); tied = int(gmeta["tied"])
        i += 1
        comp_gaps = []
        for _ in range(tied):
            cmeta = dict(tok.split("=") for tok in lines[i].split()[1:])
            pi = int(cmeta["pi"]); n = int(cmeta["n"]); m = int(cmeta["m"])
            diam = int(cmeta["diam"]); nb = int(cmeta["bridges"]); na = int(cmeta["art"])
            i += 1
            etoks = lines[i].split()[1:]
            i += 1
            if n <= 1:
                comp_gaps.append((pi, n, diam, nb, na, float("nan"), 0.0, float("nan"), 0, 0, 0))
                continue
            u = np.array([int(etoks[2*k]) for k in range(m)], dtype=np.int64)
            v = np.array([int(etoks[2*k+1]) for k in range(m)], dtype=np.int64)
            rr = np.concatenate([u, v]); cc = np.concatenate([v, u])
            A = sp.csr_matrix((np.ones(len(rr), dtype=np.float64), (rr, cc)), shape=(n, n))
            degs = np.asarray(A.sum(axis=1)).ravel()
            inv_sd = sp.diags(1.0 / np.sqrt(degs))
            L = sp.eye(n, format="csr") - inv_sd @ A @ inv_sd
            if n <= 200:
                evals, evecs = la.eigh(L.toarray())
                lam2 = float(evals[1]); vec2 = evecs[:, 1]
            else:
                evals, evecs = spla.eigsh(L, k=2, sigma=-1e-5, which="LM", tol=1e-12)
                ord_e = np.argsort(evals)
                lam2 = float(evals[ord_e[1]]); vec2 = evecs[:, ord_e[1]]
            res = float(np.linalg.norm(L @ vec2 - lam2 * vec2))
            check(res < 1e-10, f"Eigenpair residual {res:.2e} >= 1e-10 on idx={idx}")
            # Fiedler sweep-cut conductance upper bound
            fvec = vec2 / np.sqrt(degs)
            order_v = np.argsort(fvec)
            tot_vol = int(degs.sum())
            adj_l = [[] for _ in range(n)]
            for ku, kv in zip(u, v):
                adj_l[int(ku)].append(int(kv)); adj_l[int(kv)].append(int(ku))
            in_S = [False] * n
            vol_S = 0; cut_e = 0
            best_phi = 1e9; best_cut = 0; best_sz = 0; best_vol = 0
            for step_i, node in enumerate(order_v[:-1]):
                in_S[node] = True
                vol_S += int(degs[node])
                for nb_v in adj_l[node]:
                    if in_S[nb_v]: cut_e -= 1
                    else: cut_e += 1
                mvol = min(vol_S, tot_vol - vol_S)
                if mvol > 0:
                    phi_c = cut_e / mvol
                    if phi_c < best_phi:
                        best_phi = phi_c; best_cut = cut_e; best_vol = mvol
                        best_sz = (step_i + 1) if vol_S <= tot_vol - vol_S else (n - step_i - 1)
            comp_gaps.append((pi, n, diam, nb, na, lam2, res, best_phi, best_cut, best_sz, best_vol))
        valid_gaps = [g[5] for g in comp_gaps if not math.isnan(g[5])]
        lam2_min = min(valid_gaps) if valid_gaps else float("nan")
        lam2_max = max(valid_gaps) if valid_gaps else float("nan")
        detail = ", ".join(
            f"pi={pi}:lam2={l2:.12f}(diam={dm},br={nb},art={na},sweep={bc}/{bv}[n={bs}],res={rs:.1e})"
            for pi, _, dm, nb, na, l2, rs, bp, bc, bs, bv in comp_gaps
        )
        print(f"C_{V}#{idx:<4d} |T|/6={tmod6:<5d} |Kmax|={kmax:<5d} tied={tied} "
              f"lam2_min={lam2_min:.12f} lam2_max={lam2_max:.12f} | {detail}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Check six groups of parity-tunneling certificates.")
    parser.add_argument("--catalogue-spectra", nargs="+", metavar="ARG",
                        help="compute spectra with ENGINE PLANAR_CODE [ATLAS_INDEX ...] (1-based)")
    args = parser.parse_args()
    if args.catalogue_spectra is not None:
        if len(args.catalogue_spectra) < 2:
            parser.error("--catalogue-spectra requires an engine and a planar-code file")
        engine, catalogue, *indices = args.catalogue_spectra
        run_catalogue_spectra(engine, catalogue, indices)
    else:
        main()
