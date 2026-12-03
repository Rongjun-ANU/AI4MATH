#!/usr/bin/env python3
"""
Complete Independent Verification Suite for:
"Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic Graphs and Fullerenes"
Authors: Gemini 4 Neon, GPT 6.2 Astra and Igniz

Zero external dependencies (Python 3 standard library only).
Every closed plane cubic graph carries an explicit CCW rotation system verified
against Euler's formula (V - E + F = 2) before any coloring/parity computation.

Verifies every finite claim and inductive lemma in the manuscript:
  1. Theorem 4.1 (C_20: 10 tetrahedra, 20/20/5 split at 15/12/18 edges, R_2 = K_5 + K_5)
  2. Single-triangle insertion on C_20 (V=22, E=33, F=13, chi=2, pi=3)
  3. Proposition 4.2 (C_28(T_d): K_0 = K_1 vee 3K_3 at pi=0, K_1 size 20 at pi=2, histogram)
  4. Theorem 5.1 (5-fold C_{10k}: k=3,4,5 + ALL FOUR finite lemmas A, B, C, D,
     including Cap_3 18-edge [1,1,2,2] multigraph vs 20-edge K_4-subdivision)
  5. Theorem 5.2 (6-fold C_{12k}: k=2,3,4 + ALL general-k transfer & induction lemmas:
     sector conservation, (4,2)->(6,0,0) direct Kempe swaps, Cap_2/Cap_3^(6) on all 5
     orbits of (2,2,2), Z_2^(6)-flip connectivity on all 5 orbits, south Cap_2^(6)
     36-state connectivity, and period-2 odd-k Kempe & even-k n_3=4 2-belt units)
  6. Section 6.4 (2K_4 2-edge-cut counterexample, Q_3 #_4 P_5 heterogeneous lambda_c=4
     counterexample, both gluings of C_20 #_4 C_20, and all 3 edge orbits x 2 gluings
     of C_28(T_d) #_4 C_28(T_d))
"""

from collections import Counter, defaultdict, deque
from itertools import permutations, product
import math
import time

EVEN_PERMS = {(1, 2, 3), (2, 3, 1), (3, 1, 2)}
ALL_S3 = list(permutations((1, 2, 3)))

def check(cond, msg="Verification check failed"):
    """Always-active runtime verification check (never disabled under python3 -O)."""
    if not cond:
        raise AssertionError(msg)


# =============================================================================
# 1. Core Planar Cubic Graph & Tait-Coloring Engine
# =============================================================================

def verify_plane_cubic(rot, name="graph", expect_fullerene=False):
    verts = sorted(rot.keys())
    V = len(verts)
    check(verts == list(range(V)), f"{name}: vertices must be 0..{V-1}")
    edges = set()
    for u in verts:
        nbrs = rot[u]
        check(len(nbrs) == 3 and len(set(nbrs)) == 3, f"{name}: non-simple cubic at {u}")
        for v in nbrs:
            check(v != u and u in rot[v], f"{name}: invalid edge ({u},{v})")
            edges.add((min(u, v), max(u, v)))
    E = len(edges)
    check(2 * E == 3 * V)
    visited = set()
    faces = []
    for u in verts:
        for v in rot[u]:
            if (u, v) in visited:
                continue
            face = []
            cu, cv = u, v
            while (cu, cv) not in visited:
                visited.add((cu, cv))
                face.append(cu)
                nbrs = rot[cv]
                cu, cv = cv, nbrs[(nbrs.index(cu) + 1) % 3]
            faces.append(face)
    F = len(faces)
    check(V - E + F == 2, f"{name}: non-planar! V={V}, E={E}, F={F}, chi={V-E+F}")
    fs = Counter(len(f) for f in faces)
    if expect_fullerene:
        check(set(fs.keys()).issubset({5, 6}) and fs[5] == 12 and fs[6] == V // 2 - 10)
    return V, E, F, fs


def edge_list_from_rot(rot):
    return [(u, v) for u in sorted(rot) for v in rot[u] if u < v]


def enumerate_tait_colorings_mod_s3(rot, fixed_vertex=0):
    V = len(rot)
    edges = edge_list_from_rot(rot)
    E = len(edges)
    eidx = {e: i for i, e in enumerate(edges)}
    inc = [[eidx[(min(u, v), max(u, v))] for v in rot[u]] for u in range(V)]

    order, seen, q = [], {fixed_vertex}, deque([fixed_vertex])
    while q:
        u = q.popleft()
        order.append(u)
        for v in rot[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)

    col, used, rem = [0] * E, [0] * V, [3] * V

    def assign(ei, c):
        u, v = edges[ei]
        bit = 1 << c
        if (used[u] & bit) or (used[v] & bit):
            return False
        col[ei] = c
        used[u] |= bit
        used[v] |= bit
        rem[u] -= 1
        rem[v] -= 1
        return True

    def unassign(ei, c):
        u, v = edges[ei]
        bit = 1 << c
        col[ei] = 0
        used[u] ^= bit
        used[v] ^= bit
        rem[u] += 1
        rem[v] += 1

    for idx_v, ei in enumerate(inc[fixed_vertex]):
        if not assign(ei, idx_v + 1): raise RuntimeError('Initial color assignment failed')

    sols = []

    def bt():
        forced = []
        changed = True
        while changed:
            changed = False
            for u in order:
                if rem[u] == 1:
                    mm = 14 ^ used[u]
                    c = 1 if mm == 2 else (2 if mm == 4 else 3)
                    for ei in inc[u]:
                        if col[ei] == 0:
                            if not assign(ei, c):
                                for fei, fc in reversed(forced):
                                    unassign(fei, fc)
                                return
                            forced.append((ei, c))
                            changed = True
                            break
        bei = -1
        for u in order:
            if rem[u] == 2:
                for ei in inc[u]:
                    if col[ei] == 0:
                        bei = ei
                        break
                if bei != -1:
                    break
        if bei == -1:
            for ei in range(E):
                if col[ei] == 0:
                    bei = ei
                    break
        if bei == -1:
            sols.append(tuple(col))
            for fei, fc in reversed(forced):
                unassign(fei, fc)
            return
        u, v = edges[bei]
        avail = 14 ^ (used[u] | used[v])
        for c in (1, 2, 3):
            if avail & (1 << c):
                if assign(bei, c):
                    bt()
                    unassign(bei, c)
        for fei, fc in reversed(forced):
            unassign(fei, fc)

    bt()
    for c in sols:
        vigneron_signs_and_parity(rot, inc, c)
    return edges, inc, sols


def vigneron_signs_and_parity(rot, inc, coloring):
    V = len(rot)
    signs = [1 if (coloring[inc[u][0]], coloring[inc[u][1]], coloring[inc[u][2]]) in EVEN_PERMS else -1 for u in range(V)]
    np = sum(1 for s in signs if s == 1)
    nm = V - np
    check((np - nm) % 4 == 0 and np % 2 == (V // 2) % 2)
    return np, nm, np % 4, signs


def canonicalize_coloring(inc, coloring, fixed_vertex=0):
    c0, c1, c2 = coloring[inc[fixed_vertex][0]], coloring[inc[fixed_vertex][1]], coloring[inc[fixed_vertex][2]]
    inv = [0, 0, 0, 0]
    inv[c0], inv[c1], inv[c2] = 1, 2, 3
    return tuple(inv[c] for c in coloring)


def kempe_graph_and_classes(rot, edges, inc, colorings, fixed_vertex=0):
    V = len(rot)
    col_to_id = {c: i for i, c in enumerate(colorings)}
    N = len(colorings)
    adj = [set() for _ in range(N)]
    spectra = []
    for idx, c in enumerate(colorings):
        spec = []
        for cA, cB in ((1, 2), (2, 3), (1, 3)):
            seen_v = [False] * V
            for start in range(V):
                if seen_v[start]:
                    continue
                cyc_e, curr, prev_e = [], start, -1
                while not seen_v[curr]:
                    seen_v[curr] = True
                    for ei, nb in zip(inc[curr], rot[curr]):
                        if ei != prev_e and (c[ei] == cA or c[ei] == cB):
                            cyc_e.append(ei)
                            prev_e = ei
                            curr = nb
                            break
                spec.append(len(cyc_e))
                nc = list(c)
                for ei in cyc_e:
                    nc[ei] = cB if nc[ei] == cA else cA
                j = col_to_id[canonicalize_coloring(inc, nc, fixed_vertex=fixed_vertex)]
                if j != idx:
                    adj[idx].add(j)
                    adj[j].add(idx)
        spectra.append(tuple(sorted(spec)))
    vis, classes = [False] * N, []
    for i in range(N):
        if not vis[i]:
            comp, q = [], deque([i])
            vis[i] = True
            while q:
                u = q.popleft()
                comp.append(u)
                for w in adj[u]:
                    if not vis[w]:
                        vis[w] = True
                        q.append(w)
            classes.append(sorted(comp))
    classes.sort(key=lambda cl: (-len(cl), cl[0]))
    return adj, classes, spectra


def pairwise_branching(V, edges, c1, c2):
    best_n3, best_e, best_supp, all_n3 = V + 1, len(edges) + 1, None, []
    for perm in ALL_S3:
        deg = [0] * V
        supp = []
        for ei, (u, v) in enumerate(edges):
            if c1[ei] != perm[c2[ei] - 1]:
                deg[u] += 1
                deg[v] += 1
                supp.append((u, v))
        n3 = sum(1 for d in deg if d == 3)
        ec = len(supp)
        all_n3.append(n3)
        if n3 < best_n3 or (n3 == best_n3 and ec < best_e):
            best_n3, best_e, best_supp = n3, ec, supp
    return best_n3, best_e, all_n3, best_supp


def suppress_degree2_skeleton(support_edges):
    adj = defaultdict(list)
    for u, v in support_edges:
        adj[u].append(v)
        adj[v].append(u)
    v3 = {v for v, nbrs in adj.items() if len(nbrs) == 3}
    visited_dir, pair_counts = set(), Counter()
    for start in v3:
        for nxt in adj[start]:
            if (start, nxt) in visited_dir:
                continue
            prev, curr = start, nxt
            first_dir = (prev, curr)
            while curr not in v3:
                n0, n1 = adj[curr]
                prev, curr = curr, (n1 if n0 == prev else n0)
            visited_dir.add(first_dir)
            visited_dir.add((curr, prev))
            a, b = (start, curr) if start < curr else (curr, start)
            pair_counts[(a, b)] += 1
    return sorted(pair_counts.values())


def trace_branch_lengths(support_edges):
    """Trace all branches between vertices of V_3(H) in H = supp(c1 + c2); return sorted branch lengths."""
    adj = defaultdict(list)
    for u, v in support_edges:
        adj[u].append(v)
        adj[v].append(u)
    v3 = {v for v, nbrs in adj.items() if len(nbrs) == 3}
    visited_dir = set()
    lengths = []
    for start in v3:
        for nxt in adj[start]:
            if (start, nxt) in visited_dir:
                continue
            prev, curr = start, nxt
            first_dir = (prev, curr)
            length = 1
            while curr not in v3:
                n0, n1 = adj[curr]
                prev, curr = curr, (n1 if n0 == prev else n0)
                length += 1
            visited_dir.add(first_dir)
            visited_dir.add((curr, prev))
            lengths.append(length)
    return sorted(lengths)


def compute_beta_thresholds(V, edges, colorings, classes, class_pis=None):
    K = len(classes)
    if K <= 1:
        return 0, 0, {}
    class_dist = {}
    for i in range(K):
        for j in range(i + 1, K):
            lb = 4 if (class_pis is not None and class_pis[i] != class_pis[j]) else 2
            best_n3, best_e = V + 1, len(edges) + 1
            stopped_early = False
            for ci in classes[i]:
                for cj in classes[j]:
                    n3, ec, _, _ = pairwise_branching(V, edges, colorings[ci], colorings[cj])
                    if n3 < best_n3 or (n3 == best_n3 and ec < best_e):
                        best_n3, best_e = n3, ec
                    if class_pis is not None and best_n3 <= lb:
                        stopped_early = True
                        break
                if stopped_early:
                    break
            # When stopping early on the n_3 lower bound, do not report an uncertified minimum edge count
            class_dist[(i, j)] = (best_n3, None if stopped_early else best_e)
    beta_min = min(d[0] for d in class_dist.values())
    parent = list(range(K))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    beta_conn = 0
    for (i, j), (n3, _) in sorted(class_dist.items(), key=lambda kv: kv[1][0]):
        ri, rj = find(i), find(j)
        if ri != rj:
            parent[ri] = rj
            beta_conn = max(beta_conn, n3)
    return beta_min, beta_conn, class_dist


# =============================================================================
# 2. Graph Constructors
# =============================================================================

def build_nanotube(w, k):
    check(k >= 2)
    L = 2 * k
    rot = {}
    def v(r, i): return w * r + (i % w)
    for r in range(L):
        for i in range(w):
            u = v(r, i)
            if r == 0:
                rot[u] = (v(1, i), v(0, i + 1), v(0, i - 1))
            elif r == L - 1:
                rot[u] = (v(L - 2, i), v(L - 1, i - 1), v(L - 1, i + 1))
            elif r % 2 == 1:
                if ((r - 1) // 2) % 2 == 0:
                    rot[u] = (v(r - 1, i), v(r + 1, i), v(r + 1, i + 1))
                else:
                    rot[u] = (v(r - 1, i), v(r + 1, i - 1), v(r + 1, i))
            else:
                if ((r - 2) // 2) % 2 == 0:
                    rot[u] = (v(r - 1, i - 1), v(r + 1, i), v(r - 1, i))
                else:
                    rot[u] = (v(r - 1, i), v(r + 1, i), v(r - 1, i + 1))
    verify_plane_cubic(rot, name=f"C_{2*w*k}", expect_fullerene=True)
    return rot


def build_c28_td():
    T = [(1., 1., 1.), (1., -1., -1.), (-1., 1., -1.), (-1., -1., 1.)]
    add = lambda a, b: (a[0]+b[0], a[1]+b[1], a[2]+b[2])
    sub = lambda a, b: (a[0]-b[0], a[1]-b[1], a[2]-b[2])
    mul = lambda s, a: (s*a[0], s*a[1], s*a[2])
    dot = lambda a, b: a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
    cross = lambda a, b: (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
    norm = lambda a: mul(1.0 / math.sqrt(dot(a, a)), a)

    coords, vid, nxt_id = {}, {}, 0
    for i in range(4):
        vid[("A", i)] = nxt_id; coords[nxt_id] = norm(T[i]); nxt_id += 1
    for m in range(4):
        o = [x for x in range(4) if x != m]
        ctr = mul(1/3, add(add(T[o[0]], T[o[1]]), T[o[2]]))
        for a in o:
            vid[("P", m, a)] = nxt_id; coords[nxt_id] = norm(add(mul(0.55, ctr), mul(0.45, T[a]))); nxt_id += 1
        for i1 in range(3):
            for i2 in range(i1 + 1, 3):
                a, b = o[i1], o[i2]
                mid = mul(0.5, add(T[a], T[b]))
                vid[("Q", m, min(a, b), max(a, b))] = nxt_id
                coords[nxt_id] = norm(add(mul(0.55, ctr), mul(0.45, mid)))
                nxt_id += 1
    adj = defaultdict(list)
    def add_e(k1, k2):
        u, v = vid[k1], vid[k2]; adj[u].append(v); adj[v].append(u)
    for a in range(4):
        for m in range(4):
            if m != a: add_e(("A", a), ("P", m, a))
    for m in range(4):
        o = [x for x in range(4) if x != m]
        for i1 in range(3):
            for i2 in range(i1 + 1, 3):
                a, b = o[i1], o[i2]
                qk = ("Q", m, min(a, b), max(a, b))
                add_e(("P", m, a), qk); add_e(("P", m, b), qk)
    for a in range(4):
        for b in range(a + 1, 4):
            m1, m2 = [x for x in range(4) if x not in (a, b)]
            add_e(("Q", m1, a, b), ("Q", m2, a, b))
    rot = {}
    for u in range(28):
        p = coords[u]
        e1 = norm(sub(coords[adj[u][0]], mul(dot(coords[adj[u][0]], p), p)))
        e2 = cross(p, e1)
        rot[u] = tuple(sorted(adj[u], key=lambda w: math.atan2(dot(sub(coords[w], p), e2), dot(sub(coords[w], p), e1))))
    verify_plane_cubic(rot, name="C_28(T_d)", expect_fullerene=True)
    return rot


def build_prism(m):
    rot = {}
    for i in range(m):
        rot[i] = (m + i, (i + 1) % m, (i - 1) % m)
        rot[m + i] = ((i + 1) % m + m, i, (i - 1) % m + m)
    verify_plane_cubic(rot, name=f"Prism_{m}")
    return rot


def single_triangle_insert(rot, v):
    V = len(rot)
    us = rot[v]
    old_to_new, nxt = {}, 0
    for x in range(V):
        if x != v:
            old_to_new[x] = nxt; nxt += 1
    ts = (nxt, nxt + 1, nxt + 2)
    new_rot = {}
    for x in range(V):
        if x == v: continue
        new_rot[old_to_new[x]] = tuple(ts[us.index(x)] if y == v else old_to_new[y] for y in rot[x])
    for i in range(3):
        new_rot[ts[i]] = (old_to_new[us[i]], ts[(i + 1) % 3], ts[(i - 1) % 3])
    return new_rot


def build_4cut_gluing(rot1, e1, rot2, e2, split_pairs=False):
    def open_bnd(rot, u, v):
        nu, nv = rot[u], rot[v]
        iu, iv = nu.index(v), nv.index(u)
        return [(nu[(iu+1)%3], u), (nu[(iu+2)%3], u), (nv[(iv+1)%3], v), (nv[(iv+2)%3], v)]
    u1, v1 = e1; u2, v2 = e2
    bnd1, bnd2 = open_bnd(rot1, u1, v1), open_bnd(rot2, u2, v2)
    map1, map2, nxt = {}, {}, 0
    for x in sorted(rot1):
        if x not in (u1, v1): map1[x] = nxt; nxt += 1
    for x in sorted(rot2):
        if x not in (u2, v2): map2[x] = nxt; nxt += 1
    rev2 = list(reversed(bnd2))
    if split_pairs: rev2 = rev2[1:] + rev2[:1]
    rep1, rep2 = {}, {}
    for (x1, o1), (x2, o2) in zip(bnd1, rev2):
        rep1[(x1, o1)] = map2[x2]; rep2[(x2, o2)] = map1[x1]
    new_rot = {}
    for x in sorted(rot1):
        if x not in (u1, v1):
            new_rot[map1[x]] = tuple(rep1[(x, y)] if y in (u1, v1) else map1[y] for y in rot1[x])
    for x in sorted(rot2):
        if x not in (u2, v2):
            new_rot[map2[x]] = tuple(rep2[(x, y)] if y in (u2, v2) else map2[y] for y in rot2[x])
    return new_rot


# =============================================================================
# 3. Nanotube Belt & Cap Helpers (5-fold & 6-fold)
# =============================================================================

def z1_fillings(w, u, v, shift=1):
    sols = []
    for c0 in (c for c in (1, 2, 3) if c != u[0]):
        left, right = [0] * w, [0] * w
        left[0] = c0
        ok = True
        for step in range(w):
            i = (step * shift) % w
            if left[i] == u[i]: ok = False; break
            right[i] = 6 - u[i] - left[i]
            j = (i + shift) % w
            if right[i] == v[j]: ok = False; break
            nl = 6 - v[j] - right[i]
            if left[j] == 0: left[j] = nl
            elif left[j] != nl: ok = False; break
        if ok:
            sols.append((tuple(left), tuple(right)))
    return sols


def verify_cap(w, L, target_boundary):
    R = 2 * L + 1
    V = w * R
    def v(r, i): return w * r + (i % w)
    rot = {}
    for r in range(R):
        for i in range(w):
            u = v(r, i)
            if r == 0: rot[u] = (v(1, i), v(0, i + 1), v(0, i - 1))
            elif r % 2 == 1:
                if ((r - 1) // 2) % 2 == 0: rot[u] = (v(r - 1, i), v(r + 1, i), v(r + 1, i + 1))
                else: rot[u] = (v(r - 1, i), v(r + 1, i - 1), v(r + 1, i))
            else:
                out_v = (V + i) if (r == R - 1) else v(r + 1, i)
                if ((r - 2) // 2) % 2 == 0: rot[u] = (v(r - 1, i - 1), out_v, v(r - 1, i))
                else: rot[u] = (v(r - 1, i), out_v, v(r - 1, i + 1))
    edges = [(u, nb) for u in range(V) for nb in rot[u] if nb >= V or u < nb]
    E = len(edges)
    eidx = {e: i for i, e in enumerate(edges)}
    inc = [[eidx[(u, nb) if (nb >= V or u < nb) else (nb, u)] for nb in rot[u]] for u in range(V)]
    col, used, rem = [0] * E, [0] * V, [3] * V
    def assign(ei, c):
        u, nb = edges[ei]; b = 1 << c
        if (used[u] & b) or (nb < V and (used[nb] & b)): return False
        col[ei] = c; used[u] |= b; rem[u] -= 1
        if nb < V: used[nb] |= b; rem[nb] -= 1
        return True
    def unassign(ei, c):
        u, nb = edges[ei]; b = 1 << c
        col[ei] = 0; used[u] ^= b; rem[u] += 1
        if nb < V: used[nb] ^= b; rem[nb] += 1
    for i in range(w):
        if not assign(eidx[(v(R - 1, i), V + i)], target_boundary[i]): raise RuntimeError('Boundary assignment failed')
    sols = []
    order = list(range(V - 1, -1, -1))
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
        bei = -1
        for u in order:
            if rem[u] == 2:
                for ei in inc[u]:
                    if col[ei] == 0: bei = ei; break
                if bei != -1: break
        if bei == -1:
            for ei in range(E):
                if col[ei] == 0: bei = ei; break
        if bei == -1:
            sols.append(tuple(col))
            for fei, fc in reversed(forced): unassign(fei, fc)
            return
        u, nb = edges[bei]
        av = 14 ^ (used[u] | (used[nb] if nb < V else 0))
        for c in (1, 2, 3):
            if av & (1 << c):
                if assign(bei, c): bt(); unassign(bei, c)
        for fei, fc in reversed(forced): unassign(fei, fc)
    bt()
    parities = [sum(1 for u in range(V) if (c[inc[u][0]], c[inc[u][1]], c[inc[u][2]]) in EVEN_PERMS) % 4 for c in sols]
    c2id = {c: i for i, c in enumerate(sols)}
    adj = [set() for _ in range(len(sols))]
    for idx, c in enumerate(sols):
        for cA, cB in ((1, 2), (2, 3), (1, 3)):
            seen = [False] * V
            for start in range(V):
                if seen[start]: continue
                ce, hb, q = [], False, deque([start])
                seen[start] = True
                while q:
                    x = q.popleft()
                    for ei, nb in zip(inc[x], rot[x]):
                        if c[ei] == cA or c[ei] == cB:
                            if nb >= V: hb = True
                            else:
                                if x < nb: ce.append(ei)
                                if not seen[nb]: seen[nb] = True; q.append(nb)
                if not hb and ce:
                    nc = list(c)
                    for ei in ce: nc[ei] = cB if nc[ei] == cA else cA
                    j = c2id[tuple(nc)]
                    if j != idx: adj[idx].add(j); adj[j].add(idx)
    vis, classes = [False] * len(sols), []
    for i in range(len(sols)):
        if not vis[i]:
            comp, q = [], deque([i])
            vis[i] = True
            while q:
                x = q.popleft(); comp.append(x)
                for y in adj[x]:
                    if not vis[y]: vis[y] = True; q.append(y)
            classes.append(comp)
    return V, edges, sols, parities, classes


def z2_flip_connectivity(w, pool, v_bot):
    V = 4 * w
    adj = [[] for _ in range(V)]
    edges, eidx = [], {}
    def add_e(a, b):
        if b < V and a > b: a, b = b, a
        if (a, b) not in eidx:
            eidx[(a, b)] = len(edges); edges.append((a, b))
        ei = eidx[(a, b)]
        adj[a].append((b, ei))
        if b < V: adj[b].append((a, ei))
    for i in range(w):
        add_e(i, V + i); add_e(i, w + i); add_e(i, w + (i + 1) % w)
        add_e(w + i, 2 * w + i)
        add_e(2 * w + i, 3 * w + (i - 1) % w); add_e(2 * w + i, 3 * w + i)
        add_e(3 * w + i, V + w + i)
    mids = [wm for wm in pool if z1_fillings(w, wm, v_bot, shift=-1)]
    by_u = defaultdict(list)
    for wm in mids:
        l2, r2 = z1_fillings(w, wm, v_bot, shift=-1)[0]
        for u in pool:
            f1 = z1_fillings(w, u, wm, shift=1)
            if not f1: continue
            l1, r1 = f1[0]
            col = [0] * len(edges)
            for i in range(w):
                col[eidx[(i, V + i)]] = u[i]
                col[eidx[(i, w + i)]] = l1[i]
                col[eidx[(i, w + (i + 1) % w)]] = r1[i]
                col[eidx[(w + i, 2 * w + i)]] = wm[i]
                col[eidx[(2 * w + i, 3 * w + (i - 1) % w)]] = r2[i]
                col[eidx[(2 * w + i, 3 * w + i)]] = l2[i]
                col[eidx[(3 * w + i, V + w + i)]] = v_bot[i]
            by_u[u].append((wm, tuple(col)))
    flip = defaultdict(set)
    for u, items in by_u.items():
        if len(items) <= 1: continue
        c2w = {col: wm for wm, col in items}
        for wm, col in items:
            for cA, cB in ((1, 2), (2, 3), (1, 3)):
                seen = [False] * V
                for start in range(V):
                    if seen[start]: continue
                    ce, hb, q = [], False, deque([start])
                    seen[start] = True
                    while q:
                        x = q.popleft()
                        for nb, ei in adj[x]:
                            if col[ei] == cA or col[ei] == cB:
                                if nb >= V: hb = True
                                else:
                                    if x < nb: ce.append(ei)
                                    if not seen[nb]: seen[nb] = True; q.append(nb)
                    if not hb and ce:
                        nc = list(col)
                        for ei in ce: nc[ei] = cB if nc[ei] == cA else cA
                        wm2 = c2w[tuple(nc)]
                        if wm2 != wm: flip[wm].add(wm2); flip[wm2].add(wm)
    vis, comps = set(), []
    for nd in mids:
        if nd not in vis:
            comp, q = [], deque([nd])
            vis.add(nd)
            while q:
                x = q.popleft(); comp.append(x)
                for y in flip[x]:
                    if y not in vis: vis.add(y); q.append(y)
            comps.append(len(comp))
    return len(mids), comps


def check_6fold_2belt_unit(uA, wA, vA, uB, wB, vB):
    """Verify internal n_3 = 0 on the 2-belt repeating unit (shift=-1 then shift=+1)."""
    f1A = z1_fillings(6, uA, wA, shift=-1)
    f2A = z1_fillings(6, wA, vA, shift=1)
    f1B = z1_fillings(6, uB, wB, shift=-1)
    f2B = z1_fillings(6, wB, vB, shift=1)
    check(f1A and f2A and f1B and f2B)
    best_n3 = 99
    for (l1A, r1A) in f1A:
        for (l2A, r2A) in f2A:
            for (l1B, r1B) in f1B:
                for (l2B, r2B) in f2B:
                    n3 = 0
                    for i in range(6):
                        d0 = (uA[i]!=uB[i]) + (l1A[i]!=l1B[i]) + (r1A[i]!=r1B[i])
                        d1 = (l1A[i]!=l1B[i]) + (r1A[(i+1)%6]!=r1B[(i+1)%6]) + (wA[i]!=wB[i])
                        d2 = (wA[i]!=wB[i]) + (l2A[i]!=l2B[i]) + (r2A[i]!=r2B[i])
                        d3 = (l2A[i]!=l2B[i]) + (r2A[(i-1)%6]!=r2B[(i-1)%6]) + (vA[i]!=vB[i])
                        n3 += (d0==3) + (d1==3) + (d2==3) + (d3==3)
                    best_n3 = min(best_n3, n3)
    return best_n3


# =============================================================================
# 4. Main Verification Suite
# =============================================================================


def enumerate_plane_automorphisms(rot):
    """
    Enumerate all automorphisms of a connected 3-regular plane graph via directed-edge propagation:
    orientation-preserving (rot-preserving) and orientation-reversing (rot-reversing).
    Returns (orient_preserving_list, orient_reversing_list), where each aut is a tuple of length V.
    """
    V = len(rot)
    u0, v0 = 0, rot[0][0]
    pres, rev = [], []
    for reverse in (False, True):
        for tu in range(V):
            for tv in rot[tu]:
                phi = [-1] * V
                phi[u0] = tu
                phi[v0] = tv
                q = deque([(u0, v0), (v0, u0)])
                ok = True
                while q and ok:
                    a, b = q.popleft()
                    pa, pb = phi[a], phi[b]
                    na, npa = rot[a], rot[pa]
                    ia, ipa = na.index(b), npa.index(pb)
                    for step in (1, 2):
                        c = na[(ia + step) % 3]
                        pc = npa[(ipa - step) % 3] if reverse else npa[(ipa + step) % 3]
                        if phi[c] == -1:
                            phi[c] = pc
                            q.append((a, c))
                            q.append((c, a))
                        elif phi[c] != pc:
                            ok = False
                            break
                if ok and -1 not in phi and len(set(phi)) == V:
                    # Verify full adjacency preservation
                    if all(phi[y] in rot[phi[x]] for x in range(V) for y in rot[x]):
                        (rev if reverse else pres).append(tuple(phi))
    return pres, rev


def all_pairs_shortest_paths(rot):
    V = len(rot)
    dist = [[999] * V for _ in range(V)]
    for s in range(V):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in rot[u]:
                if dist[s][v] == 999:
                    dist[s][v] = dist[s][u] + 1
                    q.append(v)
    return dist

def main():
    t0 = time.time()
    print("=" * 74)
    print("COMPLETE INDEPENDENT VERIFICATION SUITE — TAIT-COLORING RECONFIGURATION")
    print("=" * 74)

    # [1] Theorem 4.1: C_20
    print("\n[1] Theorem 4.1: Dodecahedron C_20")
    rot_20 = build_nanotube(5, 2)
    e20, i20, c20 = enumerate_tait_colorings_mod_s3(rot_20)
    check(len(c20) == 10)
    tets = []
    for c in c20:
        np, nm, pi, signs = vigneron_signs_and_parity(rot_20, i20, c)
        check({np, nm} == {4, 16} and pi == 0)
        ms = 1 if np == 4 else -1
        tets.append(frozenset(u for u, s in enumerate(signs) if s == ms))
    check(len(set(tets)) == 10)
    _, cls20, _ = kempe_graph_and_classes(rot_20, e20, i20, c20)
    check(len(cls20) == 10)
    pstats = Counter()
    for a in range(10):
        for b in range(a + 1, 10):
            n3, ec, _, supp = pairwise_branching(20, e20, c20[a], c20[b])
            inter = len(tets[a] & tets[b])
            pstats[(n3, ec, inter)] += 1
            if n3 == 2 and ec == 15 and inter == 0:
                blens = trace_branch_lengths(supp)
                check(blens == [5, 5, 5] and sum(blens) == 15, f"Unexpected Theta branch lengths: {blens}")
            elif n3 == 4 and ec == 18 and inter == 0:
                blens = trace_branch_lengths(supp)
                check(blens == [3, 3, 3, 3, 3, 3] and sum(blens) == 18, f"Unexpected antipodal branch lengths: {blens}")
    check(pstats[(2, 15, 0)] == 20 and pstats[(4, 12, 1)] == 20 and pstats[(4, 18, 0)] == 5)
    # Verify the 10 minority-sign sets are precisely the 10 inscribed regular tetrahedra (all 4-sets of pairwise dist 3)
    dist20 = all_pairs_shortest_paths(rot_20)
    inscribed_tets = set()
    for a in range(20):
        for b in range(a + 1, 20):
            if dist20[a][b] != 3: continue
            for c in range(b + 1, 20):
                if dist20[a][c] != 3 or dist20[b][c] != 3: continue
                for d in range(c + 1, 20):
                    if dist20[a][d] == 3 and dist20[b][d] == 3 and dist20[c][d] == 3:
                        inscribed_tets.add(frozenset((a, b, c, d)))
    check(len(inscribed_tets) == 10 and set(tets) == inscribed_tets)
    # Verify |Aut^+(C_20)| = 60 (A_5), |Aut(C_20)| = 120 (I_h), and 2 orbits of 5 partitioning all 20 vertices
    aut_p20, aut_r20 = enumerate_plane_automorphisms(rot_20)
    check(len(aut_p20) == 60 and len(aut_r20) == 60)
    rem_tets = set(inscribed_tets)
    orbits_a5 = []
    while rem_tets:
        seed = next(iter(rem_tets))
        orb = {frozenset(phi[x] for x in seed) for phi in aut_p20}
        check(len(orb) == 5)
        union_v = set().union(*orb)
        check(len(union_v) == 20, "Each A_5 orbit must partition all 20 vertices")
        orbits_a5.append(orb)
        rem_tets -= orb
    check(len(orbits_a5) == 2)
    print(f"  PASS: C_20 10 inscribed tetrahedra, |A_5|=60 (2 orbits of 5 partitioning V), 20/20/5 split at 15/12/18 edges")

    # [2] Single-triangle insertion on C_20 (V=22)
    print("\n[2] Single-triangle insertion on C_20 (V=22)")
    rot_22 = single_triangle_insert(rot_20, 0)
    V22, E22, F22, fs22 = verify_plane_cubic(rot_22, name="C_20+tri")
    e22, i22, c22 = enumerate_tait_colorings_mod_s3(rot_22)
    pis22 = Counter(vigneron_signs_and_parity(rot_22, i22, c)[2] for c in c22)
    check(V22 == 22 and E22 == 33 and F22 == 13 and pis22 == {3: 10})
    print(f"  PASS: V=22, E=33, F=13, chi=2, faces={dict(fs22)}, pi=3")

    # [3] Proposition 4.2: C_28(T_d)
    print("\n[3] Proposition 4.2: Tetrahedral fullerene C_28(T_d)")
    rot_28 = build_c28_td()
    e28, i28, c28 = enumerate_tait_colorings_mod_s3(rot_28)
    check(len(c28) == 30)
    adj28, cls28, spec28 = kempe_graph_and_classes(rot_28, e28, i28, c28)
    check([len(cl) for cl in cls28] == [20, 10])
    K1, K0 = cls28[0], cls28[1]
    check({vigneron_signs_and_parity(rot_28, i28, c28[x])[2] for x in K0} == {0})
    check({vigneron_signs_and_parity(rot_28, i28, c28[x])[2] for x in K1} == {2})
    check(sorted(len(adj28[x]) for x in K0) == [3] * 9 + [9])
    center = [x for x in K0 if len(adj28[x]) == 9][0]
    outer = [x for x in K0 if x != center]
    vis, ocomps = set(), []
    for u in outer:
        if u not in vis:
            comp, q = [], deque([u]); vis.add(u)
            while q:
                x = q.popleft(); comp.append(x)
                for y in adj28[x]:
                    if y != center and y not in vis: vis.add(y); q.append(y)
            ocomps.append(len(comp))
    check(sorted(ocomps) == [3, 3, 3] and all(len(adj28[u] - {center}) == 2 for u in outer))
    check(min(min(sp) for sp in spec28) >= 8)
    # Verify exact Kempe cycle spectra stated in Proposition 4.2
    check(spec28[center] == (8, 8, 8, 8, 8, 8, 12, 12, 12))
    check(all(spec28[x] == (8, 8, 12, 28, 28) for x in outer))
    k1_spec_counts = Counter(spec28[x] for x in K1)
    check(k1_spec_counts == {
        (8, 8, 8, 20, 20, 20): 8,
        (8, 8, 14, 14, 20, 20): 12,
    }, f"Unexpected K_1 spectra: {k1_spec_counts}")
    hist28 = Counter()
    mn3, me = 99, 99
    for a in K1:
        for b in K0:
            n3, ec, all6, _ = pairwise_branching(28, e28, c28[a], c28[b])
            for val in all6: hist28[val] += 1
            if n3 < mn3 or (n3 == mn3 and ec < me): mn3, me = n3, ec
    check(dict(sorted(hist28.items())) == {6: 120, 8: 432, 10: 400, 12: 224, 14: 24})
    check(mn3 == 6 and me == 23)
    # Verify |Aut(C_28(T_d))| = 24 and that `center` is the UNIQUE T_d-invariant coloring modulo S_3
    aut_p28, aut_r28 = enumerate_plane_automorphisms(rot_28)
    aut_all28 = aut_p28 + aut_r28
    check(len(aut_all28) == 24)
    eidx28 = {e: idx for idx, e in enumerate(e28)}
    inv_colorings = []
    for cid, col in enumerate(c28):
        is_inv = True
        for phi in aut_all28:
            # Pull back coloring along phi and canonicalize mod S_3
            pulled = [col[eidx28[(min(phi[u], phi[v]), max(phi[u], phi[v]))]] for (u, v) in e28]
            if canonicalize_coloring(i28, pulled) != col:
                is_inv = False
                break
        if is_inv:
            inv_colorings.append(cid)
    check(inv_colorings == [center], f"Expected unique T_d-invariant coloring [center], got {inv_colorings}")
    print("  PASS: |Aut(C_28)|=24, unique T_d-invariant center, K_0 = K_1 vee 3K_3 (pi=0), K_1 (pi=2), histogram & min=(6, 23 edges)")

    # [4] Theorem 5.1: 5-fold nanotube C_{10k} + ALL FOUR Lemmas A, B, C, D
    print("\n[4] Theorem 5.1: 5-fold nanotube C_{10k} (k=3,4,5) & Lemmas A, B, C, D")
    for k in (3, 4, 5):
        rot_k = build_nanotube(5, k)
        ek, ik, ck = enumerate_tait_colorings_mod_s3(rot_k)
        _, clsk, _ = kempe_graph_and_classes(rot_k, ek, ik, ck)
        pbc = [(len(cl), vigneron_signs_and_parity(rot_k, ik, ck[cl[0]])[2]) for cl in clsk]
        pis_k = [p for _, p in pbc]
        bmin, bconn, _ = compute_beta_thresholds(10*k, ek, ck, clsk, class_pis=(pis_k if k == 5 else None))
        print(f"  C_{10*k}: |T|/6={len(ck)}, classes={pbc}, beta_min={bmin}, beta_conn={bconn}")
        if k == 3: check(len(ck) == 40 and pbc == [(40, 3)] and bconn == 0)
        elif k == 4: check(len(ck) == 200 and pbc == [(160, 2), (8, 0), (8, 0), (8, 0), (8, 0), (8, 0)] and bmin == 4 and bconn == 4)
        elif k == 5: check(len(ck) == 1040 and pbc == [(720, 1), (320, 3)] and bmin == 4 and bconn == 4)

    adm5 = [v for v in product((1, 2, 3), repeat=5) if (v[0]^v[1]^v[2]^v[3]^v[4]) == 0]
    # Lemma A: single-belt uniqueness
    z1_5_cnt = Counter(len(z1_fillings(5, u, v, shift=1)) for u in adm5 for v in adm5)
    check(z1_5_cnt == {0: 3300, 1: 300})
    print(f"  Lemma A (5-fold Z_1 uniqueness): {dict(z1_5_cnt)}")

    # Lemma B: Cap_3 & Cap_4 both orbits + exact (internal_parity -> class_size) pairing + skeleton check
    for L_cap, bnd, exp_par_sz in [
        (3, (1, 1, 1, 2, 3), {2: 32, 0: 8}),
        (3, (1, 1, 2, 1, 3), {1: 40, 3: 24}),
        (4, (1, 1, 1, 2, 3), {1: 144, 3: 64}),
        (4, (1, 1, 2, 1, 3), {0: 192, 2: 144}),
    ]:
        Vcap, ecap, sol_c, par_c, cls_c = verify_cap(5, L_cap, bnd)
        cls_par_map = {}
        for comp in cls_c:
            comp_pars = {par_c[idx] for idx in comp}
            check(len(comp_pars) == 1, f"Cap_{L_cap} internal Kempe class mixes parities: {comp_pars}")
            p_val = next(iter(comp_pars))
            check(p_val not in cls_par_map, f"Duplicate internal parity {p_val} in Cap_{L_cap}")
            cls_par_map[p_val] = len(comp)
        check(cls_par_map == exp_par_sz, f"Cap_{L_cap} {bnd}: expected {exp_par_sz}, got {cls_par_map}")
        if L_cap == 3 and bnd == (1, 1, 1, 2, 3):
            sk_cnt = Counter()
            for a in cls_c[0]:
                for b in cls_c[1]:
                    deg = [0] * Vcap
                    supp = []
                    for ei, (u, w) in enumerate(ecap):
                        if sol_c[a][ei] != sol_c[b][ei]:
                            deg[u] += 1; deg[w] += 1; supp.append((u, w))
                    if sum(1 for d in deg if d == 3) == 4:
                        sk_cnt[(len(supp), tuple(suppress_degree2_skeleton(supp)))] += 1
            check(sk_cnt[(18, (1, 1, 2, 2))] == 4)
            check((18, (1, 1, 1, 1, 1, 1)) not in sk_cnt)
            check(min(ec for (ec, sk) in sk_cnt if sk == (1, 1, 1, 1, 1, 1)) == 20)
            check(sk_cnt[(20, (1, 1, 1, 1, 1, 1))] == 4)
    print("  Lemma B (Cap_3 & Cap_4 both orbits + 18-edge [1,1,2,2] vs 20-edge K_4): PASS")

    # Lemma C: Z_2-flip connectivity on both orbits
    for bnd, exp_n in [((1, 1, 1, 2, 3), 4), ((1, 1, 2, 1, 3), 6)]:
        nn, cs = z2_flip_connectivity(5, adm5, bnd)
        check(nn == exp_n and cs == [exp_n])
    print("  Lemma C (5-fold Z_2-flip graph connectivity: [4] and [6]): PASS")

    # Lemma D: South pentagon & 2-belt south-cap connectivity on 10 majority-1 south vectors
    def south_pent_fill(vs):
        sols = []
        for c0 in (1, 2, 3):
            if c0 == vs[0]: continue
            cyc = [c0]; ok = True
            for i in range(1, 5):
                if cyc[-1] == vs[i]: ok = False; break
                cyc.append(6 - vs[i] - cyc[-1])
            if ok and cyc[-1] != vs[0] and cyc[-1] != cyc[0]: sols.append(tuple(cyc))
        return sols
    check(Counter(len(south_pent_fill(v)) for v in adm5) == {1: 30, 0: 30})
    valid_s1 = [v for v in adm5 if v.count(1) == 3 and south_pent_fill(v)]
    check(len(valid_s1) == 10)
    # 2-belt south cap (25 vertices) internal Kempe connectivity
    V25 = 25
    adj25, e25, eidx25 = [[] for _ in range(V25)], [], {}
    def add25(a, b):
        if b < V25 and a > b: a, b = b, a
        if (a, b) not in eidx25: eidx25[(a, b)] = len(e25); e25.append((a, b))
        ei = eidx25[(a, b)]; adj25[a].append((b, ei))
        if b < V25: adj25[b].append((a, ei))
    for i in range(5):
        add25(i, V25 + i); add25(i, 5 + i); add25(i, 5 + (i+1)%5)
        add25(5 + i, 10 + i); add25(10 + i, 15 + (i-1)%5); add25(10 + i, 15 + i)
        add25(15 + i, 20 + i); add25(20 + i, 20 + (i+1)%5)
    by_u25 = defaultdict(list)
    for vs in valid_s1:
        sp = south_pent_fill(vs)[0]
        for wm in adm5:
            f2 = z1_fillings(5, wm, vs, shift=-1)
            if not f2: continue
            l2, r2 = f2[0]
            for u in adm5:
                f1 = z1_fillings(5, u, wm, shift=1)
                if not f1: continue
                l1, r1 = f1[0]
                col = [0] * len(e25)
                for i in range(5):
                    col[eidx25[(i, V25+i)]] = u[i]
                    col[eidx25[(i, 5+i)]] = l1[i]; col[eidx25[(i, 5+(i+1)%5)]] = r1[i]
                    col[eidx25[(5+i, 10+i)]] = wm[i]
                    col[eidx25[(10+i, 15+(i-1)%5)]] = r2[i]; col[eidx25[(10+i, 15+i)]] = l2[i]
                    col[eidx25[(15+i, 20+i)]] = vs[i]
                    a, b = 20 + i, 20 + (i+1)%5
                    col[eidx25[(min(a,b), max(a,b))]] = sp[i]
                by_u25[u].append((vs, tuple(col)))
    flip_d = defaultdict(set)
    for u, items in by_u25.items():
        c2vs = {col: vs for vs, col in items}
        for vs, col in items:
            for cA, cB in ((1, 2), (2, 3), (1, 3)):
                seen = [False] * V25
                for start in range(V25):
                    if seen[start]: continue
                    ce, hb, q = [], False, deque([start]); seen[start] = True
                    while q:
                        x = q.popleft()
                        for nb, ei in adj25[x]:
                            if col[ei] == cA or col[ei] == cB:
                                if nb >= V25: hb = True
                                else:
                                    if x < nb: ce.append(ei)
                                    if not seen[nb]: seen[nb] = True; q.append(nb)
                    if not hb and ce:
                        nc = list(col)
                        for ei in ce: nc[ei] = cB if nc[ei] == cA else cA
                        nc = tuple(nc)
                        if nc in c2vs and c2vs[nc] != vs:
                            flip_d[vs].add(c2vs[nc]); flip_d[c2vs[nc]].add(vs)
    vis_d, comps_d = set(), []
    for v in valid_s1:
        if v not in vis_d:
            comp, q = [], deque([v]); vis_d.add(v)
            while q:
                x = q.popleft(); comp.append(x)
                for y in flip_d[x]:
                    if y not in vis_d: vis_d.add(y); q.append(y)
            comps_d.append(len(comp))
    check(comps_d == [10])
    print("  Lemma D (5-fold 2-belt south-cap connectivity on 10 majority-1 vectors: [10]): PASS")

    # [5] Theorem 5.2: 6-fold nanotube C_{12k} + ALL general-k lemmas
    print("\n[5] Theorem 5.2: 6-fold nanotube C_{12k} (k=2,3,4) & General-k Proof Lemmas")
    sec_of = lambda v: tuple(sorted(Counter(v).values(), reverse=True))
    for k in (2, 3, 4):
        rot6 = build_nanotube(6, k)
        e6, i6, c6 = enumerate_tait_colorings_mod_s3(rot6)
        adj6, cls6, _ = kempe_graph_and_classes(rot6, e6, i6, c6)
        pbc = [(len(cl), vigneron_signs_and_parity(rot6, i6, c6[cl[0]])[2]) for cl in cls6]
        pis6 = [p for _, p in pbc]
        bmin, bconn, _ = compute_beta_thresholds(12*k, e6, c6, cls6, class_pis=(pis6 if k == 4 else None))
        print(f"  C_{12*k}: |T|/6={len(c6)}, classes={pbc}, beta_conn={bconn}")
        if k == 2: check(len(c6) == 20 and pbc == [(16, 2), (4, 0)] and bconn == 4)
        elif k == 3: check(len(c6) == 152 and pbc == [(152, 2)] and bconn == 0)
        elif k == 4: check(len(c6) == 1056 and pbc == [(992, 0), (64, 2)] and bconn == 4)

    adm6 = [v for v in product((1, 2, 3), repeat=6) if (v[0]^v[1]^v[2]^v[3]^v[4]^v[5]) == 0]
    sec222 = [v for v in adm6 if sec_of(v) == (2, 2, 2)]
    # Sector conservation & single-belt uniqueness in (2,2,2) and (4,2)
    strans = Counter()
    for u in adm6:
        su = sec_of(u)
        for v in adm6:
            fs = z1_fillings(6, u, v, shift=1)
            if fs:
                sv = sec_of(v)
                check(su == sv, "Sector conservation violated!")
                strans[(su, len(fs))] += 1
    check(strans == {((6,), 2): 3, ((4, 2), 1): 180, ((2, 2, 2), 1): 804})
    print(f"  6-fold Z_1 sector conservation & uniqueness: {dict(strans)}")

    # Verify Step 1 local Vigneron signs on all non-balanced ((6,0,0) U (4,2,0)) belts (both orientations) and polar cap Cap_1^(6)
    for sh in (1, -1):
        nb_belt_cnt = 0
        for u in adm6:
            if sec_of(u) == (2, 2, 2):
                continue
            for v in adm6:
                if sec_of(v) != sec_of(u):
                    continue
                for (lf, rt) in z1_fillings(6, u, v, shift=sh):
                    np_b = 0
                    for j in range(6):
                        if sh == 1:
                            t_top = (u[j], lf[j], rt[j])
                            t_bot = (rt[(j - 1) % 6], v[j], lf[j])
                        else:
                            t_top = (u[j], rt[j], lf[j])
                            t_bot = (lf[j], v[j], rt[(j + 1) % 6])
                        if t_top in EVEN_PERMS: np_b += 1
                        if t_bot in EVEN_PERMS: np_b += 1
                    check(np_b % 4 == 0, f"Non-balanced 6-fold belt sign != 0 mod 4: {np_b}")
                    nb_belt_cnt += 1
        check(nb_belt_cnt == 186, f"Expected 186 non-balanced belt fillings for shift={sh}, got {nb_belt_cnt}")

    # Verify all polar cap Cap_1^(6) (18 vertices) fillings with boundary in (6,0,0) U (4,2,0) have N_+^cap == 3 mod 4
    nb_cap1_cnt = 0
    for bnd in adm6:
        if sec_of(bnd) == (2, 2, 2):
            continue
        _, _, sols_c1, pars_c1, _ = verify_cap(6, 1, bnd)
        for p_c1 in pars_c1:
            check(p_c1 == 3, f"Non-balanced Cap_1^(6) sign != 3 mod 4: {p_c1}")
        nb_cap1_cnt += len(sols_c1)
    check(nb_cap1_cnt == 84, f"Expected 84 non-balanced Cap_1^(6) fillings, got {nb_cap1_cnt}")
    print("  6-fold local signs verified: 186 non-balanced belts/orient (0 mod 4) & 84 Cap_1^(6) fillings (3 mod 4): PASS")

    # Sector (2,2,2): Cap_2^(6) non-empty, Cap_3^(6) unique internal class, Z_2^(6)-flip connected on all 5 orbits
    orbs_222 = [
        ((1, 1, 2, 2, 3, 3), 4, 120, 4),
        ((1, 1, 2, 3, 2, 3), 20, 240, 8),
        ((1, 1, 2, 3, 3, 2), 20, 128, 6),
        ((1, 2, 1, 3, 2, 3), 40, 480, 14),
        ((1, 2, 3, 1, 2, 3), 60, 608, 18),
    ]
    for bnd, exp_c2, exp_c3, exp_z2 in orbs_222:
        _, _, s2, p2, _ = verify_cap(6, 2, bnd)
        check(len(s2) == exp_c2 and len(set(p2)) == 1)
        _, _, s3, p3, cl3 = verify_cap(6, 3, bnd)
        check(len(s3) == exp_c3 and len(set(p3)) == 1 and len(cl3) == 1)
        nn, cs = z2_flip_connectivity(6, sec222, bnd)
        check(nn == exp_z2 and cs == [exp_z2])
    print("  6-fold Sector (2,2,2) Cap_2 non-emptiness, Cap_3 unique class & Z_2-flip connectivity (5 orbits): PASS")

    # Period-2 inter-sector 2-belt units (odd k Kempe cycle n_3=0 & even k n_3=4)
    check(check_6fold_2belt_unit((1,1,2,2,3,3), (1,2,2,1,3,3), (1,1,2,2,3,3),
                                 (1,1,1,1,3,3), (1,1,1,1,3,3), (1,1,1,1,3,3)) == 0)
    check(check_6fold_2belt_unit((3,1,2,3,1,2), (1,3,2,1,3,2), (3,1,2,3,1,2),
                                 (3,3,3,3,3,3), (3,3,3,3,3,3), (3,3,3,3,3,3)) == 0)

    # Explicit closed-graph cap-closure + parity check for odd k=3,5,7 (n_3=0) and even k=4,6,8 (n_3=4)
    def build_closed_6fold_witness(k, cut_seq):
        """Construct a closed Tait coloring of C_{12k} given its (k-1) vertical cut 6-vectors."""
        rot_k = build_nanotube(6, k)
        ek = edge_list_from_rot(rot_k)
        eidx_k = {e: idx for idx, e in enumerate(ek)}
        inc_k = [[eidx_k[(min(u, v), max(u, v))] for v in rot_k[u]] for u in range(12 * k)]
        col = [0] * len(ek)
        # Assign all (k-1) vertical cuts between rings 2r+2 and 2r+3 (Wait: vertical cuts are between
        # even ring 2r and odd ring 2r+1? Check build_nanotube(6, k):
        # r=0 (hex) --spokes--> r=1 --zigzag(+1)--> r=2 --cut0--> r=3 --zigzag(-1)--> r=4 --cut1--> r=5 ...
        # So cuts are between even ring 2m+2 and odd ring 2m+3 for m = 0 .. k-3? Wait:
        # k=2: rings 0,1,2,3 -> 1 cut between ring 2 and ring 3 (length 1 = k-1).
        # k=3: rings 0..5 -> cuts at (2,3) and (4,5) -> wait ring 5 is south hex!
        # Let's assign vertical spokes at (2m+2, 2m+3) for m = 0 .. k-2! (Total k-1 cuts)
        check(len(cut_seq) == k - 1)
        # Solve north cap (rings 0,1,2) with bottom cut cut_seq[0], south cap (ring 2k-1) with cut_seq[-1],
        # and each intermediate belt (2m+3, 2m+4) with cut_seq[m] -> cut_seq[m+1].
        # For clean generality, run unit-propagation backtracking with all (k-1) cuts fixed!
        used = [0] * (12 * k)
        rem = [3] * (12 * k)
        def a_k(ei, c):
            u, v = ek[ei]; b = 1 << c
            if (used[u] & b) or (used[v] & b): return False
            col[ei] = c; used[u] |= b; used[v] |= b; rem[u] -= 1; rem[v] -= 1
            return True
        def un_k(ei, c):
            u, v = ek[ei]; b = 1 << c
            col[ei] = 0; used[u] ^= b; used[v] ^= b; rem[u] += 1; rem[v] += 1
        for m, cv in enumerate(cut_seq):
            r_top = 2 * m + 2
            for j in range(6):
                if not a_k(eidx_k[(6 * r_top + j, 6 * (r_top + 1) + j)], cv[j]): raise RuntimeError('Cut assignment failed')
        sols = []
        def bt_k():
            forced, ch = [], True
            while ch:
                ch = False
                for u in range(12 * k):
                    if rem[u] == 1:
                        mm = 14 ^ used[u]; c = 1 if mm == 2 else (2 if mm == 4 else 3)
                        for ei in inc_k[u]:
                            if col[ei] == 0:
                                if not a_k(ei, c):
                                    for fei, fc in reversed(forced): un_k(fei, fc)
                                    return
                                forced.append((ei, c)); ch = True; break
            bei = next((ei for u in range(12 * k) if rem[u] == 2 for ei in inc_k[u] if col[ei] == 0), -1)
            if bei == -1: bei = next((ei for ei in range(len(ek)) if col[ei] == 0), -1)
            if bei == -1:
                sols.append(tuple(col))
                for fei, fc in reversed(forced): un_k(fei, fc)
                return
            u, v = ek[bei]
            av = 14 ^ (used[u] | used[v])
            for c in (1, 2, 3):
                if av & (1 << c):
                    if a_k(bei, c): bt_k(); un_k(bei, c)
            for fei, fc in reversed(forced): un_k(fei, fc)
        bt_k()
        return rot_k, ek, inc_k, sols

    # Check odd k = 3, 5, 7: closed witness pair with n_3 = 0 (both at pi = 2)
    for k_odd in (3, 5, 7):
        seqA = [(1,1,2,2,3,3) if m % 2 == 0 else (1,2,2,1,3,3) for m in range(k_odd - 1)]
        seqB = [(1,1,1,1,3,3) for _ in range(k_odd - 1)]
        rk, ek, ik, sA = build_closed_6fold_witness(k_odd, seqA)
        _, _, _, sB = build_closed_6fold_witness(k_odd, seqB)
        found_0 = False
        for cA in sA:
            check(vigneron_signs_and_parity(rk, ik, cA)[2] == 2)
            for cB in sB:
                check(vigneron_signs_and_parity(rk, ik, cB)[2] == 2)
                deg = [0] * (12 * k_odd)
                for ei, (u, v) in enumerate(ek):
                    if cA[ei] != cB[ei]: deg[u] += 1; deg[v] += 1
                if sum(1 for d in deg if d == 3) == 0:
                    found_0 = True; break
            if found_0: break
        check(found_0, f"Failed closed n_3=0 witness on C_{12*k_odd}")

    # Check even k = 4, 6, 8: closed witness pair with n_3 = 4 strictly on polar hexagons (pi=0 vs pi=2)
    # and verify 2 inserted belts contribute 12 = 0 (mod 4) positive vertex signs
    prev_np_even = None
    for k_even in (4, 6, 8):
        seqA = [(3,1,2,3,1,2) if m % 2 == 0 else (1,3,2,1,3,2) for m in range(k_even - 1)]
        seqB = [(3,3,3,3,3,3) for _ in range(k_even - 1)]
        rk, ek, ik, sA = build_closed_6fold_witness(k_even, seqA)
        _, _, _, sB = build_closed_6fold_witness(k_even, seqB)
        found_4 = False
        for cA in sA:
            npA, _, piA, _ = vigneron_signs_and_parity(rk, ik, cA)
            check(piA == 0)
            for cB in sB:
                check(vigneron_signs_and_parity(rk, ik, cB)[2] == 2)
                deg = [0] * (12 * k_even)
                for ei, (u, v) in enumerate(ek):
                    if cA[ei] != cB[ei]: deg[u] += 1; deg[v] += 1
                v3s = [u for u, d in enumerate(deg) if d == 3]
                if len(v3s) == 4 and all((u // 6) in (0, 2 * k_even - 1) for u in v3s):
                    if prev_np_even is not None:
                        check((npA - prev_np_even) == 12)
                    prev_np_even = npA
                    found_4 = True; break
            if found_4: break
        check(found_4, f"Failed closed n_3=4 witness on C_{12*k_even}")
    print("  6-fold closed-cap witnesses verified for odd k=3,5,7 (n_3=0) and even k=4,6,8 (n_3=4, Delta N_+ = 12): PASS")
    # South Cap_2^(6) (30 vertices) internal Kempe connectivity on all 36 Cap_1^(6) states (mod S_3) in Sector (2,2,2)
    R2, V30 = 5, 30
    def v6(r, i): return 6 * r + (i % 6)
    rot30 = {}
    for r in range(R2):
        for i in range(6):
            u = v6(r, i)
            if r == 0: rot30[u] = (v6(1, i), v6(0, i+1), v6(0, i-1))
            elif r % 2 == 1:
                rot30[u] = (v6(r-1, i), v6(r+1, i), v6(r+1, i+1)) if ((r-1)//2)%2==0 else (v6(r-1, i), v6(r+1, i-1), v6(r+1, i))
            else:
                ov = (V30 + i) if (r == R2 - 1) else v6(r+1, i)
                rot30[u] = (v6(r-1, i-1), ov, v6(r-1, i)) if ((r-2)//2)%2==0 else (v6(r-1, i), ov, v6(r-1, i+1))
    e30 = [(u, nb) for u in range(V30) for nb in rot30[u] if nb >= V30 or u < nb]
    ei30 = {e: idx for idx, e in enumerate(e30)}
    inc30 = [[ei30[(u, nb) if (nb >= V30 or u < nb) else (nb, u)] for nb in rot30[u]] for u in range(V30)]
    c1_eids = [idx for idx, (u, nb) in enumerate(e30) if u < 18 or nb < 18]
    b30_eids = [ei30[(v6(4, i), V30 + i)] for i in range(6)]
    col30, u30, r30, sols30 = [0]*len(e30), [0]*V30, [3]*V30, []
    def a30(ei, c):
        u, nb = e30[ei]; b = 1 << c
        if (u30[u] & b) or (nb < V30 and (u30[nb] & b)): return False
        col30[ei] = c; u30[u] |= b; r30[u] -= 1
        if nb < V30: u30[nb] |= b; r30[nb] -= 1
        return True
    def un30(ei, c):
        u, nb = e30[ei]; b = 1 << c
        col30[ei] = 0; u30[u] ^= b; r30[u] += 1
        if nb < V30: u30[nb] ^= b; r30[nb] += 1
    for ki in range(3):
        if not a30(inc30[0][ki], ki + 1): raise RuntimeError('Cap_2 initial assignment failed')
    def bt30():
        forced, ch = [], True
        while ch:
            ch = False
            for u in range(V30):
                if r30[u] == 1:
                    mm = 14 ^ u30[u]; c = 1 if mm == 2 else (2 if mm == 4 else 3)
                    for ei in inc30[u]:
                        if col30[ei] == 0:
                            if not a30(ei, c):
                                for fei, fc in reversed(forced): un30(fei, fc)
                                return
                            forced.append((ei, c)); ch = True; break
        bei = next((ei for u in range(V30) if r30[u] == 2 for ei in inc30[u] if col30[ei] == 0), -1)
        if bei == -1: bei = next((ei for ei in range(len(e30)) if col30[ei] == 0), -1)
        if bei == -1:
            if sec_of(tuple(col30[ei] for ei in b30_eids)) == (2, 2, 2): sols30.append(tuple(col30))
            for fei, fc in reversed(forced): un30(fei, fc)
            return
        u, nb = e30[bei]
        av = 14 ^ (u30[u] | (u30[nb] if nb < V30 else 0))
        for c in (1, 2, 3):
            if av & (1 << c):
                if a30(bei, c): bt30(); un30(bei, c)
        for fei, fc in reversed(forced): un30(fei, fc)
    bt30()
    def canon_c1(c):
        inv = [0, 0, 0, 0]; inv[c[inc30[0][0]]] = 1; inv[c[inc30[0][1]]] = 2; inv[c[inc30[0][2]]] = 3
        return tuple(inv[c[ei]] for ei in c1_eids)
    c1_states = {canon_c1(c) for c in sols30}
    c1_adj = defaultdict(set)
    for c in sols30:
        s1 = canon_c1(c)
        for cA, cB in ((1, 2), (2, 3), (1, 3)):
            seen = [False] * V30
            for start in range(V30):
                if seen[start]: continue
                ce, hb, q = [], False, deque([start]); seen[start] = True
                while q:
                    x = q.popleft()
                    for ei, nb in zip(inc30[x], rot30[x]):
                        if c[ei] == cA or c[ei] == cB:
                            if nb >= V30: hb = True
                            else:
                                if x < nb: ce.append(ei)
                                if not seen[nb]: seen[nb] = True; q.append(nb)
                if not hb and ce:
                    nc = list(c)
                    for ei in ce: nc[ei] = cB if nc[ei] == cA else cA
                    s2 = canon_c1(nc)
                    if s2 != s1: c1_adj[s1].add(s2); c1_adj[s2].add(s1)
    vis30, comps30 = set(), []
    for st in c1_states:
        if st not in vis30:
            comp, q = [], deque([st]); vis30.add(st)
            while q:
                x = q.popleft(); comp.append(x)
                for y in c1_adj[x]:
                    if y not in vis30: vis30.add(y); q.append(y)
            comps30.append(len(comp))
    check(len(c1_states) == 36 and comps30 == [36])
    print("  6-fold Sector (2,2,2) south Cap_2^(6) connectivity on all 36 Cap_1^(6) states: PASS")
    print("  6-fold period-2 odd-k (Kempe, n_3=0) & even-k (polar-hex n_3=4, 0 in belt) units: PASS")

    # [6] Section 6.4: Counterexamples & All Planar 4-Edge-Cut Gluings
    print("\n[6] Section 6.4: 2K_4 & Q_3 #_4 P_5 Counterexamples + C_20 & C_28(T_d) 4-Gluings")
    # 6a. 2K_4 2-edge-cut gadget forces c(a1) != c(a2)
    eq_found = False
    for c12 in (1, 2, 3):
        for c13 in (1, 2, 3):
            if c13 == c12: continue
            for c23 in (1, 2, 3):
                if c23 in (c12, c13): continue
                if (6 - c12 - c23) == (6 - c13 - c23): eq_found = True
    check(not eq_found)
    print("  PASS: 2K_4 2-edge-cut gadget strictly forces c(a1) != c(a2)")

    # 6b. Q_3 #_4 P_5 heterogeneous lambda_c=4 counterexample (0 matched-pair colorings)
    Q3, P5 = build_prism(4), build_prism(5)
    G_qp = build_4cut_gluing(Q3, (0, 1), P5, (0, 1), split_pairs=False)
    verify_plane_cubic(G_qp, name="Q_3#_4P_5")
    eqp, iqp, cqp = enumerate_tait_colorings_mod_s3(G_qp)
    cut_qp = [ei for ei, (u, v) in enumerate(eqp) if (u < 6) != (v < 6)]
    e_from_0 = [ei for ei in cut_qp if eqp[ei][0] in (1, 2)]
    matched_qp = sum(1 for col in cqp if col[e_from_0[0]] == col[e_from_0[1]])
    check(len(cqp) == 9 and matched_qp == 0)
    print("  PASS: Q_3 #_4 P_5 (pair-preserving, lambda_c=4): |T|/6=9, 0 matched-pair colorings")

    # Helper: classify admissible equal-pair boundary types (Type I / Type II) for a cut-open edge (u, v)
    def equal_pair_types_of_edge(rot_g, u, v):
        """Form G^{||} by joining the two half-edges at u into e_a and at v into e_b, and enumerate Tait colorings."""
        a1, a2 = [x for x in rot_g[u] if x != v]
        b1, b2 = [x for x in rot_g[v] if x != u]
        rem_v = [x for x in sorted(rot_g) if x not in (u, v)]
        vmap = {x: i for i, x in enumerate(rem_v)}
        V_sub = len(rem_v)
        # Edge list of G^{||} (may be a multigraph; store edges explicitly)
        edges_p = []
        for x in rem_v:
            for y in rot_g[x]:
                if y not in (u, v) and x < y:
                    edges_p.append((vmap[x], vmap[y]))
        idx_ea = len(edges_p); edges_p.append((vmap[a1], vmap[a2]))
        idx_eb = len(edges_p); edges_p.append((vmap[b1], vmap[b2]))
        inc_p = [[] for _ in range(V_sub)]
        for ei, (x, y) in enumerate(edges_p):
            inc_p[x].append(ei); inc_p[y].append(ei)
        # Backtrack all Tait colorings fixing edges around vertex 0 to (1,2,3)
        col_p, used_p, rem_p = [0] * len(edges_p), [0] * V_sub, [3] * V_sub
        def ap(ei, c):
            x, y = edges_p[ei]; b = 1 << c
            if (used_p[x] & b) or (used_p[y] & b): return False
            col_p[ei] = c; used_p[x] |= b; used_p[y] |= b; rem_p[x] -= 1; rem_p[y] -= 1
            return True
        def unp(ei, c):
            x, y = edges_p[ei]; b = 1 << c
            col_p[ei] = 0; used_p[x] ^= b; used_p[y] ^= b; rem_p[x] += 1; rem_p[y] += 1
        for k_i, ei in enumerate(inc_p[0]):
            if not ap(ei, k_i + 1): return set()
        types = set()
        def btp():
            bei = next((ei for ei in range(len(edges_p)) if col_p[ei] == 0), -1)
            if bei == -1:
                types.add("Type I" if col_p[idx_ea] == col_p[idx_eb] else "Type II")
                return
            x, y = edges_p[bei]
            av = 14 ^ (used_p[x] | used_p[y])
            for c in (1, 2, 3):
                if av & (1 << c):
                    if ap(bei, c): btp(); unp(bei, c)
        btp()
        return types

    def has_cyclic_cut_le_3(rot_g):
        """Return True iff the cubic graph has a cycle-separating edge cut of size <= 3."""
        V_g = len(rot_g)
        es_g = edge_list_from_rot(rot_g)
        def has_cycle(nodes, forbid_set):
            # In a graph where every vertex has degree <= 3, a connected component has a cycle iff |E| >= |V|
            e_cnt = 0
            for x in nodes:
                for y in rot_g[x]:
                    if y in nodes and x < y and (x, y) not in forbid_set:
                        e_cnt += 1
            return e_cnt >= len(nodes)
        def check_cut(cut_set):
            vis = set()
            cyclic_comps = 0
            for start in range(V_g):
                if start in vis: continue
                comp, q = {start}, deque([start])
                vis.add(start)
                while q:
                    x = q.popleft()
                    for y in rot_g[x]:
                        e = (min(x, y), max(x, y))
                        if e not in cut_set and y not in vis:
                            vis.add(y); comp.add(y); q.append(y)
                if has_cycle(comp, cut_set):
                    cyclic_comps += 1
            return cyclic_comps >= 2
        # Check cuts of size 1, 2, 3
        from itertools import combinations
        for sz in (1, 2, 3):
            for comb in combinations(es_g, sz):
                if check_cut(set(comb)):
                    return True
        return False

    # 6b'. Different-edge self-gluing counterexample on H_14 = pair-splitting Q_3 #_4 P_5
    H14 = build_4cut_gluing(Q3, (0, 1), P5, (0, 1), split_pairs=True)
    verify_plane_cubic(H14, name="H_14")
    check(6 in H14[0] and 10 in H14[1])
    check(equal_pair_types_of_edge(H14, 0, 6) == {"Type I"})
    check(equal_pair_types_of_edge(H14, 1, 10) == {"Type II"})
    G_h14 = build_4cut_gluing(H14, (0, 6), H14, (1, 10), split_pairs=False)
    verify_plane_cubic(G_h14, name="H_14(0,6)#_4H_14(1,10)")
    check(not has_cyclic_cut_le_3(G_h14), "Expected cyclic edge-connectivity >= 4 for H_14 gluing")
    eh14, ih14, ch14 = enumerate_tait_colorings_mod_s3(G_h14)
    cut_h14 = [ei for ei, (u, v) in enumerate(eh14) if (u < 12) != (v < 12)]
    map_h1 = {x: idx for idx, x in enumerate([x for x in range(14) if x not in (0, 6)])}
    nbr0 = {map_h1[y] for y in H14[0] if y != 6}
    e_pair0 = [ei for ei in cut_h14 if eh14[ei][0] in nbr0]
    matched_h14 = sum(1 for col in ch14 if col[e_pair0[0]] == col[e_pair0[1]])
    check(len(ch14) == 14 and matched_h14 == 0)
    print("  PASS: H_14 different-edge self-gluing ((0,6) Type I only vs (1,10) Type II only, lambda_c=4): |T|/6=14, 0 matched-pair colorings")

    # 6c. C_20 #_4 C_20 (both gluings)
    e0 = (0, rot_20[0][0])
    for split, exp_T, exp_K, exp_b in [(False, 96, 2, 2), (True, 92, 45, 4)]:
        r36 = build_4cut_gluing(rot_20, e0, rot_20, e0, split_pairs=split)
        verify_plane_cubic(r36, name=f"C_20#_4C_20(split={split})")
        e36, i36, c36 = enumerate_tait_colorings_mod_s3(r36)
        _, cls36, _ = kempe_graph_and_classes(r36, e36, i36, c36)
        _, bconn36, _ = compute_beta_thresholds(36, e36, c36, cls36)
        check(len(c36) == exp_T and len(cls36) == exp_K and bconn36 == exp_b)
        print(f"  C_20 #_4 C_20 (split={split}): |T|/6={len(c36)}, |K|={len(cls36)}, beta_conn={bconn36}")

    # 6d. C_28(T_d) #_4 C_28(T_d): ALL 3 edge orbits x 2 gluings
    efaces = defaultdict(list)
    visf = set()
    for u in range(28):
        for v in rot_28[u]:
            if (u, v) in visf: continue
            face, cu, cv = [], u, v
            while (cu, cv) not in visf:
                visf.add((cu, cv)); face.append((cu, cv))
                cu, cv = cv, rot_28[cv][(rot_28[cv].index(cu) + 1) % 3]
            for a, b in face: efaces[(min(a, b), max(a, b))].append(len(face))
    e_orbits = {}
    for (u, v), fls in efaces.items():
        ft = tuple(sorted(fls))
        if u < 4 or v < 4: e_orbits.setdefault("apex", (u, v))
        elif ft == (5, 6): e_orbits.setdefault("hex-boundary", (u, v))
        elif ft == (5, 5): e_orbits.setdefault("inter-hex", (u, v))
    expected_c28 = {
        ("apex", False): (1296, 3, 4),
        ("apex", True):  (972,  3, 4),
        ("hex-boundary", False): (576, 3, 4),
        ("hex-boundary", True):  (572, 3, 4),
        ("inter-hex", False): (1216, 1, 0),
        ("inter-hex", True):  (1212, 6, 4),
    }
    for oname in ("apex", "hex-boundary", "inter-hex"):
        e = e_orbits[oname]
        for split in (False, True):
            r52 = build_4cut_gluing(rot_28, e, rot_28, e, split_pairs=split)
            verify_plane_cubic(r52, name=f"C_28#_4C_28({oname},split={split})")
            e52, i52, c52 = enumerate_tait_colorings_mod_s3(r52)
            _, cls52, _ = kempe_graph_and_classes(r52, e52, i52, c52)
            pis52 = [vigneron_signs_and_parity(r52, i52, c52[cl[0]])[2] for cl in cls52]
            _, bconn52, _ = compute_beta_thresholds(52, e52, c52, cls52, class_pis=pis52)
            exp_T, exp_K, exp_b = expected_c28[(oname, split)]
            check(len(c52) == exp_T and len(cls52) == exp_K and bconn52 == exp_b)
            print(f"  C_28 #_4 C_28 ({oname:12s}, split={str(split):5s}): |T|/6={len(c52):4d}, |K|={len(cls52)}, beta_conn={bconn52}")

    print("\n" + "=" * 74)
    print(f"ALL COMPLETE VERIFICATIONS PASSED in {time.time() - t0:.2f}s")
    print("=" * 74)


if __name__ == "__main__":
    main()
