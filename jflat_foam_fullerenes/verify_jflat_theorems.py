#!/usr/bin/env python3
"""
verify_jflat_theorems.py -- Standalone, zero-dependency Python 3 verification suite
for "Equivariant SL(3) Foam Homology of Planar and Surface-Embedded Cubic Webs".
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.

Run without -O (assertions must be enabled):
  python3 verify_jflat_theorems.py
  python3 verify_jflat_theorems.py --with-engine ./jflat

Independently certifies:
  1. Three-variable ring R = F_2[E_1, E_2, E_3] over GF(64) with explicit
     full-rank F_2 binary evaluation matrices (15 points -> 90 binary rows,
     injective on R_d for every even weighted degree d <= 42):
     - Discriminant Determinant Law det(G_R(F_0)) = D^{drop} (D = E_1 E_2 + E_3)
       on C_20, C_24, C_30#1(C_2v), C_28(T_d), and C_26(D_3h).
     - Free module certification M_1(C_24) = F_0 (rank 120 over R).
     - Both-inclusion complete-intersection module splittings over R:
         F_1 / M_1(K) ~= (R/I) u_{d_0}   for C_20 (d_0=-3), C_30#1 (d_0=-4), C_28(T_d) (d_0=-5),
         F_1 / M_1(C_26) ~= (R/I) u_{-5} (+) (R/I) u_{-3},
       where I = (E_1^2 + E_2, E_1 E_2 + E_3), verifying ALL T coordinates
       (both negative and nonnegative degrees) across all 1-step foams.
  2. Conical foams and C_20 exhaustion:
     - C_20 Kempe-small partition (10 classes x 6, d=3).
     - Characteristic-2 parity: any SINGLE Kempe cone C^+(kappa_j) generates
       F_1/M_1 (with I_h-invariant quotient class [u]), whereas the sum of all
       10 cones lies INSIDE F_{0,(-3)} (10[u] = 0 in char 2).
     - Every basis element of F_{0,(-3)} is a sum of two cones.
     - Complete 15-point certification of all 2,196 two-step I-H vectors
       (131,760 coordinates, degrees -3..7) on C_20 inside M_1(C_20).
     - C_26(D_3h) homogeneous degree -3 cones A, B: outside F_0 and M_1
       (rank 31->32 at KR, explicit 20-term separating functional), and
       C^+(A) = C^+(B) = u_{-3} (mod F_0) across all 15 GF(64) points.
     - C_28(T_d) homogeneous degree -6 cone (size 120): inside F_0 across
       all 15 GF(64) points.
  3. Surface webs, char-2 Gram matrix, toroidal sharpening, Flip-Parity, and P_10:
     - K_{3,3} = H(3,1,2) on T^2: the six named rows have a constant
       binary Gram matrix. The 81 by 12 matrix over F_101 has rank six
       and exactly the six zero-charge columns survive.
     - Heawood H_{14} = H(7,1,3): Tait=48, V in {-14,-2,2,14}, Tait_int=Tait_0=0.
     - H(4,1,2) and H(4,2,0): Tait_int=(24,96) vs Tait_0=(18,66).
     - K_{3,3} -> Sigma_2 ({18:1}): Tait=12, Tait_int=6, Tait_0=0 (tetrahedral-free
       oriented category support vanishing).
     - Cube Q_3 -> T^2 (1-vertex flip): Flip-Parity virtual snark (0/24).
     - Petersen P_{10} -> T^2 (explicit mask-11 rotation list, edge (0,5)):
       Boozer Fig. 1 order (L0,L1,K0,K1) has Tait=(0,12,18,6) and Tait_int=(0,0,0,0).
  4. Optional (--with-engine <path>): independent reversed-numbering coordinate
     verification of all 11 four-periodic squares in Table 4, including
     C30#2 edge 14 and C36#14 edge 1, testing full Gram rank, zero products
     at both 1 and 0, and the reported homology dimensions.
  5. Marked regular half-foams on C30#2 and W4, both W4 rank-four minors,
     the two-point rank bound, all three one-variable lattice cases and
     the three boundary colorings excluding the degree -5 lift.
  6. Dodecahedron, both incoming collars and all four maps at all 30 edges.
"""

import sys
import time
from collections import Counter
from itertools import permutations
from subprocess import check_output


# ============================================================================
# 1. Exact GF(64) arithmetic (primitive polynomial x^6 + x + 1 = 0x43)
# ============================================================================
class GF64:
    POLY = 0x43

    def __init__(self):
        self.exp = [0] * 128
        self.log = [0] * 64
        x = 1
        for i in range(63):
            self.exp[i] = x
            self.exp[i + 63] = x
            self.log[x] = i
            x <<= 1
            if x & 64:
                x ^= self.POLY
        self.mul = [[0] * 64 for _ in range(64)]
        self.inv = [0] * 64
        self.sqrt = [0] * 64
        for a in range(1, 64):
            self.inv[a] = self.exp[(63 - self.log[a]) % 63]
            self.sqrt[a] = self.exp[(self.log[a] * 32) % 63]
            for b in range(1, 64):
                self.mul[a][b] = self.exp[(self.log[a] + self.log[b]) % 63]
        for a in range(64):
            assert self.mul[self.sqrt[a]][self.sqrt[a]] == a

    def pow(self, a, e):
        if e == 0:
            return 1
        if a == 0:
            assert e > 0
            return 0
        return self.exp[(self.log[a] * e) % 63]


F = GF64()


def gf64_det(M):
    n = len(M)
    A = [row[:] for row in M]
    mul, inv = F.mul, F.inv
    det = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col]:
                piv = r
                break
        if piv < 0:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        det = mul[det][pv]
        inv_pv = inv[pv]
        prow = A[col]
        for r in range(col + 1, n):
            fac = A[r][col]
            if fac:
                f = mul[fac][inv_pv]
                rrow = A[r]
                for c in range(col, n):
                    if prow[c]:
                        rrow[c] ^= mul[f][prow[c]]
    return det


def gf64_invert(M):
    n = len(M)
    A = [row[:] + [1 if j == i else 0 for j in range(n)] for i, row in enumerate(M)]
    mul, inv = F.mul, F.inv
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col]:
                piv = r
                break
        if piv < 0:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv_pv = inv[A[col][col]]
        row_c = A[col]
        for j in range(col, 2 * n):
            if row_c[j]:
                row_c[j] = mul[row_c[j]][inv_pv]
        for r in range(n):
            if r != col and A[r][col]:
                fac = A[r][col]
                row_r = A[r]
                for j in range(col, 2 * n):
                    if row_c[j]:
                        row_r[j] ^= mul[fac][row_c[j]]
    return [row[n:] for row in A]


# ============================================================================
# 2. Binary F_2 Evaluation Certificate on Weighted-Degree Monomials of R
# ============================================================================
def monomials_of_deg(d):
    """Return all (a,b,c) with 2a + 4b + 6c = d, a,b,c >= 0."""
    if d < 0 or d % 2 != 0:
        return []
    out = []
    for c in range(d // 6 + 1):
        rem1 = d - 6 * c
        for b in range(rem1 // 4 + 1):
            rem2 = rem1 - 4 * b
            if rem2 % 2 == 0:
                out.append((rem2 // 2, b, c))
    return out


def eval_mon(mon, e1, e2, e3):
    a, b, c = mon
    v = 1
    if a:
        v = F.mul[v][F.pow(e1, a)]
    if b:
        v = F.mul[v][F.pow(e2, b)]
    if c:
        v = F.mul[v][F.pow(e3, c)]
    return v


class BinaryPolyCertifier:
    """
    Certifies exact homogeneous polynomial identities in R = F_2[E_1, E_2, E_3]
    by verifying that the 6*N_pts binary evaluation matrix E_d over F_2 has full
    column rank |M_d|, making evaluation R_d -> GF(64)^{N_pts} injective.
    """

    def __init__(self, n_pts=15, max_deg=42):
        mul = F.mul
        self.pts_xs = []
        self.pts_e = []
        for k in range(1, 63):
            a = F.exp[k % 63]
            b = F.exp[(3 * k + 7) % 63]
            c = F.exp[(5 * k + 19) % 63]
            if len({a, b, c}) < 3:
                continue
            e1 = a ^ b ^ c
            e2 = mul[a][b] ^ mul[a][c] ^ mul[b][c]
            e3 = mul[mul[a][b]][c]
            D = mul[e1][e2] ^ e3
            if D == 0 or (e1, e2, e3) in self.pts_e:
                continue
            self.pts_xs.append((a, b, c))
            self.pts_e.append((e1, e2, e3))
            if len(self.pts_xs) == n_pts:
                break
        assert len(self.pts_xs) == n_pts
        self.Ds = [mul[e1][e2] ^ e3 for e1, e2, e3 in self.pts_e]
        self.Ps = [mul[e1][e1] ^ e2 for e1, e2, e3 in self.pts_e]

        # Precompute RREF over F_2 for each even degree d in [0, max_deg]
        self.cache = {}
        self.n_rows = 6 * n_pts
        for d in range(0, max_deg + 1, 2):
            mons = monomials_of_deg(d)
            nm = len(mons)
            # Build binary matrix rows (nm bits for mons + n_rows bits for tracking linear combos)
            # Store inverse map from binary rhs vector (bitmask of length n_rows) to coeffs & residual check
            mat = []
            for p_idx, (e1, e2, e3) in enumerate(self.pts_e):
                mvals = [eval_mon(m, e1, e2, e3) for m in mons]
                for bit in range(6):
                    row_a = 0
                    for j, mv in enumerate(mvals):
                        if (mv >> bit) & 1:
                            row_a |= 1 << j
                    row_idx = 6 * p_idx + bit
                    mat.append([row_a, 1 << row_idx])
            # Gauss-Jordan over F_2 on the nm columns
            r = 0
            for col in range(nm):
                piv = -1
                for i in range(r, len(mat)):
                    if (mat[i][0] >> col) & 1:
                        piv = i
                        break
                assert piv >= 0, f"Binary evaluation matrix rank deficient at degree {d}"
                mat[r], mat[piv] = mat[piv], mat[r]
                pa, pb = mat[r]
                for i in range(len(mat)):
                    if i != r and ((mat[i][0] >> col) & 1):
                        mat[i][0] ^= pa
                        mat[i][1] ^= pb
                r += 1
            assert r == nm
            # Rows 0..nm-1 give coefficients; rows nm..n_rows-1 are parity checks (must dot to 0)
            coeff_masks = [mat[i][1] for i in range(nm)]
            check_masks = [mat[i][1] for i in range(nm, len(mat))]
            self.cache[d] = (mons, coeff_masks, check_masks)

    def fit_f2_poly(self, d, vals):
        """
        Return (ok, poly_mon_list) certifying whether `vals` (at self.pts_e) equals
        the evaluation of a unique homogeneous F_2-polynomial of weighted degree d.
        """
        if d < 0 or d % 2 != 0:
            return all(v == 0 for v in vals), []
        mons, coeff_masks, check_masks = self.cache[d]
        rhs = 0
        for p_idx, v in enumerate(vals):
            if v:
                rhs |= v << (6 * p_idx)
        for cm in check_masks:
            if (rhs & cm).bit_count() & 1:
                return False, []
        poly = [mons[j] for j, cm in enumerate(coeff_masks) if (rhs & cm).bit_count() & 1]
        return True, poly


# ============================================================================
# 3. Planar Web & 3-Variable GF(64) Reduction / Transfer Engine
# ============================================================================
class PlanarWeb:
    def __init__(self, adj, endpoints, circles=None):
        self.adj = {u: list(es) for u, es in adj.items()}
        self.endpoints = dict(endpoints)
        self.circles = list(circles) if circles else []

    def copy(self):
        return PlanarWeb(self.adj, self.endpoints, self.circles)

    def is_empty(self):
        return not self.adj and not self.circles

    def other(self, e, u):
        a, b = self.endpoints[e]
        return b if a == u else a

    def has_bridge(self):
        for e, (u, v) in self.endpoints.items():
            if u == v:
                continue
            vis = {u}
            stack = [u]
            while stack:
                x = stack.pop()
                for ee in self.adj[x]:
                    if ee == e:
                        continue
                    y = self.other(ee, x)
                    if y == v:
                        break
                    if y not in vis:
                        vis.add(y)
                        stack.append(y)
                else:
                    continue
                break
            else:
                return True
        return False

    def faces(self):
        vis = set()
        out = []
        for u, es in self.adj.items():
            for e in es:
                if (u, e) in vis:
                    continue
                f = []
                cu, ce = u, e
                while (cu, ce) not in vis:
                    vis.add((cu, ce))
                    cv = self.other(ce, cu)
                    f.append((cu, ce, cv))
                    row = self.adj[cv]
                    ce = row[(row.index(ce) - 1) % 3]
                    cu = cv
                out.append(f)
        return out


def make_web_from_ccw(adj_list):
    endpoints = {}
    emap = {}
    eid = 0
    for u, nbrs in enumerate(adj_list):
        for v in nbrs:
            if u < v:
                endpoints[eid] = (u, v)
                emap[(u, v)] = emap[(v, u)] = eid
                eid += 1
    adj = {u: [emap[(u, v)] for v in nbrs] for u, nbrs in enumerate(adj_list)}
    return PlanarWeb(adj, endpoints, []), [eid]


def enumerate_tait_web(web):
    e_list = sorted(web.endpoints.keys()) + sorted(web.circles)
    n_ge = len(web.endpoints)
    n_c = len(web.circles)
    if n_ge == 0 and n_c == 0:
        return e_list, [((), 0)], {(): 0}
    verts = sorted(web.adj.keys())
    v_idx = {v: i for i, v in enumerate(verts)}
    ge_list = sorted(web.endpoints.keys())
    ge_uv = [(v_idx[web.endpoints[e][0]], v_idx[web.endpoints[e][1]]) for e in ge_list]
    v_used = [0] * len(verts)
    col = [-1] * n_ge
    base_cols = []

    def dfs(done):
        if done == n_ge:
            base_cols.append(tuple(col))
            return
        best_e, best_cnt = -1, 4
        for i in range(n_ge):
            if col[i] != -1:
                continue
            u, v = ge_uv[i]
            av = 7 & ~(v_used[u] | v_used[v])
            cnt = av.bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt, best_e = cnt, i
                if cnt == 1:
                    break
        u, v = ge_uv[best_e]
        av = 7 & ~(v_used[u] | v_used[v])
        for c in range(3):
            if (av >> c) & 1:
                col[best_e] = c
                v_used[u] |= 1 << c
                v_used[v] |= 1 << c
                dfs(done + 1)
                v_used[u] &= ~(1 << c)
                v_used[v] &= ~(1 << c)
                col[best_e] = -1

    dfs(0)
    full_cols = []
    if n_c == 0:
        full_cols = [(c, 0) for c in base_cols]
    else:
        c_combos = [()]
        for _ in range(n_c):
            c_combos = [cc + (x,) for cc in c_combos for x in (0, 1, 2)]
        for c in base_cols:
            for cc in c_combos:
                full_cols.append((c + cc, 0))
    c_idx = {c: i for i, (c, _) in enumerate(full_cols)}
    return e_list, full_cols, c_idx


def ih_move(web, e):
    u, v = web.endpoints[e]
    if u == v:
        return None
    iu, iv = web.adj[u].index(e), web.adj[v].index(e)
    ea, eb = web.adj[u][(iu + 1) % 3], web.adj[u][(iu + 2) % 3]
    ec, ed = web.adj[v][(iv + 1) % 3], web.adj[v][(iv + 2) % 3]
    if len({ea, eb, ec, ed}) < 4:
        return None
    w = web.copy()
    w.adj[u] = [e, ed, ea]
    w.adj[v] = [e, eb, ec]
    x_d = w.other(ed, v)
    w.endpoints[ed] = (u, x_d)
    x_b = w.other(eb, u)
    w.endpoints[eb] = (v, x_b)
    return w, (e, ea, ed, ec, eb)


def apply_transfer_gf64(vecs_in, degs_in, K1_data, K2_data, step_deg, map_fn, xs, inv_deltas):
    e1_list, t1_list, t1_idx = K1_data
    e2_list, t2_list, _ = K2_data
    e2_pos = {e: i for i, e in enumerate(e2_list)}
    T2 = len(t2_list)
    mul = F.mul
    rows = [[] for _ in range(T2)]
    for i2, (c2, _) in enumerate(t2_list):
        for c1, chi01, chi02, chi12, (d0, d1, d2) in map_fn(c2, e2_pos):
            i1 = t1_idx.get(c1)
            if i1 is None:
                continue
            w = 1
            if d0:
                w = mul[w][F.pow(xs[0], d0)]
            if d1:
                w = mul[w][F.pow(xs[1], d1)]
            if d2:
                w = mul[w][F.pow(xs[2], d2)]
            if not w:
                continue
            if chi01:
                w = mul[w][F.pow(inv_deltas[0], chi01)]
            if chi02:
                w = mul[w][F.pow(inv_deltas[1], chi02)]
            if chi12:
                w = mul[w][F.pow(inv_deltas[2], chi12)]
            rows[i2].append((i1, w))
    vecs_out, degs_out = [], []
    for v_in, d_in in zip(vecs_in, degs_in):
        v_out = [0] * T2
        for i2, terms in enumerate(rows):
            acc = 0
            for i1, w in terms:
                val = v_in[i1]
                if val:
                    acc ^= mul[val][w]
            v_out[i2] = acc
        vecs_out.append(v_out)
        degs_out.append(d_in + step_deg)
    return vecs_out, degs_out


def check_patch_sphere(web):
    """Each reduction disk lies on a connected sphere, down to the last circle."""
    if web.circles:
        assert len(web.circles) == 1 and not web.adj and not web.endpoints
    if not web.adj:
        return
    assert all(len(r) == len(set(r)) == 3 for r in web.adj.values())
    assert all(u != v and e in web.adj[u] and e in web.adj[v]
               for e, (u, v) in web.endpoints.items())
    assert 3*len(web.adj) == 2*len(web.endpoints)
    seen = set()
    stack = [next(iter(web.adj))]
    while stack:
        u = stack.pop()
        if u not in seen:
            seen.add(u)
            stack.extend(web.other(e, u) for e in web.adj[u])
    assert len(seen) == len(web.adj)
    assert len(seen) - len(web.endpoints) + len(web.faces()) == 2


def reduce_web_basis_gf64(web, next_eid, xs, inv_deltas, check_disk=False):
    if check_disk:
        check_patch_sphere(web)
    if web.is_empty():
        return enumerate_tait_web(web), [[1]], [0]
    if web.has_bridge():
        return None
    if web.circles:
        c_eid = web.circles[0]
        w1 = web.copy()
        w1.circles.remove(c_eid)
        sub = reduce_web_basis_gf64(w1, next_eid, xs, inv_deltas, check_disk)
        if sub is None:
            return None
        K1_data, v1, d1 = sub
        K2_data = enumerate_tait_web(web)
        e1_in_e2 = [K2_data[0].index(e) for e in K1_data[0]]
        all_v, all_d = [], []
        for nd, sdeg in ((0, -2), (1, 0), (2, 2)):
            def map_disk(c2, e2_pos, nd=nd):
                cc = c2[e2_pos[c_eid]]
                c1 = tuple(c2[p] for p in e1_in_e2)
                dots = [0, 0, 0]
                dots[cc] = nd
                return [(c1, int(cc in (0, 1)), int(cc in (0, 2)), int(cc in (1, 2)), tuple(dots))]
            vo, do = apply_transfer_gf64(v1, d1, K1_data, K2_data, sdeg, map_disk, xs, inv_deltas)
            all_v.extend(vo)
            all_d.extend(do)
        return K2_data, all_v, all_d

    faces = web.faces()
    bigon = next((f for f in faces if len(f) == 2), None)
    if bigon is not None:
        (u, e_a, v), (_, e_b, _) = bigon
        eu = next(e for e in web.adj[u] if e != e_a and e != e_b)
        ev = next(e for e in web.adj[v] if e != e_a and e != e_b)
        w1 = web.copy()
        del w1.adj[u], w1.adj[v], w1.endpoints[e_a], w1.endpoints[e_b]
        new_e = next_eid[0]
        next_eid[0] += 1
        if eu == ev:
            del w1.endpoints[eu]
            w1.circles.append(new_e)
        else:
            nu, nv = web.other(eu, u), web.other(ev, v)
            del w1.endpoints[eu], w1.endpoints[ev]
            w1.endpoints[new_e] = (nu, nv)
            w1.adj[nu][w1.adj[nu].index(eu)] = new_e
            w1.adj[nv][w1.adj[nv].index(ev)] = new_e
        sub = reduce_web_basis_gf64(w1, next_eid, xs, inv_deltas, check_disk)
        if sub is None:
            return None
        K1_data, v1, d1 = sub
        K2_data = enumerate_tait_web(web)
        e2_pos_map = {e: i for i, e in enumerate(K2_data[0])}
        pos_in_e2 = [e2_pos_map[eu] if e == new_e else e2_pos_map[e] for e in K1_data[0]]
        all_v, all_d = [], []
        for nd, sdeg in ((0, -1), (1, 1)):
            def map_bigon(c2, e2_pos, nd=nd):
                ca, c0 = c2[e2_pos[e_a]], c2[e2_pos[eu]]
                c1 = tuple(c2[p] for p in pos_in_e2)
                dots = [0, 0, 0]
                dots[ca] = nd
                return [(c1, int(c0 == 2), int(c0 == 1), int(c0 == 0), tuple(dots))]
            vo, do = apply_transfer_gf64(v1, d1, K1_data, K2_data, sdeg, map_bigon, xs, inv_deltas)
            all_v.extend(vo)
            all_d.extend(do)
        return K2_data, all_v, all_d

    tri = next((f for f in faces if len(f) == 3 and len({x[0] for x in f}) == 3), None)
    if tri is not None:
        verts_t = [x[0] for x in tri]
        edges_t = [x[1] for x in tri]
        ext = [next(e for e in web.adj[v] if e not in edges_t) for v in verts_t]
        w1 = web.copy()
        v_new = max(w1.adj.keys()) + 1
        for v in verts_t:
            del w1.adj[v]
        for e in edges_t:
            del w1.endpoints[e]
        for v, ee in zip(verts_t, ext):
            a, b = w1.endpoints[ee]
            w1.endpoints[ee] = (v_new if a == v else a, v_new if b == v else b)
        w1.adj[v_new] = [ext[0], ext[1], ext[2]]
        sub = reduce_web_basis_gf64(w1, next_eid, xs, inv_deltas, check_disk)
        if sub is None:
            return None
        K1_data, v1, d1 = sub
        K2_data = enumerate_tait_web(web)
        e2_pos_map = {e: i for i, e in enumerate(K2_data[0])}
        pos_in_e2 = [e2_pos_map[e] for e in K1_data[0]]
        vo, do = apply_transfer_gf64(
            v1, d1, K1_data, K2_data, 0,
            lambda c2, _: [(tuple(c2[p] for p in pos_in_e2), 0, 0, 0, (0, 0, 0))],
            xs, inv_deltas,
        )
        return K2_data, vo, do

    for sq in (f for f in faces if len(f) == 4 and len({x[0] for x in f}) == 4):
        verts_s = [x[0] for x in sq]
        edges_s = [x[1] for x in sq]
        ext = [next(e for e in web.adj[v] if e not in edges_s) for v in verts_s]

        def make_sq_red(pair1, pair2):
            w = web.copy()
            for v in verts_s:
                del w.adj[v]
            for e in edges_s:
                del w.endpoints[e]
            new_edges = []
            for ia, ib in (pair1, pair2):
                ea, eb = ext[ia], ext[ib]
                va, vb = verts_s[ia], verts_s[ib]
                ne = next_eid[0]
                next_eid[0] += 1
                if ea == eb:
                    del w.endpoints[ea]
                    w.circles.append(ne)
                else:
                    na, nb = web.other(ea, va), web.other(eb, vb)
                    del w.endpoints[ea], w.endpoints[eb]
                    w.endpoints[ne] = (na, nb)
                    w.adj[na][w.adj[na].index(ea)] = ne
                    w.adj[nb][w.adj[nb].index(eb)] = ne
                new_edges.append((ne, ea))
            return w, new_edges

        w4a, ne_a = make_sq_red((0, 1), (2, 3))
        sub_a = reduce_web_basis_gf64(w4a, next_eid, xs, inv_deltas, check_disk)
        if sub_a is None:
            continue
        w4b, ne_b = make_sq_red((1, 2), (3, 0))
        sub_b = reduce_web_basis_gf64(w4b, next_eid, xs, inv_deltas, check_disk)
        if sub_b is None:
            continue
        K2_data = enumerate_tait_web(web)
        e2_pos_map = {e: i for i, e in enumerate(K2_data[0])}
        all_v, all_d = [], []
        for (K1_data, v1, d1), ne_info, p1, sq_e_pair in (
            (sub_a, ne_a, (0, 1), (edges_s[0], edges_s[2])),
            (sub_b, ne_b, (1, 2), (edges_s[1], edges_s[3])),
        ):
            ne_map = dict(ne_info)
            pos_in_e2 = [e2_pos_map[ne_map[e]] if e in ne_map else e2_pos_map[e] for e in K1_data[0]]
            i0, i1 = p1
            i2, i3 = (i0 + 2) % 4, (i1 + 2) % 4
            s_par = sq_e_pair[0]

            def map_sq(c2, e2_pos, pos_map=pos_in_e2, la=ext[i0], lb=ext[i1], lc=ext[i2], ld=ext[i3], sp=s_par):
                ca, cb, cc, cd = c2[e2_pos[la]], c2[e2_pos[lb]], c2[e2_pos[lc]], c2[e2_pos[ld]]
                if ca != cb or cc != cd:
                    return []
                c1 = tuple(c2[p] for p in pos_map)
                if ca != cc:
                    return [(c1, 0, 0, 0, (0, 0, 0))]
                c_par = c2[e2_pos[sp]]
                c_perp = 3 - ca - c_par
                def gc(x, y):
                    s = {x, y}
                    if s == {ca, c_par}:
                        return 0
                    return -1 if s == {ca, c_perp} else 1
                return [(c1, gc(0, 1), gc(0, 2), gc(1, 2), (0, 0, 0))]

            vo, do = apply_transfer_gf64(v1, d1, K1_data, K2_data, 0, map_sq, xs, inv_deltas)
            all_v.extend(vo)
            all_d.extend(do)
        return K2_data, all_v, all_d
    return None


# ============================================================================
# 4. Five Benchmark Fullerenes (exact CCW planar embeddings)
# ============================================================================
BENCHMARKS = {
    "C20#1(Ih)": (
        60, 2, [-3],
        [[4, 7, 1], [0, 9, 2], [1, 11, 3], [2, 13, 4], [3, 5, 0], [4, 14, 6], [5, 16, 7],
         [6, 8, 0], [7, 17, 9], [8, 10, 1], [9, 18, 11], [10, 12, 2], [11, 19, 13], [12, 14, 3],
         [13, 15, 5], [14, 19, 16], [15, 17, 6], [16, 18, 8], [17, 19, 10], [18, 15, 12]],
    ),
    "C24#1(D6d)": (
        120, 0, [],
        [[4, 7, 1], [0, 9, 2], [1, 11, 3], [2, 13, 4], [3, 5, 0], [4, 15, 6], [5, 17, 7],
         [6, 8, 0], [7, 18, 9], [8, 10, 1], [9, 20, 11], [10, 12, 2], [11, 21, 13], [12, 14, 3],
         [13, 22, 15], [14, 16, 5], [15, 23, 17], [16, 18, 6], [17, 19, 8], [18, 23, 20],
         [19, 21, 10], [20, 22, 12], [21, 23, 14], [22, 19, 16]],
    ),
    "C30#1(C2v)": (
        96, 2, [-4],
        [[4, 7, 1], [0, 9, 2], [1, 11, 3], [2, 14, 4], [3, 5, 0], [4, 16, 6], [5, 18, 7],
         [6, 8, 0], [7, 20, 9], [8, 10, 1], [9, 22, 11], [10, 12, 2], [11, 23, 13], [12, 25, 14],
         [13, 15, 3], [14, 26, 16], [15, 17, 5], [16, 27, 18], [17, 19, 6], [18, 28, 20],
         [19, 21, 8], [20, 29, 22], [21, 23, 10], [22, 24, 12], [23, 29, 25], [24, 26, 13],
         [25, 27, 15], [26, 28, 17], [27, 29, 19], [28, 24, 21]],
    ),
    "C28#2(Td)": (
        180, 2, [-5],
        [[4, 7, 1], [0, 9, 2], [1, 12, 3], [2, 14, 4], [3, 5, 0], [4, 16, 6], [5, 18, 7],
         [6, 8, 0], [7, 20, 9], [8, 10, 1], [9, 21, 11], [10, 23, 12], [11, 13, 2], [12, 24, 14],
         [13, 15, 3], [14, 25, 16], [15, 17, 5], [16, 26, 18], [17, 19, 6], [18, 27, 20],
         [19, 21, 8], [20, 22, 10], [21, 27, 23], [22, 24, 11], [23, 25, 13], [24, 26, 15],
         [25, 27, 17], [26, 22, 19]],
    ),
    "C26#1(D3h)": (
        192, 4, [-5, -3],
        [[4, 7, 1], [0, 9, 2], [1, 11, 3], [2, 13, 4], [3, 5, 0], [4, 15, 6], [5, 17, 7],
         [6, 8, 0], [7, 19, 9], [8, 10, 1], [9, 20, 11], [10, 12, 2], [11, 22, 13], [12, 14, 3],
         [13, 23, 15], [14, 16, 5], [15, 24, 17], [16, 18, 6], [17, 25, 19], [18, 20, 8],
         [19, 21, 10], [20, 25, 22], [21, 23, 12], [22, 24, 14], [23, 25, 16], [24, 21, 18]],
    ),
}


def get_1step_foams(web, next_eid, K_data, xs, check_disk=False):
    if check_disk:
        check_patch_sphere(web)
    x0, x1, x2 = xs
    inv_d = (F.inv[F.sqrt[x0 ^ x1]], F.inv[F.sqrt[x0 ^ x2]], F.inv[F.sqrt[x1 ^ x2]])
    e_pos_K = {ee: i for i, ee in enumerate(K_data[0])}
    out = []
    for e in sorted(web.endpoints.keys()):
        res = ih_move(web, e)
        if res is None:
            continue
        w1, (_, ea, ed, ec, eb) = res
        sub = reduce_web_basis_gf64(w1, [next_eid[0]], xs, inv_d, check_disk)
        if sub is None:
            continue
        K1_data, v1, d1 = sub
        pos_in_e2 = [e_pos_K[ee] for ee in K1_data[0]]

        def map_ih(c2, e2_pos, ea=ea, ed=ed, ec=ec, eb=eb, pim=pos_in_e2):
            ca, cd, cc, cb = c2[e2_pos[ea]], c2[e2_pos[ed]], c2[e2_pos[ec]], c2[e2_pos[eb]]
            if ca != cc or cd != cb or ca == cd:
                return []
            c1 = tuple(c2[p] for p in pim)
            s = {ca, cd}
            return [(c1, -int(s == {0, 1}), -int(s == {0, 2}), -int(s == {1, 2}), (0, 0, 0))]

        vo, do = apply_transfer_gf64(v1, d1, K1_data, K_data, 1, map_ih, xs, inv_d)
        out.extend(zip(do, vo))
    return out


def solve_binary_system_solution(cols_gf64, rhs_gf64):
    """If rhs_gf64 is an F_2-linear combination of cols_gf64, return (True, bitmask); else (False, 0)."""
    n_pts = len(rhs_gf64)
    n_cols = len(cols_gf64)
    rows = []
    for p in range(n_pts):
        for bit in range(6):
            mask = 0
            for j in range(n_cols):
                if (cols_gf64[j][p] >> bit) & 1:
                    mask |= 1 << j
            if (rhs_gf64[p] >> bit) & 1:
                mask |= 1 << n_cols
            rows.append(mask)
    pivs = {}
    for x in rows:
        while x:
            b = (x & -x).bit_length() - 1
            if b == n_cols:
                return False, 0
            if b in pivs:
                x ^= pivs[b]
            else:
                pivs[b] = x
                break
    # Back-substitute (set free vars to 0)
    sol = 0
    for b in sorted(pivs.keys(), reverse=True):
        row = pivs[b]
        rhs_bit = (row >> n_cols) & 1
        higher = (row & ~((1 << (b + 1)) - 1)) & ((1 << n_cols) - 1)
        val = rhs_bit ^ ((higher & sol).bit_count() & 1)
        if val:
            sol |= 1 << b
    return True, sol


def decompose_PD(cert, deg_total, rhs_vals):
    """
    Solve P*q + D*r = rhs_vals in R_{deg_total} over F_2, where P=E_1^2+E_2 (deg 4), D=E_1E_2+E_3 (deg 6).
    Returns (ok, q_vals, r_vals) evaluated at cert.pts_e.
    """
    mul = F.mul
    n_pts = len(cert.pts_xs)
    mons_q = monomials_of_deg(deg_total - 4)
    mons_r = monomials_of_deg(deg_total - 6)
    cols = []
    for m in mons_q:
        cols.append([mul[cert.Ps[p]][eval_mon(m, *cert.pts_e[p])] for p in range(n_pts)])
    for m in mons_r:
        cols.append([mul[cert.Ds[p]][eval_mon(m, *cert.pts_e[p])] for p in range(n_pts)])
    ok, sol = solve_binary_system_solution(cols, rhs_vals)
    if not ok:
        return False, None, None
    q_vals = [0] * n_pts
    for j, m in enumerate(mons_q):
        if (sol >> j) & 1:
            for p in range(n_pts):
                q_vals[p] ^= eval_mon(m, *cert.pts_e[p])
    r_vals = [0] * n_pts
    off = len(mons_q)
    for j, m in enumerate(mons_r):
        if (sol >> (off + j)) & 1:
            for p in range(n_pts):
                r_vals[p] ^= eval_mon(m, *cert.pts_e[p])
    return True, q_vals, r_vals


def kempe_classes_with_cycles(web, K_data):
    """Partition Tait colorings into Kempe classes, recording (d01, d02, d12) per coloring."""
    e_list, t_list, _ = K_data
    T = len(t_list)
    e_uv = [web.endpoints[e] for e in e_list]
    v_es = {u: [e_list.index(e) for e in es] for u, es in web.adj.items()}
    c_to_i = {c: i for i, (c, _) in enumerate(t_list)}
    parent = list(range(T))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    cycs = [None] * T
    for i, (c, _) in enumerate(t_list):
        ds = []
        for a, b in ((0, 1), (0, 2), (1, 2)):
            vis = set()
            ncyc = 0
            for e0 in range(len(e_list)):
                if e0 in vis or c[e0] not in (a, b):
                    continue
                cyc = [e0]
                vis.add(e0)
                for ce in cyc:
                    u, v = e_uv[ce]
                    for w in (u, v):
                        for ne in v_es[w]:
                            if ne not in vis and c[ne] in (a, b):
                                vis.add(ne)
                                cyc.append(ne)
                ncyc += 1
                cn = list(c)
                for ce in cyc:
                    cn[ce] = b if cn[ce] == a else a
                ra, rb = find(i), find(c_to_i[tuple(cn)])
                if ra != rb:
                    parent[ra] = rb
            ds.append(ncyc)
        cycs[i] = tuple(ds)

    groups = {}
    for i in range(T):
        groups.setdefault(find(i), {})[i] = cycs[i]
    out = []
    for cl in groups.values():
        totals = {sum(v) for v in cl.values()}
        out.append((totals.pop() if len(totals) == 1 else None, cl))
    return out


def homogeneous_cone_vec(T, cl_dict, xs):
    """Evaluate 1_{c in kappa} * prod_{i<j} (x_i + x_j)^{-d_ij(c)/2} at xs in GF(64)^3."""
    x0, x1, x2 = xs
    inv_d = (F.inv[F.sqrt[x0 ^ x1]], F.inv[F.sqrt[x0 ^ x2]], F.inv[F.sqrt[x1 ^ x2]])
    v = [0] * T
    for idx, (d01, d02, d12) in cl_dict.items():
        val = 1
        if d01:
            val = F.mul[val][F.pow(inv_d[0], d01)]
        if d02:
            val = F.mul[val][F.pow(inv_d[1], d02)]
        if d12:
            val = F.mul[val][F.pow(inv_d[2], d12)]
        v[idx] = val
    return v


def gf64_row_rank(rows):
    basis = {}
    for s in rows:
        v = list(s)
        for k in reversed(range(len(v))):
            if not v[k]:
                continue
            if k not in basis:
                a = F.inv[v[k]]
                basis[k] = [F.mul[a][x] for x in v]
                break
            t = F.mul[v[k]]
            v = [x ^ t[y] for x, y in zip(v, basis[k])]
    return len(basis)


def verify_3var_theorem(cert):
    """
    Certifies Theorem 1.2 (Discriminant Determinant Law & complete-intersection
    module splittings over R = F_2[E_1, E_2, E_3]) on all 5 benchmark fullerenes
    using full-rank F_2 binary evaluation matrices (cert.cache).
    """
    t0 = time.time()
    mul = F.mul
    w_kr, w2_kr = F.exp[21], F.exp[42]
    n_pts = len(cert.pts_xs)
    saved_states = {}

    for name, (exp_T, exp_drop, exp_u_degs, adj) in BENCHMARKS.items():
        web, next_eid = make_web_from_ccw(adj)
        K_data = enumerate_tait_web(web)
        T = len(K_data[1])
        assert T == exp_T

        # Choose minimal degree-ordered F_2[E_3]-basis at the KR point (1, w, w^2)
        regular = name in ("C20#1(Ih)", "C28#2(Td)")
        kr_vecs = get_1step_foams(web, next_eid, K_data, (1, w_kr, w2_kr), check_disk=regular)
        if regular:
            assert len(kr_vecs) == (2160 if exp_T == 60 else 8496)
            print(f"[PASS] {name} spherical I-H paths, {len(kr_vecs)} dotted words.")
        N_all = len(kr_vecs)
        order = sorted(range(N_all), key=lambda i: kr_vecs[i][0])
        chosen = []
        pivs = {}
        for idx in order:
            d, v = kr_vecs[idx]
            cur = v[:]
            for col in range(T):
                if cur[col]:
                    if col in pivs:
                        prow, fac = pivs[col], cur[col]
                        for c in range(col, T):
                            if prow[c]:
                                cur[c] ^= mul[fac][prow[c]]
                    else:
                        inv_c = F.inv[cur[col]]
                        pivs[col] = [mul[x][inv_c] for x in cur]
                        chosen.append((idx, d))
                        break
            if len(chosen) == T:
                break
        assert len(chosen) == T
        # Exact degree-sum identity 2 * sum(b_i) == 6 * delta (no floor division)
        assert 2 * sum(d for _, d in chosen) == 6 * exp_drop, f"{name}: 2*sum(b_i) != 6*delta"
        drop = exp_drop

        # Evaluate G_R, det(G_R), M_coeff = G_R^{-1} B, and all 1-step foams at all 15 GF(64) points
        eval_G, eval_M, eval_vecs, det_vals = [], [], [], []
        for xs in cert.pts_xs:
            vecs = get_1step_foams(web, next_eid, K_data, xs)
            B = [vecs[idx][1] for idx, _ in chosen]
            G = [[0] * T for _ in range(T)]
            for i in range(T):
                bi = B[i]
                for j in range(i, T):
                    bj = B[j]
                    acc = 0
                    for k in range(T):
                        if bi[k] and bj[k]:
                            acc ^= mul[bi[k]][bj[k]]
                    G[i][j] = G[j][i] = acc
            det_vals.append(gf64_det(G))
            Ginv = gf64_invert(G)
            assert Ginv is not None
            M_coeff = [[0] * T for _ in range(T)]
            for i in range(T):
                gi = Ginv[i]
                row_m = M_coeff[i]
                for j in range(T):
                    gij = gi[j]
                    if gij:
                        bj = B[j]
                        for k in range(T):
                            if bj[k]:
                                row_m[k] ^= mul[gij][bj[k]]
            eval_G.append(G)
            eval_M.append(M_coeff)
            eval_vecs.append(vecs)

        # (A) Certify det(G_R(F_0)) = D^{drop} in R_{6*drop} via injective F_2 evaluation
        expected_det = [F.pow(D, drop) for D in cert.Ds]
        diff_det = [a ^ b for a, b in zip(det_vals, expected_det)]
        ok_det, poly_det = cert.fit_f2_poly(6 * drop, diff_det)
        assert ok_det and poly_det == [], f"{name}: det(G_R) != D^{drop}"

        # (B) Extract independent reflexive generators u_r = (1/D) sum_i q^{(r)}_i v_i from witness 1-step foams
        ratio0 = mul[cert.Ps[0]][F.inv[cert.Ds[0]]]
        chosen_set = {idx for idx, _ in chosen}
        non_chosen = [i for i in range(N_all) if i not in chosen_set]
        pole_masks_by_di = {}
        witness_for_mask = {}
        for w_idx in non_chosen:
            dw, wv = eval_vecs[0][w_idx]
            masks_here = {}
            for i in range(T):
                di = chosen[i][1]
                if dw < di:
                    row_m = eval_M[0][i]
                    acc = 0
                    for k in range(T):
                        if row_m[k] and wv[k]:
                            acc ^= mul[row_m[k]][wv[k]]
                    if acc:
                        assert acc == ratio0, f"{name}: unexpected negative-degree pole"
                        masks_here[di] = masks_here.get(di, 0) | (1 << i)
            for di, msk in masks_here.items():
                if dw == di - 2:
                    pole_masks_by_di.setdefault(di, set()).add(msk)
                    witness_for_mask.setdefault((di, msk), w_idx)

        u_gens = []  # list of (du, top_mask, q_table[T][n_pts], pivot_i, witness_w_idx)
        for di, mset in sorted(pole_masks_by_di.items()):
            basis = []
            for msk in sorted(mset):
                x = msk
                for b in basis:
                    if (x ^ b) < x:
                        x ^= b
                if x:
                    basis.append(x)
                    basis.sort(reverse=True)
                    w_idx = witness_for_mask[(di, msk)]
                    du = di - 6
                    dw = eval_vecs[0][w_idx][0]
                    assert dw == du + 4
                    q_table = []
                    for i in range(T):
                        di_c = chosen[i][1]
                        dc_vals = []
                        for p in range(n_pts):
                            row_m = eval_M[p][i]
                            wv = eval_vecs[p][w_idx][1]
                            acc = 0
                            for k in range(T):
                                if row_m[k] and wv[k]:
                                    acc ^= mul[row_m[k]][wv[k]]
                            dc_vals.append(mul[acc][cert.Ds[p]])
                        ok_d, _ = cert.fit_f2_poly(dw - di_c + 6, dc_vals)
                        assert ok_d, f"{name}: D*c_{i}(witness) not in R"
                        ok_pd, qv, _ = decompose_PD(cert, dw - di_c + 6, dc_vals)
                        assert ok_pd, f"{name}: witness coord {i} not in (P,D)"
                        q_table.append(qv)
                    piv_i = (msk & -msk).bit_length() - 1
                    u_gens.append((du, msk, q_table, piv_i, w_idx))

        assert sorted(u[0] for u in u_gens) == sorted(exp_u_degs), (
            f"{name}: u_degs={[u[0] for u in u_gens]} != {exp_u_degs}"
        )
        # Verify pivot-row unitriangularity (proving F_0 = B (+) sum R Q_s and F_1 = B (+) sum R u_s)
        for s_idx, (du_s, _, q_s, piv_s, _) in enumerate(u_gens):
            assert all(v == 1 for v in q_s[piv_s]), f"{name}: Q_{s_idx} pivot coeff != 1"
            for t_idx, (du_t, _, _, piv_t, _) in enumerate(u_gens):
                if du_s < du_t:
                    assert all(v == 0 for v in q_s[piv_t]), f"{name}: pivot matrix not triangular"

        # (C) Certify each u_r in F_0^#: (G_R * q^{(r)})_j / D in R_{dj + du} for ALL j=0..T-1
        for du, _, q_table, _, _ in u_gens:
            for j in range(T):
                dj = chosen[j][1]
                vals = []
                for p in range(n_pts):
                    Gk = eval_G[p]
                    acc = 0
                    for i in range(T):
                        qi = q_table[i][p]
                        if qi and Gk[j][i]:
                            acc ^= mul[Gk[j][i]][qi]
                    vals.append(mul[acc][F.inv[cert.Ds[p]]])
                ok, _ = cert.fit_f2_poly(dj + du, vals)
                assert ok, f"{name}: u (deg {du}) failed F_0^# check at j={j}"

        # (D) Certify BOTH inclusions of M_1(K) = F_0 + sum_r (E_1^2 + E_2) R * u_r
        for w_idx in non_chosen:
            dw = eval_vecs[0][w_idx][0]
            c_all = [[0] * n_pts for _ in range(T)]
            for p in range(n_pts):
                Mp = eval_M[p]
                wv = eval_vecs[p][w_idx][1]
                for i in range(T):
                    row_m = Mp[i]
                    acc = 0
                    for k in range(T):
                        if row_m[k] and wv[k]:
                            acc ^= mul[row_m[k]][wv[k]]
                    c_all[i][p] = acc

            if not u_gens:
                for i in range(T):
                    ok, _ = cert.fit_f2_poly(dw - chosen[i][1], c_all[i])
                    assert ok, f"{name}: free-module check failed at w={w_idx}, i={i}"
            else:
                h_list = [None] * len(u_gens)
                for r_idx in sorted(range(len(u_gens)), key=lambda r: u_gens[r][0], reverse=True):
                    du, _, _, piv_i, _ = u_gens[r_idx]
                    di_p = chosen[piv_i][1]
                    dc_piv = []
                    for p in range(n_pts):
                        val = mul[c_all[piv_i][p]][cert.Ds[p]]
                        Pp = cert.Ps[p]
                        for prev_r in range(len(u_gens)):
                            if h_list[prev_r] is not None:
                                hp = h_list[prev_r][p]
                                qp = u_gens[prev_r][2][piv_i][p]
                                if hp and qp:
                                    val ^= mul[Pp][mul[hp][qp]]
                        dc_piv.append(val)
                    ok_pd, hv, _ = decompose_PD(cert, dw - di_p + 6, dc_piv)
                    assert ok_pd, f"{name}: w={w_idx} pivot {piv_i} not in (P, D)"
                    h_list[r_idx] = hv
                for i in range(T):
                    di = chosen[i][1]
                    rem = []
                    for p in range(n_pts):
                        val = c_all[i][p]
                        invD = F.inv[cert.Ds[p]]
                        Pp = cert.Ps[p]
                        for r_idx, (_, _, q_table, _, _) in enumerate(u_gens):
                            hr = h_list[r_idx][p]
                            qr = q_table[i][p]
                            if hr and qr:
                                val ^= mul[mul[Pp][invD]][mul[hr][qr]]
                        rem.append(val)
                    ok_r, _ = cert.fit_f2_poly(dw - di, rem)
                    assert ok_r, f"{name}: w={w_idx} coord {i} failed M_1 subset check!"

        if name in ("C20#1(Ih)", "C26#1(D3h)", "C28#2(Td)"):
            saved_states[name] = (web, next_eid, K_data, kr_vecs, chosen, eval_M, eval_vecs, u_gens)
        print(
            f"[PASS] 3-var R-cert {name:10s}: T={T:3d}, det(G_R)=D^{drop}, "
            f"u_degs={exp_u_degs}, all {N_all} 1-step foams certified over F_2[E1,E2,E3]."
        )
    print(f"       (3-variable certification completed in {time.time() - t0:.2f}s)")
    return saved_states


# ============================================================================
# 5. Conical Foams on C_20, C_26(D_3h), C_28(T_d) & Full 2-Step C_20 Check
# ============================================================================
def verify_conical_and_2step(cert, states):
    mul = F.mul
    n_pts = len(cert.pts_xs)
    w_kr, w2_kr = F.exp[21], F.exp[42]
    KR = (1, w_kr, w2_kr)

    # --- (A) C_20#1(Ih): 15-point cone parity + ALL 131,760 coords of 2,196 2-step vectors ---
    web, next_eid, K_data, _, chosen, eval_M, eval_vecs, u_gens = states["C20#1(Ih)"]
    T = len(K_data[1])
    assert T == 60
    du, _, q_u, u_piv, w_wit = u_gens[0]
    assert du == -3

    kcls = kempe_classes_with_cycles(web, K_data)
    assert len(kcls) == 10 and all(d == 3 and len(cl) == 6 for d, cl in kcls)

    # Evaluate all 10 normalized cones at all 15 points and compute F_0 coordinates
    cone_coords = []
    for _, cl in kcls:
        coords = [[0] * n_pts for _ in range(T)]
        for p, xs in enumerate(cert.pts_xs):
            cv = homogeneous_cone_vec(T, cl, xs)
            Mp = eval_M[p]
            for i in range(T):
                row_m = Mp[i]
                acc = 0
                for k in range(T):
                    if row_m[k] and cv[k]:
                        acc ^= mul[row_m[k]][cv[k]]
                coords[i][p] = acc
        cone_coords.append(coords)

    # Certify C^+(kappa_j) - C^+(kappa_0) in F_0 for all j=1..9 across ALL 15 points
    for j in range(1, 10):
        for i in range(T):
            diff_v = [cone_coords[j][i][p] ^ cone_coords[0][i][p] for p in range(n_pts)]
            ok, _ = cert.fit_f2_poly(-3 - chosen[i][1], diff_v)
            assert ok, f"C20: cone {j} - cone 0 not in F_0 at coord {i}"
    # Certify D*C^+(kappa_0) in F_0 and C^+(kappa_0) - u_{-3} in F_0 across ALL 15 points
    for i in range(T):
        di = chosen[i][1]
        d_c0 = [mul[cone_coords[0][i][p]][cert.Ds[p]] for p in range(n_pts)]
        ok_d, _ = cert.fit_f2_poly(3 - di, d_c0)
        assert ok_d, f"C20: D * cone_0 not in F_0 at coord {i}"
        diff_u = [cone_coords[0][i][p] ^ mul[q_u[i][p]][F.inv[cert.Ds[p]]] for p in range(n_pts)]
        ok_u, _ = cert.fit_f2_poly(-3 - di, diff_u)
        assert ok_u, f"C20: cone_0 - u_{{-3}} not in F_0 at coord {i}"
    # Certify sum of all 10 cones lies in F_{0,(-3)} and all 9 deg-(-3) basis vectors are 2-cone sums
    for i in range(T):
        sum10_i = [0] * n_pts
        for j in range(10):
            for p in range(n_pts):
                sum10_i[p] ^= cone_coords[j][i][p]
        ok_s, _ = cert.fit_f2_poly(-3 - chosen[i][1], sum10_i)
        assert ok_s
    deg_m3 = [i for i, (_, d) in enumerate(chosen) if d == -3]
    assert len(deg_m3) == 9
    cones_all_pts = [[homogeneous_cone_vec(T, cl, xs) for _, cl in kcls] for xs in cert.pts_xs]
    for bi in deg_m3:
        bv0 = eval_vecs[0][chosen[bi][0]][1]
        active = [j for j, (_, cl) in enumerate(kcls) if bv0[next(iter(cl))] != 0]
        assert len(active) == 2
        j1, j2 = active
        for pt_i in range(n_pts):
            bv = eval_vecs[pt_i][chosen[bi][0]][1]
            expected = [cones_all_pts[pt_i][j1][k] ^ cones_all_pts[pt_i][j2][k] for k in range(T)]
            assert bv == expected

    # Certify ALL 2,196 two-step I-H vectors (ALL 131,760 coordinates) across ALL 15 points!
    e_pos_K = {ee: i for i, ee in enumerate(K_data[0])}
    e1 = sorted(web.endpoints.keys())[0]
    w1, (_, ea1, ed1, ec1, eb1) = ih_move(web, e1)
    K1_data = enumerate_tait_web(w1)
    e_pos_K1 = {ee: i for i, ee in enumerate(K1_data[0])}
    pos1_in_K = [e_pos_K[ee] for ee in K1_data[0]]

    def map_ih1(c2, e2_pos):
        ca, cd, cc, cb = c2[e2_pos[ea1]], c2[e2_pos[ed1]], c2[e2_pos[ec1]], c2[e2_pos[eb1]]
        if ca != cc or cd != cb or ca == cd:
            return []
        c1 = tuple(c2[p] for p in pos1_in_K)
        s = {ca, cd}
        return [(c1, -int(s == {0, 1}), -int(s == {0, 2}), -int(s == {1, 2}), (0, 0, 0))]

    # Collect all 2-step vectors at all 15 points
    two_step_by_pt = [[] for _ in range(n_pts)]
    two_step_degs = None
    for p, xs in enumerate(cert.pts_xs):
        x0, x1, x2 = xs
        inv_d = (F.inv[F.sqrt[x0 ^ x1]], F.inv[F.sqrt[x0 ^ x2]], F.inv[F.sqrt[x1 ^ x2]])
        degs_p = []
        for e2 in sorted(w1.endpoints.keys()):
            res2 = ih_move(w1, e2)
            if res2 is None:
                continue
            w2, (_, ea2, ed2, ec2, eb2) = res2
            sub2 = reduce_web_basis_gf64(w2, [next_eid[0] + 50], xs, inv_d)
            if sub2 is None:
                continue
            K2_data, v2, d2 = sub2
            pos2_in_K1 = [e_pos_K1[ee] for ee in K2_data[0]]

            def map_ih2(c2, e2_pos, ea=ea2, ed=ed2, ec=ec2, eb=eb2, pim=pos2_in_K1):
                ca, cd, cc, cb = c2[e2_pos[ea]], c2[e2_pos[ed]], c2[e2_pos[ec]], c2[e2_pos[eb]]
                if ca != cc or cd != cb or ca == cd:
                    return []
                c1 = tuple(c2[p] for p in pim)
                s = {ca, cd}
                return [(c1, -int(s == {0, 1}), -int(s == {0, 2}), -int(s == {1, 2}), (0, 0, 0))]

            v1_out, d1_out = apply_transfer_gf64(v2, d2, K2_data, K1_data, 1, map_ih2, xs, inv_d)
            v0_out, d0_out = apply_transfer_gf64(v1_out, d1_out, K1_data, K_data, 1, map_ih1, xs, inv_d)
            two_step_by_pt[p].extend(v0_out)
            degs_p.extend(d0_out)
        if two_step_degs is None:
            two_step_degs = degs_p
        else:
            assert degs_p == two_step_degs

    assert len(two_step_degs) == 2196
    deg_counts = Counter(two_step_degs)
    assert [deg_counts[d] for d in range(-3, 8)] == [68, 18, 330, 54, 592, 72, 592, 54, 330, 18, 68]
    di_piv = chosen[u_piv][1]
    for w_i, dw in enumerate(two_step_degs):
        # Extract h in R_{dw - du - 4} at pivot u_piv, then certify ALL 60 coordinates in R_{dw - di}
        dc_piv = []
        for p in range(n_pts):
            row_m = eval_M[p][u_piv]
            wv = two_step_by_pt[p][w_i]
            acc = 0
            for k in range(T):
                if row_m[k] and wv[k]:
                    acc ^= mul[row_m[k]][wv[k]]
            dc_piv.append(mul[acc][cert.Ds[p]])
        ok_pd, hv, _ = decompose_PD(cert, dw - di_piv + 6, dc_piv)
        assert ok_pd, f"C20 2-step vec {w_i} failed (P,D) pivot check"
        for i in range(T):
            di = chosen[i][1]
            rem = []
            for p in range(n_pts):
                row_m = eval_M[p][i]
                wv = two_step_by_pt[p][w_i]
                acc = 0
                for k in range(T):
                    if row_m[k] and wv[k]:
                        acc ^= mul[row_m[k]][wv[k]]
                if hv[p] and q_u[i][p]:
                    acc ^= mul[mul[cert.Ps[p]][F.inv[cert.Ds[p]]]][mul[hv[p]][q_u[i][p]]]
                rem.append(acc)
            ok_r, _ = cert.fit_f2_poly(dw - di, rem)
            assert ok_r, f"C20 2-step vec {w_i} coord {i} escaped M_1(C20)!"
    print(
        "[PASS] C_20 Conical & 2-step: 15-pt cert of C^+(kappa_j)=u_{-3} (mod F_0), sum in F_0, 9 pairs (15 pts), "
        "and all 131,760 coords of 2,196 2-step vectors in M_1(C_20)."
    )

    # --- (B) C_26#1(D_3h): Homogeneous degree -3 cones A, B OUTSIDE F_0, both = u_{-3} (mod F_0) ---
    web26, _, K26, kr26, ch26, M26, _, u26 = states["C26#1(D3h)"]
    T26 = len(K26[1])
    blocks26 = [cl for d, cl in kempe_classes_with_cycles(web26, K26) if d == 3]
    assert len(blocks26) == 2 and all(len(cl) == 6 and set(cl.values()) == {(1, 1, 1)} for cl in blocks26)
    cones26_kr = [homogeneous_cone_vec(T26, cl, KR) for cl in blocks26]
    mn26 = [v for d, v in kr26 if d == -3]
    assert len(mn26) == 654 and gf64_row_rank(mn26) == 31
    assert all(gf64_row_rank(mn26 + [c]) == 32 for c in cones26_kr)
    assert gf64_row_rank(mn26 + cones26_kr) == 32
    assert gf64_row_rank(mn26 + [[a ^ b for a, b in zip(*cones26_kr)]]) == 31
    # Explicit 20-coordinate separating functional lambda
    supp26 = ((2, 3, 22, 25), (1, 5, 6, 7, 12, 13, 15, 16), (0, 4, 10, 11, 23, 24, 26, 27))
    def sep_lambda(v):
        z = 0
        for a, idxs in zip(KR, supp26):
            for idx in idxs:
                z ^= mul[a][v[idx]]
        return z
    assert all(sep_lambda(v) == 0 for v in mn26) and [sep_lambda(c) for c in cones26_kr] == [1, 1]
    # 15-point certification: C^+(A) - u_{-3} in F_0 and C^+(B) - u_{-3} in F_0
    u26_m3 = next(u for u in u26 if u[0] == -3)
    q26_m3 = u26_m3[2]
    for b_idx, cl in enumerate(blocks26):
        for i in range(T26):
            di = ch26[i][1]
            diff_v = []
            for p, xs in enumerate(cert.pts_xs):
                cv = homogeneous_cone_vec(T26, cl, xs)
                row_m = M26[p][i]
                acc = 0
                for k in range(T26):
                    if row_m[k] and cv[k]:
                        acc ^= mul[row_m[k]][cv[k]]
                diff_v.append(acc ^ mul[q26_m3[i][p]][F.inv[cert.Ds[p]]])
            ok, _ = cert.fit_f2_poly(-3 - di, diff_v)
            assert ok, f"C26 cone {b_idx} failed C^+ - u_{{-3}} in F_0 at coord {i}"
    print(
        "[PASS] C_26(D_3h) Cones A, B: outside both F_0 and M_1 (KR rank 31->32, 20-term functional = 1), "
        "15-pt cert C^+(A) = C^+(B) = u_{-3} (mod F_0) and C^+(A)+C^+(B) in F_0."
    )

    # --- (C) C_28#2(T_d): Homogeneous degree -6 cone (size 120, d=6) INSIDE F_0 across all 15 points ---
    web28, _, K28, _, ch28, M28, _, _ = states["C28#2(Td)"]
    T28 = len(K28[1])
    blocks28 = [cl for d, cl in kempe_classes_with_cycles(web28, K28) if d == 6]
    assert len(blocks28) == 1 and len(blocks28[0]) == 120
    cl28 = blocks28[0]
    for i in range(T28):
        di = ch28[i][1]
        vals = []
        for p, xs in enumerate(cert.pts_xs):
            cv = homogeneous_cone_vec(T28, cl28, xs)
            row_m = M28[p][i]
            acc = 0
            for k in range(T28):
                if row_m[k] and cv[k]:
                    acc ^= mul[row_m[k]][cv[k]]
            vals.append(acc)
        ok, _ = cert.fit_f2_poly(-6 - di, vals)
        assert ok, f"C28 degree -6 cone not in F_0 at coord {i}"
    print("[PASS] C_28(T_d) Cone (size 120, deg -6): 15-pt cert C^+(kappa) in F_0.")

    # --- (D) Kempe-class automorphism orbits & stabilizers on C_20, C_26, C_30#1 ---
    def rot_isomorphisms(adj):
        n = len(adj)
        res = []
        for sgn in (1, -1):
            for v0 in range(n):
                for k0 in range(3):
                    mp = [-1] * n
                    mp[0] = v0
                    q_bfs = [(0, adj[0][0], v0, adj[v0][k0])]
                    mp[adj[0][0]] = adj[v0][k0]
                    ok = True
                    while q_bfs and ok:
                        u, v, pu, pv = q_bfs.pop()
                        iu = adj[u].index(v)
                        ipu = adj[pu].index(pv)
                        for step in (1, 2):
                            nu = adj[u][(iu + step) % 3]
                            npu = adj[pu][(ipu + sgn * step) % 3]
                            if mp[nu] == -1:
                                mp[nu] = npu
                                q_bfs.append((u, nu, pu, npu))
                                q_bfs.append((nu, u, npu, pu))
                            elif mp[nu] != npu:
                                ok = False
                                break
                    if ok and -1 not in mp:
                        # Verify full rotation preservation/reversal
                        for u in range(n):
                            nb_u = [mp[x] for x in adj[u]]
                            nb_pu = adj[mp[u]] if sgn == 1 else list(reversed(adj[mp[u]]))
                            if not any(nb_u == nb_pu[r:] + nb_pu[:r] for r in range(3)):
                                ok = False
                                break
                        if ok:
                            res.append((sgn, tuple(mp)))
        # Deduplicate
        return sorted(set(res))

    def perm_order(pm):
        cur = list(range(len(pm)))
        t = 0
        while True:
            t += 1
            cur = [pm[i] for i in cur]
            if cur == list(range(len(pm))):
                return t

    for bname, deg_k, exp_plus, exp_full in (
        ("C20#1(Ih)", 3, [5, 5], [10]),
        ("C26#1(D3h)", 3, [1, 1], [2]),
        ("C30#1(C2v)", 4, [2, 2, 2, 2], [4, 4]),
    ):
        adj_b = BENCHMARKS[bname][-1]
        wb, _ = make_web_from_ccw(adj_b)
        Kb = enumerate_tait_web(wb)
        cls_b = [frozenset(cl.keys()) for d, cl in kempe_classes_with_cycles(wb, Kb) if d == deg_k]
        e_ids = {tuple(sorted(ends)): eid for eid, ends in wb.endpoints.items()}
        acts = []
        for sgn, pm in rot_isomorphisms(adj_b):
            eperm = [e_ids[tuple(sorted((pm[a], pm[b])))] for a, b in wb.endpoints.values()]
            act = tuple(cls_b.index(frozenset(Kb[2][tuple(Kb[1][i][0][t] for t in eperm)] for i in cl)) for cl in cls_b)
            acts.append((sgn, act, perm_order(pm)))
        for full, exp_orb in ((False, exp_plus), (True, exp_full)):
            grp = [a for a in acts if full or a[0] == 1]
            orbs = set(frozenset(a[1][i] for a in grp) for i in range(len(cls_b)))
            assert sorted(len(o) for o in orbs) == exp_orb
            if bname == "C20#1(Ih)" and full:
                stab_orders = Counter(a[2] for a in grp if a[1][0] == 0)
                assert len(grp) == 120 and sum(stab_orders.values()) == 12 and dict(stab_orders) == {1: 1, 2: 3, 3: 8}
            if bname == "C20#1(Ih)" and not full:
                assert len(grp) == 60
            if bname == "C26#1(D3h)":
                assert len(grp) == (12 if full else 6)
    print("[PASS] Kempe-class symmetry actions: C_20 (Aut+: 5+5, I_h: 10, stab A_4={1:1,2:3,3:8}), C_26 (1+1 -> 2), C_30#1 (4+4).")


# ============================================================================
# 6. Surface Webs, Char-2 6x6 Gram Matrix, Toroidal & Higher-Genus Checks
# ============================================================================
def ribbon_faces_and_genus(adj):
    V = len(adj)
    E = 3 * V // 2
    vis = set()
    faces = []
    for u in range(V):
        for v in adj[u]:
            if (u, v) in vis:
                continue
            f = []
            cu, cv = u, v
            while (cu, cv) not in vis:
                vis.add((cu, cv))
                f.append(cu)
                cu, cv = cv, adj[cv][(adj[cv].index(cu) + 1) % 3]
            faces.append(f)
    chi = V - E + len(faces)
    assert chi % 2 == 0
    return faces, Counter(len(f) for f in faces), (2 - chi) // 2


def enumerate_tait_and_vigneron(adj):
    V = len(adj)
    edges, emap = [], {}
    for u in range(V):
        for v in adj[u]:
            if u < v:
                emap[(u, v)] = emap[(v, u)] = len(edges)
                edges.append((u, v))
    E = len(edges)
    v_edges = [[emap[(u, v)] for v in adj[u]] for u in range(V)]
    col = [-1] * E
    v_used = [0] * V
    cols = []

    def dfs(done):
        if done == E:
            cols.append(tuple(col))
            return
        best_e, best_cnt = -1, 4
        for e in range(E):
            if col[e] != -1:
                continue
            u, v = edges[e]
            av = 7 & ~(v_used[u] | v_used[v])
            cnt = av.bit_count()
            if cnt == 0:
                return
            if cnt < best_cnt:
                best_cnt, best_e = cnt, e
                if cnt == 1:
                    break
        u, v = edges[best_e]
        av = 7 & ~(v_used[u] | v_used[v])
        for c in range(3):
            if (av >> c) & 1:
                col[best_e] = c
                v_used[u] |= 1 << c
                v_used[v] |= 1 << c
                dfs(done + 1)
                v_used[u] &= ~(1 << c)
                v_used[v] &= ~(1 << c)
                col[best_e] = -1

    dfs(0)
    vc = Counter()
    for c in cols:
        s = 0
        for u in range(V):
            c0, c1, c2 = c[v_edges[u][0]], c[v_edges[u][1]], c[v_edges[u][2]]
            s += 1 if (c0, c1, c2) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1
        vc[s] += 1
    mod4 = sum(cnt for s, cnt in vc.items() if s % 4 == 0)
    return edges, v_edges, cols, mod4, vc[0], dict(sorted(vc.items()))


def build_toroidal_fullerene(p, q, t):
    N = p * q
    def vid(i, j, s):
        return (((i % p) * q) + (j % q)) * 2 + s
    adj = [[] for _ in range(2 * N)]
    for i in range(p):
        for j in range(q):
            a = vid(i, j, 0)
            adj[a] = [
                vid(i, j, 1),
                vid((i - 1) % p, j, 1),
                vid(i, j - 1, 1) if j > 0 else vid((i - t) % p, q - 1, 1),
            ]
            b = vid(i, j, 1)
            adj[b] = [
                vid(i, j, 0),
                vid((i + 1) % p, j, 0),
                vid(i, j + 1, 0) if j + 1 < q else vid((i + t) % p, 0, 0),
            ]
    return adj


def verify_surface_theorems():
    # (1) K_{3,3} = H(3,1,2) on T^2, with the vertex order in Section 6.
    k33 = build_toroidal_fullerene(3, 1, 2)
    _, fl, g = ribbon_faces_and_genus(k33)
    assert g == 1 and fl == {6: 3}
    _, _, cols, mod4, z0, vdist = enumerate_tait_and_vigneron(k33)
    assert len(cols) == 12 and mod4 == 6 and z0 == 6 and vdist == {-6: 3, 0: 6, 6: 3}

    adj_k33 = {
        0: [1, 5, 3], 2: [3, 1, 5], 4: [5, 3, 1],
        1: [0, 2, 4], 3: [2, 4, 0], 5: [4, 0, 2],
    }
    assert adj_k33 == dict(enumerate(k33))
    k33_cols = []
    for r0 in permutations([0, 1, 2]):
        for r1 in permutations([0, 1, 2]):
            if any(r0[j] == r1[j] for j in range(3)):
                continue
            r2 = tuple(3 - r0[j] - r1[j] for j in range(3))
            c = {}
            for i, a in enumerate((0, 2, 4)):
                for j, b in enumerate((1, 3, 5)):
                    c[(a, b)] = (r0, r1, r2)[i][j]
            k33_cols.append(c)

    # Identify the 6 V=0 colorings (exact Tait_int support of K_{3,3} on T^2)
    v0_indices = []
    for idx, c in enumerate(k33_cols):
        s = 0
        for u in range(6):
            ns = adj_k33[u]
            cs = [c[(u, w)] if u in (0, 2, 4) else c[(w, u)] for w in ns]
            s += 1 if tuple(cs) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1
        if s == 0:
            v0_indices.append(idx)
    assert len(v0_indices) == 6

    # At (1, w, w^2), E = 1. Check the entire Gram matrix here.
    # Section 6 gives the scaling argument for its extension to E = 0.
    w_kr, w2_kr = F.exp[21], F.exp[42]
    xs_f4 = (1, w_kr, w2_kr)
    f4_vecs = []
    for a in (0, 2, 4):
        for b in (1, 3, 5):
            ia = adj_k33[a].index(b)
            bn, bp = adj_k33[a][(ia + 1) % 3], adj_k33[a][(ia + 2) % 3]
            ib = adj_k33[b].index(a)
            an, ap = adj_k33[b][(ib + 1) % 3], adj_k33[b][(ib + 2) % 3]
            for d1 in range(3):
                for d2 in range(3):
                    deg = 2 * (d1 + d2) - 2  # 2 disks (-4) + saddle (+2) + 2*dots
                    v = [0] * 6
                    for loc_i, g_i in enumerate(v0_indices):
                        c = k33_cols[g_i]
                        if c[(a, bn)] == c[(ap, b)] and c[(a, bp)] == c[(an, b)]:
                            c1, c2 = c[(a, bn)], c[(a, bp)]
                            val = F.mul[F.pow(xs_f4[c1], d1)][F.pow(xs_f4[c2], d2)]
                            val = F.mul[val][F.inv[xs_f4[c1] ^ xs_f4[c2]]]
                            v[loc_i] = val
                    if any(v):
                        f4_vecs.append((deg, v, (a, b, d1, d2)))
    # Select 6 degree-minimal linearly independent generators over F_4
    f4_vecs.sort(key=lambda t: t[0])
    basis6 = []
    row_ids = []
    pivs4 = {}
    for deg, v, row_id in f4_vecs:
        cur = v[:]
        for col in range(6):
            if cur[col]:
                if col in pivs4:
                    prow, fac = pivs4[col], cur[col]
                    for j in range(col, 6):
                        if prow[j]:
                            cur[j] ^= F.mul[fac][prow[j]]
                else:
                    inv_c = F.inv[cur[col]]
                    pivs4[col] = [F.mul[x][inv_c] for x in cur]
                    basis6.append((deg, v))
                    row_ids.append(row_id)
                    break
        if len(basis6) == 6:
            break
    assert row_ids == [(0, 1, 0, 0), (0, 3, 0, 0), (0, 1, 0, 1),
                       (0, 1, 1, 0), (0, 1, 0, 2), (0, 1, 1, 1)]
    assert [d for d, _ in basis6] == [-2, -2, 0, 0, 2, 2]
    gram6 = [[0] * 6 for _ in range(6)]
    for i, (di, vi) in enumerate(basis6):
        for j, (dj, vj) in enumerate(basis6):
            acc = 0
            for k in range(6):
                if vi[k] and vj[k]:
                    acc ^= F.mul[vi[k]][vj[k]]
            assert acc in (0, 1) and (not acc or di + dj == 0)
            gram6[i][j] = acc
    assert gram6 == [
        [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1],
        [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0],
        [1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0],
    ]
    # Check full F_2 rank 6/6 of gram6
    piv_g = {}
    for row in gram6:
        x = sum(bit << j for j, bit in enumerate(row))
        while x:
            b = (x & -x).bit_length() - 1
            if b in piv_g:
                x ^= piv_g[b]
            else:
                piv_g[b] = x
                break
    assert len(piv_g) == 6

    # Check the full characteristic-101 matrix and its column support.
    P = 101
    mod_inv = lambda a: pow(a % P, P - 2, P)
    xs_p = (1, 3, 7)
    vecs_p = []
    for a in (0, 2, 4):
        for b in (1, 3, 5):
            ia = adj_k33[a].index(b)
            bn, bp = adj_k33[a][(ia + 1) % 3], adj_k33[a][(ia + 2) % 3]
            ib = adj_k33[b].index(a)
            an, ap = adj_k33[b][(ib + 1) % 3], adj_k33[b][(ib + 2) % 3]
            for d1 in range(3):
                for d2 in range(3):
                    v = [0] * 12
                    for idx, c in enumerate(k33_cols):
                        if c[(a, bn)] == c[(ap, b)] and c[(a, bp)] == c[(an, b)]:
                            c1, c2 = c[(a, bn)], c[(a, bp)]
                            v[idx] = (pow(xs_p[c1], d1, P) * pow(xs_p[c2], d2, P) * mod_inv(xs_p[c1] - xs_p[c2])) % P
                    vecs_p.append(v)
    assert len(vecs_p) == 81
    assert [i for i, column in enumerate(zip(*vecs_p)) if any(column)] == v0_indices
    pivs_p = {}
    for v in vecs_p:
        cur = list(v)
        for pc, pv in pivs_p.items():
            if cur[pc]:
                f = cur[pc]
                for j in range(12):
                    cur[j] = (cur[j] - f * pv[j]) % P
        p = next((j for j in range(12) if cur[j]), None)
        if p is not None:
            invp = mod_inv(cur[p])
            pivs_p[p] = [(x * invp) % P for x in cur]
    assert len(pivs_p) == 6
    print("[PASS] K_{3,3} has binary Gram rank 6. The 81 by 12 matrix over F_101 "
          "has rank 6 and support exactly on the six zero-charge colorings.")

    # (2) Heawood H_{14} = H(7,1,3)
    h14 = build_toroidal_fullerene(7, 1, 3)
    _, fl, g = ribbon_faces_and_genus(h14)
    assert g == 1 and fl == {6: 7}
    _, _, cols, mod4, z0, vdist = enumerate_tait_and_vigneron(h14)
    assert len(cols) == 48 and mod4 == 0 and z0 == 0 and vdist == {-14: 3, -2: 21, 2: 21, 14: 3}
    print("[PASS] Heawood H_{14}=H(7,1,3): Tait=48, V in {-14,-2,2,14}, Tait_int=Tait_0=0.")

    # (3) H(4,1,2) and H(4,2,0)
    for (p, q, t), exp_T, exp_m4, exp_z0 in [((4, 1, 2), 24, 24, 18), ((4, 2, 0), 96, 96, 66)]:
        _, _, cols, mod4, z0, _ = enumerate_tait_and_vigneron(build_toroidal_fullerene(p, q, t))
        assert (len(cols), mod4, z0) == (exp_T, exp_m4, exp_z0)
    print("[PASS] Toroidal sharpening: H(4,1,2) 24->18 and H(4,2,0) 96->66 under V(c)=0.")

    # (4) K_{3,3} -> Sigma_2 (tetrahedral-free oriented category vanishing vs char-2 support)
    k33_s2 = build_toroidal_fullerene(3, 1, 2)
    k33_s2[0] = [k33_s2[0][0], k33_s2[0][2], k33_s2[0][1]]
    _, fl, g = ribbon_faces_and_genus(k33_s2)
    _, _, cols, mod4, z0, vdist_s2 = enumerate_tait_and_vigneron(k33_s2)
    assert g == 2 and fl == {18: 1} and len(cols) == 12 and mod4 == 6 and z0 == 0
    assert vdist_s2 == {-4: 3, -2: 3, 2: 3, 4: 3}
    # Equivariant-extension obstruction on K_{3,3} -> T^2: sum_{i!=j} x_i/(x_i+x_j)^2 = P/D != 0
    x0, x1, x2 = (2, 48, 17)
    e1 = x0 ^ x1 ^ x2
    e2 = F.mul[x0][x1] ^ F.mul[x0][x2] ^ F.mul[x1][x2]
    e3 = F.mul[F.mul[x0][x1]][x2]
    P_ob = F.mul[e1][e1] ^ e2
    D_ob = F.mul[e1][e2] ^ e3
    s_ob = 0
    for xi in (x0, x1, x2):
        for xj in (x0, x1, x2):
            if xi != xj:
                s_ob ^= F.mul[xi][F.inv[F.mul[xi ^ xj][xi ^ xj]]]
    assert s_ob == F.mul[P_ob][F.inv[D_ob]] == 3
    print("[PASS] K_{3,3} -> Sigma_2 ({18:1}): Tait=12, Tait_int=6, Tait_0=0 (tetrahedral-free support vanishing).")

    # (5) Flip-Parity Theorem on Q_3 -> T^2
    q3 = [[1, 3, 4], [0, 5, 2], [1, 6, 3], [2, 7, 0], [0, 7, 5], [4, 6, 1], [5, 7, 2], [6, 4, 3]]
    q3[0] = [q3[0][0], q3[0][2], q3[0][1]]
    _, _, g = ribbon_faces_and_genus(q3)
    _, _, cols, mod4, z0, _ = enumerate_tait_and_vigneron(q3)
    assert g == 1 and len(cols) == 24 and mod4 == 0 and z0 == 0
    print("[PASS] Flip-Parity Virtual Snark: Q_3 -> T^2 has Tait=24, Tait_int=Tait_0=0.")

    # (6) Petersen P_{10} -> T^2 (explicit mask-11 rotation list, edge (0,5), Boozer Fig. 1 order)
    p10_mask11 = [
        [1, 4, 5], [2, 6, 0], [3, 7, 1], [4, 2, 8], [0, 9, 3],
        [0, 7, 8], [1, 8, 9], [2, 9, 5], [3, 5, 6], [4, 6, 7],
    ]
    _, fl, g = ribbon_faces_and_genus(p10_mask11)
    assert g == 1
    u, v = 0, 5
    iu, iv = p10_mask11[u].index(v), p10_mask11[v].index(u)
    a, b = p10_mask11[u][(iu + 1) % 3], p10_mask11[u][(iu + 2) % 3]
    c, d = p10_mask11[v][(iv + 1) % 3], p10_mask11[v][(iv + 2) % 3]
    L1 = [list(r) for r in p10_mask11]
    L1[u], L1[v] = [v, d, a], [u, b, c]
    L1[d][L1[d].index(v)] = u
    L1[b][L1[b].index(u)] = v

    def smooth(pairs):
        rem = [x for x in range(10) if x not in (u, v)]
        rmap = {x: i for i, x in enumerate(rem)}
        rep = {}
        for x, y in pairs:
            rep[x] = y
            rep[y] = x
        return [[rmap[rep[x]] if nb in (u, v) else rmap[nb] for nb in p10_mask11[x]] for x in rem]

    # Boozer Fig. 1 smoothing order: K_0 joins (a,b),(c,d); K_1 joins (a,d),(c,b)
    K0, K1 = smooth([(a, b), (c, d)]), smooth([(a, d), (c, b)])
    quad = []
    for g_adj in (p10_mask11, L1, K0, K1):
        _, _, cols, mod4, _, _ = enumerate_tait_and_vigneron(g_adj)
        quad.append((len(cols), mod4))
    assert quad == [(0, 0), (12, 0), (18, 0), (6, 0)], f"Got {quad}"
    print("[PASS] Petersen P_{10} -> T^2 (mask 11, edge (0,5), Boozer order): Tait=(0,12,18,6), Tait_int=(0,0,0,0).")

    # (7) Constructive Heawood Uniqueness verification for all 8,001 triples with 3 <= pq <= 100
    def construct_eligible_matching(p, q, t):
        # Returns a set of matching edges (b_idx, a_idx) giving color 0 with odd r and odd s when pq is odd,
        # or direction-0 matching when pq is even.
        n = p * q
        def idx(i, j):
            return (i % p) * q + (j % q)
        if n % 2 == 0:
            return {(u, u) for u in range(n)}
        # Build a single simple directed cycle on Z^2 / <(p,0), (-t,q)> using steps e1=(1,0) and e2=(0,1)
        if q >= 3:
            r = (-t) % p
            if r % 2 == 0:
                r += p
            assert 1 <= r <= 2 * p - 1 and r % 2 == 1 and (r + t) % p == 0
            # Distribute r horizontal steps across q rows, at most p-1 per row
            steps_per_row = [0] * q
            rem = r
            for row in range(q):
                take = min(p - 1, rem)
                steps_per_row[row] = take
                rem -= take
            assert rem == 0
            cyc = []
            ci, cj = 0, 0
            for row in range(q):
                for _ in range(steps_per_row[row]):
                    ni, nj = (ci + 1) % p, cj
                    cyc.append((idx(ci, cj), idx(ni, nj)))
                    ci, cj = ni, nj
                if row + 1 < q:
                    ni, nj = ci, cj + 1
                else:
                    ni, nj = (ci + t) % p, 0
                cyc.append((idx(ci, cj), idx(ni, nj)))
                ci, cj = ni, nj
            assert (ci, cj) == (0, 0)
        else:
            # q == 1, G = Z_p, steps 1 and t
            flip = False
            tt = t
            if tt > (p + 1) // 2:
                tt = p + 1 - tt
                flip = True
            if tt % 2 == 0:
                a_cnt, b_cnt = p - tt, 1
                word = [1] * a_cnt + [tt]
            else:
                if (p, tt) == (7, 3):
                    return None
                if p <= 3 * (tt - 1):
                    b_cnt = 3
                elif tt == 5 and p == 13:
                    b_cnt = 5
                elif tt == 3 and p == 9:
                    b_cnt = 5
                elif tt == 3 and p == 11:
                    b_cnt = 7
                else:
                    lo = (p + tt - 2) // (tt - 1)
                    b_cnt = lo if lo % 2 == 1 else lo + 1
                assert b_cnt % 2 == 1 and p <= b_cnt * (tt - 1) and b_cnt * tt < 2 * p
                a_cnt = 2 * p - tt * b_cnt
                L = a_cnt + b_cnt
                assert a_cnt > 0 and a_cnt % 2 == 1 and L <= p
                word = [tt if ((j + 1) * b_cnt) // L - (j * b_cnt) // L == 1 else 1 for j in range(L)]
            cyc = []
            cur = 0
            for st in word:
                nxt = (cur + st) % p
                cyc.append((cur, nxt))
                cur = nxt
            assert cur == 0
            bs = [u for u, _ in cyc]
            as_ = [v for _, v in cyc]
            assert len(bs) == len(set(bs)) and set(bs) == set(as_)
            cyc_set = set(cyc)
            in_cyc = set(bs)
            for u in range(n):
                if u not in in_cyc:
                    cyc_set.add((u, u))
            if flip:
                return {((-u - 1) % p, (-v) % p) for u, v in cyc_set}
            return cyc_set
        # Verify cycle is simple and complete with fixed points (q >= 3)
        bs = [u for u, _ in cyc]
        as_ = [v for _, v in cyc]
        assert len(bs) == len(set(bs)) and set(bs) == set(as_)
        cyc_set = set(cyc)
        in_cyc = set(bs)
        for u in range(n):
            if u not in in_cyc:
                cyc_set.add((u, u))
        return cyc_set

    triples_100 = 0
    constructed_100 = 0
    cancelled_pairs = 0
    exceptions_100 = []
    for p in range(2, 101):
        for q in range(1, 100 // p + 1):
            if p * q < 3:
                continue
            for t in range(2 if q == 1 else 0, p):
                triples_100 += 1
                n = p * q
                def cell_id(ii, jj):
                    if jj < 0:
                        ii -= t
                        jj += q
                    elif jj >= q:
                        ii += t
                        jj -= q
                    return (ii % p) * q + jj
                # At b_x, CCW edges are dir 0 (a_x), dir 1 (a_{x+e1}), dir 2 (a_{x+e2}).
                # Three incident faces at b_x in CCW order: F_x (between dir 2 and 0),
                # F_{x+e1-e2} (between dir 0 and 1), F_{x+e1} (between dir 1 and 2).
                # Wait: left face of directed edge b_x -> a_{x+d}:
                # dir 0 (b_x->a_x): right=F_x, left=F_{x+e1-e2} (between 0 and 1);
                # dir 1 (b_x->a_{x+e1}): right=F_{x+e1-e2}, left=F_{x+e1};
                # dir 2 (b_x->a_{x+e2}): right=F_{x+e1}, left=F_x.
                if q % 2 == 0:
                    h_face = [j & 1 for i in range(p) for j in range(q)]
                elif p % 2 == 0:
                    h_face = [(i + t * j) & 1 for i in range(p) for j in range(q)]
                else:
                    m0 = construct_eligible_matching(p, q, t)
                    if m0 is None:
                        exceptions_100.append((p, q, t))
                        continue
                    # Propagate binary face labeling h_face across dual edges:
                    # equal across matching edges, opposite across non-matching edges
                    dual_adj = [[] for _ in range(n)]
                    for i in range(p):
                        for j in range(q):
                            x = i * q + j
                            f0 = x
                            f1 = cell_id(i + 1, j - 1)
                            f2 = cell_id(i + 1, j)
                            y0 = x
                            y1 = cell_id(i + 1, j)
                            y2 = cell_id(i, j + 1)
                            for y_nb, fa, fb in ((y0, f0, f1), (y1, f1, f2), (y2, f2, f0)):
                                diff_bit = 0 if (x, y_nb) in m0 else 1
                                dual_adj[fa].append((fb, diff_bit))
                                dual_adj[fb].append((fa, diff_bit))
                    h_face = [-1] * n
                    h_face[0] = 0
                    stk = [0]
                    while stk:
                        u_f = stk.pop()
                        for v_f, db in dual_adj[u_f]:
                            nv = h_face[u_f] ^ db
                            if h_face[v_f] == -1:
                                h_face[v_f] = nv
                                stk.append(v_f)
                            else:
                                assert h_face[v_f] == nv
                # Build exact-zero coloring from binary face labeling h_face:
                # equal-side edges get color 0; remaining edges get 1 + h(left_face)
                b_nbs = [[] for _ in range(n)]
                a_nbs = [[] for _ in range(n)]
                edge_col = {}
                fixed_match = []
                for i in range(p):
                    for j in range(q):
                        x = i * q + j
                        f0 = x
                        f1 = cell_id(i + 1, j - 1)
                        f2 = cell_id(i + 1, j)
                        y0 = x
                        y1 = cell_id(i + 1, j)
                        y2 = cell_id(i, j + 1)
                        b_nbs[x] = [y0, y1, y2]
                        a_nbs[x] = [x, cell_id(i - 1, j), cell_id(i, j - 1)]
                        for y_nb, fr, fl in ((y0, f0, f1), (y1, f1, f2), (y2, f2, f0)):
                            if h_face[fr] == h_face[fl]:
                                edge_col[(x, y_nb)] = 0
                                fixed_match.append((x, y_nb))
                            else:
                                edge_col[(x, y_nb)] = 1 + h_face[fl]
                assert len(fixed_match) == n
                b_sign = [0] * n
                a_sign = [0] * n
                for bx in range(n):
                    cs = [edge_col[(bx, ay)] for ay in b_nbs[bx]]
                    assert len(set(cs)) == 3
                    b_sign[bx] = 1 if (cs[1] - cs[0]) % 3 == 1 else -1
                for ay in range(n):
                    cs = [edge_col[(bx, ay)] for bx in a_nbs[ay]]
                    assert len(set(cs)) == 3
                    a_sign[ay] = 1 if (cs[1] - cs[0]) % 3 == 1 else -1
                for bx, ay in fixed_match:
                    assert b_sign[bx] + a_sign[ay] == 0
                    cancelled_pairs += 1
                assert sum(b_sign) + sum(a_sign) == 0
                constructed_100 += 1
    assert triples_100 == 8001 and constructed_100 == 7999 and cancelled_pairs == 543113 and exceptions_100 == [(7, 1, 3), (7, 1, 5)]
    print("[PASS] Heawood Exact-Zero construction (3 <= pq <= 100): 7,999/8,001 V=0 colorings, 543,113 cancelling pairs; exceptions={(7,1,3),(7,1,5)}.")


# ============================================================================
# 7. Optional Independent Coordinate Verification of 4-Periodic Squares
# ============================================================================
def verify_squares_coordinates(engine_path):
    MUL4 = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    ROOT4 = (1, 2, 3)

    def edges_of(g):
        return [(i, j) for i in sorted(g) for j in g[i] if i < j]

    def f2_rank(cols):
        piv = {}
        for w in cols:
            while w:
                k = w.bit_length()
                if k not in piv:
                    piv[k] = w
                    break
                w ^= piv[k]
        return len(piv)

    def apply_mat(cols, mask):
        y = 0
        while mask:
            t = mask & -mask
            y ^= cols[t.bit_length() - 1]
            mask ^= t
        return y

    def pack(s):
        return sum((x & 1) << i for i, x in enumerate(s)), sum((x >> 1) << i for i, x in enumerate(s))

    class CoordCorner:
        def __init__(self, h, g, outer, legs, ends):
            old = sorted(h, reverse=True)
            ren = {x: i for i, x in enumerate(old)}
            q = {ren[x]: [ren[y] for y in h[x]] for x in old}
            data = f"{len(q)}\n" + "".join(" ".join(map(str, q[i])) + "\n" for i in range(len(q)))
            it = iter(check_output([engine_path, "export_basis"], input=data, text=True).splitlines())
            nt, self.kind = next(it).split()
            self.T = int(nt)
            order = [(old[x], old[y]) for x, y in edges_of(q)]
            self.rows, factor = {}, []
            for idx in range(self.T):
                s = list(map(int, next(it)))
                color = {}
                for (x, y), k in zip(order, s):
                    color[x, y] = color[y, x] = k
                key = tuple(color[x, h[x][next(i for i, y in enumerate(g[x]) if y in ends)]] for x in legs)
                key += tuple(color[e] for e in outer)
                assert key not in self.rows
                self.rows[key] = idx
                unseen, cnt = set(h), 0
                while unseen:
                    cnt += 1
                    st = [unseen.pop()]
                    while st:
                        x = st.pop()
                        for y in h[x]:
                            if y in unseen and color[x, y] != 1:
                                unseen.remove(y)
                                st.append(y)
                factor.append(ROOT4[-cnt % 3])
            self.deg, self.basis, self.piv = [], [], {}
            for line in it:
                d, raw = line.split()
                z = bytes(MUL4[t][int(k)] for t, k in zip(factor, raw))
                a, b = pack(z)
                r, coeff = a | (b << self.T), 1 << len(self.deg)
                while r:
                    i = r.bit_length()
                    if i not in self.piv:
                        self.piv[i] = (r, coeff)
                        self.deg.append(int(d))
                        self.basis.append(z)
                        break
                    t, f = self.piv[i]
                    r ^= t
                    coeff ^= f
            assert len(self.deg) == self.T and sum(self.deg) == 0
            bits = list(map(pack, self.basis))
            gram = []
            for i, (a, b) in enumerate(bits):
                row = 0
                for j, (c, d) in enumerate(bits):
                    ell = self.deg[i] + self.deg[j]
                    assert not (((a & d) ^ (b & c) ^ (b & d)).bit_count() & 1)
                    if ((a & c) ^ (b & d)).bit_count() & 1:
                        assert ell >= 0 and ell % 6 == 0
                        if not ell:
                            row |= 1 << j
                gram.append(row)
            assert f2_rank(gram) == self.T

        def solve(self, y):
            a, b = pack(y)
            z, out = a | (b << self.T), 0
            while z:
                v, w = self.piv[z.bit_length()]
                z ^= v
                out ^= w
            return out

    def diff_cols(x, y, shift):
        terms = []
        for key, i in x.rows.items():
            if key not in y.rows:
                continue
            colors = {ROOT4[j] for j in key[:4]}
            if len(colors) == 1:
                f = colors.pop()
            else:
                a, b = colors
                f = MUL4[a ^ b][a ^ b]
            terms.append((i, y.rows[key], MUL4[f]))
        high, zero = [], []
        masks = Counter()
        for j, d in enumerate(y.deg):
            masks[d] |= 1 << j
        for d, v in zip(x.deg, x.basis):
            w = bytearray(y.T)
            for i, j, coeff in terms:
                w[j] = coeff[v[i]]
            c = y.solve(w)
            assert all(d + shift >= e and (d + shift - e) % 6 == 0 for e, mask in masks.items() if mask & c)
            high.append(c)
            zero.append(c & masks[d + shift])
        assert f2_rank(high) == len(terms)
        return high, zero

    cases = [
        (30, 132, 14, [132, 222, 204, 114], [78, 142, 58, 54],  [0, 2, 4, 2]),
        (36, 432,  0, [432, 522, 384, 294], [246, 274, 106, 186],[0, 2, 4, 2]),
        (36, 456,  6, [456, 330, 348, 474], [150, 180, 166, 304],[2, 0, 2, 4]),
        (36, 456,  2, [456, 996, 672, 132], [418, 574, 96, 36], [2, 4, 2, 0]),
        (36, 456,  9, [456, 504, 354, 306], [252, 252, 102, 204],[0, 0, 0, 0]),
        (36, 462, 42, [462, 432, 354, 384], [210, 222, 130, 250],[2, 0, 2, 4]),
        (36, 462,  0, [462, 510, 336, 288], [264, 246, 90, 198], [0, 0, 0, 0]),
        (36, 564, 29, [564, 408, 294, 450], [240, 168, 124, 322],[2, 0, 2, 4]),
        (36, 564, 44, [564, 1212, 780, 132],[526, 682, 96, 36], [2, 4, 2, 0]),
        (36, 564,  0, [564, 558, 354, 360], [306, 252, 102, 258],[0, 0, 0, 0]),
        (36, 888,  1, [888, 1260, 654, 282],[672, 586, 64, 216], [0, 2, 4, 2]),
    ]
    for n, T, e, exp_Ts, exp_r0, expected in cases:
        g = {
            i: list(map(int, r.split()))
            for i, r in enumerate(check_output([engine_path, "export_basis", str(n), str(T)], text=True).splitlines())
        }
        u, v = edges_of(g)[e]
        legs_fn = lambda x, y: (g[x][(g[x].index(y) + 1) % 3], g[x][(g[x].index(y) + 2) % 3])
        a, b = legs_fn(u, v)
        c, d = legs_fn(v, u)
        other = [i for i in g if i not in (u, v)]
        outer = [(x, y) for x, y in edges_of(g) if x in other and y in other]
        change = lambda repl: {i: [repl[i] if j in (u, v) else j for j in g[i]] for i in other}
        L1 = change({a: u, b: v, c: v, d: u})
        L1.update({u: [v, d, a], v: [u, b, c]})
        K0 = change({a: b, b: a, c: d, d: c})
        K1 = change({a: d, b: c, c: b, d: a})
        space = [CoordCorner(h, g, outer, (a, b, c, d), (u, v)) for h in (g, L1, K0, K1)]
        ds = [diff_cols(space[i], space[(i + 1) % 4], sh) for i, sh in enumerate((1, 1, 2, 1))]
        for t in range(2):
            mat = [dm[t] for dm in ds]
            ranks = [f2_rank(A) for A in mat]
            for i in range(4):
                assert all(not apply_mat(mat[i], w) for w in mat[i - 1])
            assert [x.T for x in space] == exp_Ts
            if t == 1:
                assert ranks == exp_r0, f"C{n}({T}) e={e}: ranks {ranks} != {exp_r0}"
            h = [x.T - ranks[i] - ranks[i - 1] for i, x in enumerate(space)]
            assert h == (expected if t else [0, 0, 0, 0])
        print(f"[PASS] Coord square C{n}(T={T}) edge={e}: T={exp_Ts}, E0={exp_r0}, H={expected}.")




# ==============================================================================
# PART 6: INDEPENDENT W4 CLOSED-FOAM MINOR, TWO-POINT CASE 2, & FIXED-MATCHING
# ==============================================================================

def verify_w4_closed_minor_and_twopoint():
    """Independently certify (a) the rank-4 closed-foam minor on W4 = C28(Td)
    by both symbolic F2[X0,X1,X2] denominator clearing and global glued-facet
    reconstruction, and (b) the two-point Case 2 degree-(-1) rank-19 proof."""
    from functools import lru_cache
    from itertools import permutations as _perms, product as _prod

    G = [
        (5,6,1),(7,2,0),(3,1,8),(2,9,4),(3,10,5),(4,11,0),(17,12,0),
        (13,1,12),(14,2,13),(3,14,15),(4,15,16),(16,17,5),(18,7,6),(8,7,19),
        (9,8,20),(9,21,10),(10,22,11),(11,23,6),(23,24,12),(20,13,24),(14,19,25),
        (15,25,22),(16,21,26),(26,18,17),(27,19,18),(21,20,27),(22,27,23),(25,24,26),
    ]
    ROWS = tuple(tuple(range(3 * i, 3 * i + 3)) for i in range(len(G)))
    MATE = {3 * i + k: 3 * j + G[j].index(i) for i, row in enumerate(G) for k, j in enumerate(row)}
    assert all(MATE[MATE[x]] == x for x in MATE)
    EDGES = [(x // 3, y // 3) for x, y in MATE.items() if x < y]
    MARK = (20, 25)

    def enum_cols():
        col = [-1] * len(MATE)
        def visit():
            row = min(ROWS, key=lambda r: sum(col[d] < 0 for d in r) or 4)
            free = [d for d in row if col[d] < 0]
            if not free:
                yield tuple(col)
                return
            used = [col[d] for d in row]
            for vals in _perms([a for a in range(3) if a not in used]):
                if any(c in [col[k] for k in ROWS[MATE[d] // 3]] for d, c in zip(free, vals)):
                    continue
                for d, c in zip(free, vals):
                    col[d] = col[MATE[d]] = c
                yield from visit()
                for d in free:
                    col[d] = col[MATE[d]] = -1
        return list(visit())

    def faces(rows, mate):
        prev = {x: r[i - 1] for r in rows for i, x in enumerate(r)}
        todo = set(prev)
        while todo:
            start = d = min(todo)
            face = []
            while d in todo:
                todo.remove(d)
                face.append(d)
                d = prev[mate[d]]
            assert d == start
            yield tuple(face)

    def splice(mate, pairs):
        circles = []
        for x, y in pairs:
            u, v = mate[x], mate[y]
            del mate[x], mate[y]
            if u == y:
                assert v == x
                circles.append(x)
            else:
                mate[u] = v
                mate[v] = u
        return circles

    def smooth(edge):
        u, v = edge
        x = 3 * u + G[u].index(v)
        y = MATE[x]
        a, b = [3 * (x // 3) + (x + k) % 3 for k in (1, 2)]
        c, d = [3 * (y // 3) + (y + k) % 3 for k in (1, 2)]
        m = MATE.copy()
        del m[x], m[y]
        assert not splice(m, [(a, d), (b, c)])
        rows = tuple(r for i, r in enumerate(ROWS) if i not in (u, v))
        return rows, m, ("Z", (a, b, c, d), (x,))

    def reductions(rows, mate, ops, circles, strict=False):
        if not rows:
            assert not mate
            yield ops, circles
            return
        if any(mate[x] in r for r in rows for x in r):
            assert not strict
            return
        f = min(faces(rows, mate), key=lambda s: (len(s), s))
        n = len(f)
        if n > 4:
            assert not strict
            return
        owning = {x: r for r in rows for x in r}
        ext = tuple(next(t for t in owning[d] if t not in (d, mate[f[i - 1]])) for i, d in enumerate(f))
        smaller = tuple(r for r in rows if not set(r).intersection(f))
        m = mate.copy()
        for d in f:
            y = m.pop(d)
            del m[y]
        if n == 3:
            yield from reductions(smaller + (ext,), m, ops + [("T", ext, f)], circles, strict)
        else:
            for b in range(1 if n == 2 else 2):
                a = ext[b:] + ext[:b]
                g = f[b:] + f[:b]
                mm = m.copy()
                cs = splice(mm, list(zip(a[::2], a[1::2])))
                yield from reductions(smaller, mm, ops + [("B" if n == 2 else "S", a, g)], circles + cs, strict)

    def half_euler(ops, circles, c):
        chi = [0, 0, 0]
        for kind, ext, inner in ops:
            x = [c[t] for t in ext]
            y = [c[t] for t in inner]
            if kind == "T":
                if len(set(x)) != 3:
                    return None
                continue
            if kind == "Z":
                if x[0] != x[3] or x[1] != x[2]:
                    return None
                lower, sheets, seams = x[:2], x[:2] + y, 1
            else:
                if x[::2] != x[1::2]:
                    return None
                lower = x[::2]
                if kind == "B":
                    sheets, seams = lower + y, 1
                else:
                    sheets, seams = lower + [y[0], y[2], y[1]], 2
            for k in range(3):
                chi[k] += sum(i != k for i in sheets) - seams - sum(i != k for i in lower)
        for d in circles:
            for k in range(3):
                chi[k] += c[d] != k
        return tuple(chi)

    def generate(edge, degree, cols):
        rows, m, z = smooth(edge)
        for ops, circles in reductions(rows, m, [z], []):
            rim = [f[0] for kind, _, f in ops if kind == "B"]
            slots = rim + circles
            bounds = [2] * len(rim) + [3] * len(circles)
            bare = 1 - len(rim) - 2 * len(circles)
            evals = [(i, half_euler(ops, circles, c)) for i, c in enumerate(cols)]
            for dots in _prod(*(range(k) for k in bounds)):
                if bare + 2 * sum(dots) != degree:
                    continue
                result = {}
                for i, chi in evals:
                    if chi is None:
                        continue
                    powers = [0, 0, 0]
                    for slot, cnt in zip(slots, dots):
                        powers[cols[i][slot]] += cnt
                    assert 2 * sum(powers) - sum(chi) == degree
                    result[i] = (tuple(powers), chi)
                yield dict(edge=edge, operations=ops, circles=circles, dots=dots, degree=degree), result

    @lru_cache(None)
    def poly_f2(powers, exps):
        vals = {powers}
        for k, h in enumerate(exps):
            for _ in range(h):
                nxt = set()
                for m in vals:
                    for j in range(3):
                        if j != k:
                            a = list(m)
                            a[j] += 1
                            nxt.symmetric_difference_update([tuple(a)])
                vals = nxt
        return frozenset(vals)

    def pair_symbolic(left, right):
        terms = []
        for i in sorted(left.keys() & right.keys()):
            p, c = left[i]
            q, d = right[i]
            m = tuple(a + b for a, b in zip(p, q))
            eu = tuple(a + b for a, b in zip(c, d))
            assert all(x % 2 == 0 for x in eu)
            den = tuple(x // 2 for x in eu)
            assert sum(m) == sum(den)
            terms.append((m, den))
        common = tuple(max([0] + [d[k] for _, d in terms]) for k in range(3))
        poly = set()
        for m, d in terms:
            poly.symmetric_difference_update(poly_f2(m, tuple(x - y for x, y in zip(common, d))))
        den = poly_f2((0, 0, 0), common)
        assert den and (not poly or poly == den)
        return int(bool(poly)), len(terms)

    def glued_facet_eval(a, b):
        parent = list(range(84))
        def root(i):
            while parent[i] != i:
                i = parent[i]
            return i
        def join(i, j):
            parent[root(i)] = root(j)
        for i, row in enumerate(G):
            for k, j in enumerate(row):
                join(3 * i + k, 3 * j + G[j].index(i))
        mass, dots = Counter(), Counter()
        for half in (a, b):
            slots = []
            for kind, x, y in half["operations"]:
                if kind == "T":
                    for i in x: mass[i] -= 1
                    for i in y: mass[i] += 1
                    continue
                if kind == "Z":
                    pairs, caps = [(x[0], x[3]), (x[1], x[2])], y
                elif kind == "S":
                    pairs, caps = [(x[0], x[1]), (x[2], x[3])], y[::2]
                    join(y[1], y[3])
                else:
                    pairs, caps = [tuple(x)], y
                    slots.append(y[0])
                for i, j in pairs:
                    join(i, j)
                    mass[i] -= 2
                for i in caps:
                    mass[i] += 2
            for i in half["circles"]:
                slots.append(i)
                mass[i] += 4
            for i, n in zip(slots, half["dots"]):
                dots[i] += n
        edges = [root(i) for i in range(84)]
        vert = [edges[i:i + 3] for i in range(0, 84, 3)]
        nb = {i: set() for i in edges}
        for row in vert:
            assert len(set(row)) == 3
            for i in row:
                nb[i].update(set(row) - {i})
        ch, dt = Counter(), Counter()
        for i, r in enumerate(edges):
            ch[r] += mass[i]
            dt[r] += dots[i]
        def paint(p):
            if len(p) == len(nb):
                m = tuple(sum(dt[i] for i in p if p[i] == k) for k in range(3))
                w = tuple(sum(ch[i] for i in p if p[i] != k) for k in range(3))
                assert all(x % 4 == 0 for x in w)
                chi = tuple(x // 4 for x in w)
                assert all(x % 2 == 0 for x in chi) and sum(chi) == 2 * sum(m)
                yield m, tuple(x // 2 for x in chi)
                return
            i = min(nb.keys() - p.keys(), key=lambda u: (len({0, 1, 2} - {p[j] for j in nb[u] & p.keys()}), u))
            for k in sorted({0, 1, 2} - {p[j] for j in nb[i] & p.keys()}):
                yield from paint({**p, i: k})
        orbits = list(paint(dict(zip(vert[0], range(3)))))
        val = 0
        for m, d in orbits:
            r = 0
            for perm in _perms(range(3)):
                r ^= (1, 2, 3)[sum((m[i] - d[i]) * perm[i] for i in range(3)) % 3]
            assert r in (0, 1)
            val ^= r
        return val, len(orbits)

    cols = enum_cols()
    assert len(cols) == 180
    # Check K1 reduction leaves on marked edge (20,25): 7 leaves, 84 total, 4 in deg 0
    rows0, m0, z0 = smooth(MARK)
    k1_leaves = list(reductions(rows0, m0, [z0], [], strict=True))
    assert len(k1_leaves) == 7
    histogram = Counter()
    for ops, circles in k1_leaves:
        b = sum(op[0] == "B" for op in ops)
        c = len(circles)
        for dots in _prod(*([range(2)] * b + [range(3)] * c)):
            histogram[2 * sum(dots) - b - 2 * c] += 1
    assert sum(histogram.values()) == 84 and histogram[0] == 4
    assert histogram == Counter(dict(zip(range(-5, 6), (2, 1, 12, 3, 22, 4, 22, 3, 12, 1, 2))))
    inputs = list(generate(MARK, 1, cols))
    assert len(inputs) == 4
    def _f2_rank(rows):
        b = {}
        for x in rows:
            while x:
                k = x.bit_length()
                if k not in b:
                    b[k] = x
                    break
                x ^= b[k]
        return len(b)
    expected_B = [[1, 0, 1, 0], [0, 1, 0, 1], [1, 1, 0, 0], [0, 1, 0, 0]]
    sym_B, facet_B, sel_testers, sel_details = [], [], [], []
    for edge in EDGES:
        for td, tv in generate(edge, -1, cols):
            res = [pair_symbolic(tv, iv) for _, iv in inputs]
            srow = [r[0] for r in res]
            cand = sym_B + [srow]
            if _f2_rank([sum(bit << c for c, bit in enumerate(row)) for row in cand]) > len(sym_B):
                sym_B.append(srow)
                sel_testers.append(td)
                sel_details.append(res)
            if len(sym_B) == 4:
                break
        if len(sym_B) == 4:
            break
    total_orbits = 0
    for td, res in zip(sel_testers, sel_details):
        frow = []
        for (idesc, _), (_, nterms) in zip(inputs, res):
            fv, norb = glued_facet_eval(td, idesc)
            assert norb * 6 == nterms
            total_orbits += norb
            frow.append(fv)
        facet_B.append(frow)
    assert sym_B == expected_B and facet_B == expected_B and total_orbits == 24
    # The letters alone leave four different paths on (0,6).
    # Fix the leaves, the square choices and the two bigon and circle slots.
    def signature(desc):
        r, m, first = smooth(desc["edge"])
        paths = list(reductions(r, m, [first], [], strict=True))
        ops, cs = desc["operations"], desc["circles"]
        leaf = paths.index((ops, cs))
        bits = tuple((-f.index(min(f))) % 4 for k, _, f in ops if k == "S")
        slots = tuple(f[0] for k, _, f in ops if k == "B") + tuple(cs)
        return leaf, bits, slots

    assert [signature(d) for d, _ in inputs] == [(4, (1,0,1), (25,55,79))] * 4
    assert [signature(d) for d in sel_testers] == (
        [(6, (1,1,1), (52,49,65))] * 2 + [(2, (0,1,0), (42,75,77))] * 2)
    assert [sum(k == "B" for k, _, _ in ops) for ops, _ in k1_leaves] == [1,3,1,1,2,3,1]
    assert all(len(cs) == 1 for _, cs in k1_leaves)

    # Controls for every tester with the same printed letters and dots.
    rows_by_leaf = {}
    for desc, values in generate((0, 6), -1, cols):
        if ("".join(op[0] for op in desc["operations"]) == "ZTTSTSTTSBB" and
                desc["dots"] in ((0, 0, 1), (0, 1, 0))):
            n, _, _ = signature(desc)
            rows_by_leaf.setdefault(n, []).append([pair_symbolic(values, iv)[0] for _, iv in inputs])
    zeros = [[0]*4, [0]*4]
    assert rows_by_leaf == {0: zeros, 1: zeros, 2: expected_B[2:], 3: zeros}
    assert [d["dots"] for d, _ in inputs] == [(0, 0, 2), (0, 1, 1), (1, 0, 1), (1, 1, 0)]
    assert [d["edge"] for d in sel_testers] == [(0, 5), (0, 5), (0, 6), (0, 6)]
    assert [d["dots"] for d in sel_testers] == [(0, 0, 1), (0, 1, 0)] * 2
    assert ["".join(op[0] for op in z["operations"])
            for z in [d for d, _ in inputs] + sel_testers] == ["ZTSTSTSBTTB"] * 6 + ["ZTTSTSTTSBB"] * 2
    print(f"[PASS] W4 marked-edge rank-4 closed-foam minor certified by both symbolic F2[X0,X1,X2] and glued-facet (24 orbits) methods.")

    # (b) Independent two-point Case 2 degree-(-1) rank-19 proof over GF(64) = F2[z]/(z^6+z+1)
    def mul64(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a & 64:
                a ^= 67
        return v
    TAB = [bytes(mul64(i, j) if j < 64 else 0 for j in range(256)) for i in range(64)]
    def pow64(a, d):
        y = 1
        for _ in range(d % 63):
            y = TAB[y][a]
        return y
    class Span64:
        def __init__(self): self.piv = {}
        def add(self, v):
            w = int.from_bytes(v, "little")
            while w:
                i = (w.bit_length() - 1) // 8
                a = w >> (8 * i)
                if i not in self.piv:
                    self.piv[i] = w.to_bytes(i + 1, "little").translate(TAB[pow64(a, -1)])
                    return True
                w ^= int.from_bytes(self.piv[i].translate(TAB[a]), "little")
            return False
        def __len__(self): return len(self.piv)
    @lru_cache(None)
    def val64(p, chi, x):
        v = 1
        for k in range(3):
            v = TAB[v][pow64(x[k], p[k])]
            v = TAB[v][pow64(x[k - 2] ^ x[k - 1], -32 * chi[k])]
        return v
    def vec64(data, x):
        w = bytearray(180)
        for i, (p, chi) in data.items():
            w[i] = val64(p, chi, x)
        return bytes(w)
    def dot64(a, b):
        r = 0
        for x, y in zip(a, b):
            r ^= TAB[x][y]
        return r
    def gramrank64(a, b):
        sp = Span64()
        for v in a:
            sp.add(bytes(dot64(v, w) for w in b))
        return len(sp)

    pts = ((2, 48, 17), (1, 59, 58))
    groups = [{k: [] for k in ("even", "low", "neg", "test")} for _ in pts]
    wcount = 0
    evaluated = [0, 0]
    for deg in range(-6, 7):
        key = "even" if deg % 2 == 0 else "low" if deg < -1 else "neg" if deg == -1 else "test" if deg == 1 else None
        for edge in EDGES:
            for _, data in generate(edge, deg, cols):
                wcount += 1
                for t, (x, g) in enumerate(zip(pts, groups)):
                    value = vec64(data, x)
                    evaluated[t] += 1
                    if key is not None:
                        g[key].append(value)
    assert wcount == 4242 and evaluated == [4242, 4242]
    def basis64(rows):
        sp = Span64()
        return [v for v in rows if sp.add(v)]
    for g, target_neg in zip(groups, (30, 29)):
        ev = basis64(g["even"])
        lo = basis64(g["low"])
        ng = basis64(g["low"] + g["neg"])
        ps = basis64(g["test"])
        assert len(ev) == gramrank64(ev, ev) == 120
        assert gramrank64(ev, ng) == gramrank64(ng, ng) == gramrank64(lo, ps) == 0
        assert len(lo) == 10 and len(ng) == target_neg
    def sel_idx(rows):
        sp = Span64()
        return [i for i, v in enumerate(rows) if sp.add(v)]
    ii, jj = sel_idx(groups[0]["neg"]), sel_idx(groups[0]["test"])
    assert (len(ii), len(jj)) == (30, 49)
    M0 = [[dot64(groups[0]["neg"][i], groups[0]["test"][j]) for j in jj] for i in ii]
    M1 = [[dot64(groups[1]["neg"][i], groups[1]["test"][j]) for j in jj] for i in ii]
    assert M0 == M1 and set(sum(M0, [])) == {0, 1}
    assert _f2_rank([sum(bit << c for c, bit in enumerate(row)) for row in M0]) == 19
    print(f"[PASS] W4 two-point Case 2 test: 4,242 words, even=120, U=10, N=(30,29), binary (-1,+1) matrix {len(ii)}x{len(jj)} rank 19.")




def verify_w4_enlargement_exhaustion():
    """Independently reconstruct W4 = webpaper4 (marked edge e4) from polygon
    weights, verify the full 324x432 constant binary pairing (rank 19), Gram
    determinants (E^2, 1, 1, 1), all four integral/specialized enlargement cases
    (raw, paired, divide1, divide5), the second rank-4 minor and the
    singleton star common to three forced boundary colorings."""
    from collections import defaultdict as _dd
    from itertools import permutations as _perms, product as _prod

    WEB = (
        (1,2,3),(1,12,4),(4,13,5),(5,14,6),(2,6,7),(7,15,8),(8,16,9),
        (3,9,10),(10,17,11),(11,18,12),(19,30,37),(13,19,20),(20,38,21),
        (14,21,22),(22,39,23),(15,23,24),(24,40,25),(16,25,26),(26,41,27),
        (17,27,28),(28,42,29),(18,29,30),(31,37,36),(31,32,38),
        (32,33,39),(33,34,40),(34,35,41),(35,36,42))
    MARK = 4
    COLORS = tuple(_perms(range(3)))
    POINTS = ((2, 48, 17), (1, 59, 58))
    SHIFT = (1, 1, 2, 1)
    EXP = [1]
    for _ in range(62):
        a = 2 * EXP[-1]
        EXP.append(a ^ 67 if a >= 64 else a)
    LOG = {x: i for i, x in enumerate(EXP)}
    MUL = tuple(bytes(EXP[(LOG[i] + LOG[j]) % 63] if i and j and j < 64 else 0 for j in range(256)) for i in range(64))

    def edge_set(g): return {e for r in g for e in r}
    def faces(g):
        inc = _dd(list)
        for i, row in enumerate(g):
            for e in row: inc[e].append(i)
        left = {(i, e) for i, r in enumerate(g) for e in r}
        while left:
            start = i, e = min(left)
            vs, rim, ext = [], [], []
            while (i, e) in left:
                left.remove((i, e))
                row = g[i]; j = row.index(e)
                vs.append(i); ext.append(row[(j + 1) % 3])
                e = row[j - 1]; rim.append(e); i = sum(inc[e]) - i
            assert (i, e) == start
            yield tuple(vs), tuple(rim), tuple(ext)
    def paint(g):
        col = [-1] * 43
        def step(todo):
            if not todo:
                yield tuple(col); return
            v = max(todo, key=lambda u: sum(col[e] != -1 for e in g[u]))
            row = g[v]; fresh = [e for e in row if col[e] == -1]
            for trip in COLORS:
                if all(col[e] in (-1, t) for e, t in zip(row, trip)):
                    for e, t in zip(row, trip): col[e] = t
                    yield from step(todo - {v})
                    for e in fresh: col[e] = -1
        return sorted(step(set(range(len(g)))))
    def join(rest, pairs):
        groups = []
        for a, b in pairs:
            s_ = {a, b}
            for h in list(groups):
                if h & s_: groups.remove(h); s_.update(h)
            groups.append(s_)
        ids = {a: min(h) for h in groups for a in h}
        graph = tuple(tuple(ids.get(e, e) for e in row) for row in rest)
        circles = tuple(min(h) for h in groups if min(h) not in edge_set(graph))
        return graph, circles
    def cut(g, e):
        ends = lambda r: (r[(r.index(e) + 1) % 3], r[r.index(e) - 1])
        (a, b), (c, d) = [ends(r) for r in g if e in r]
        return tuple(r for r in g if e not in r), (a, b, c, d)
    def square():
        rest, (a, b, c, d) = cut(WEB, MARK)
        assert (a, b, c, d) == (1, 12, 13, 5)
        h = rest + ((MARK, d, a), (MARK, b, c))
        k0, r0 = join(rest, ((a, b), (c, d)))
        k1, r1 = join(rest, ((a, d), (b, c)))
        assert not r0 and not r1
        return WEB, h, k0, k1
    def branches(g, path=(), required=False):
        if not g: yield path; return
        if any(len(set(r)) < 3 for r in g):
            assert not required; return
        vs, r, x = min(faces(g), key=lambda z: (len(z[1]), z[1]))
        n = len(r)
        if n > 4:
            assert not required; return
        rest = tuple(row for i, row in enumerate(g) if i not in vs)
        if n == 3:
            yield from branches(rest + (x,), path + (("T", r, x, ()),), required)
        else:
            for j in range(2 if n == 4 else 1):
                y = x[j:] + x[:j]
                new, cs = join(rest, zip(y[::2], y[1::2]))
                yield from branches(new, path + (("S" if n == 4 else "B", r[j:] + r[:j], y, cs),), required)
    def words(g, initial):
        if not initial:
            yield from branches(g, required=True); return
        for e in sorted(edge_set(g)):
            rest, (a, b, c, d) = cut(g, e)
            new, cs = join(rest, ((a, d), (b, c)))
            assert not cs
            yield from branches(new, (("Z", (e,), (a, d, b, c), ()),), required=(e == MARK))
    def recipe(path):
        mass, equal, triangles, slots = Counter(), [], [], []
        for kind, r, x, cs in path:
            if kind == "T":
                triangles.append(x); mass.update(r); mass.subtract(x)
            else:
                for a, b in zip(x[::2], x[1::2]):
                    equal.append((a, b)); mass[a] -= 2
                if kind == "S": equal.append((r[1], r[3]))
                for u in (r[::2] if kind == "S" else r): mass[u] += 2
                if kind == "B": slots.append((r[0], 2))
            for u in cs:
                mass[u] += 4; slots.append((u, 3))
        return mass, equal, triangles, slots
    def records(g, cols, initial):
        for path in words(g, initial):
            mass, equal, triangles, slots = recipe(path)
            base = -sum(mass.values()) // 2
            profiles = []
            for i, c in enumerate(cols):
                if any(c[x] != c[y] for x, y in equal) or any(len({c[e] for e in t}) < 3 for t in triangles):
                    continue
                net = [0, 0, 0]
                for e, w in mass.items(): net[c[e]] += w
                w = tuple(sum(net) - v for v in net)
                assert all(a % 4 == 0 for a in w) and sum(w) == -4 * base
                profiles.append((i, w, tuple(c[u] for u, _ in slots)))
            for ds in _prod(*(range(n) for _, n in slots)):
                deg = base + 2 * sum(ds)
                vec = [bytearray(len(cols)) for _ in POINTS]
                for i, w, t in profiles:
                    for v, x in zip(vec, POINTS):
                        exp = sum(d * LOG[x[k]] for d, k in zip(ds, t))
                        exp -= 8 * sum(w[k] * LOG[x[k - 2] ^ x[k - 1]] for k in range(3))
                        v[i] = EXP[exp % 63]
                yield deg, bytes(vec[0]), bytes(vec[1])
    def sumxor(seq):
        a = 0
        for s_ in seq: a ^= s_
        return a
    def dot(a, b): return sumxor(MUL[x][y] for x, y in zip(a, b) if x and y)
    def independent(vectors):
        piv = {}
        for i, v in enumerate(vectors):
            w = bytearray(v)
            for j, k in enumerate(w):
                if not k: continue
                if j not in piv:
                    piv[j] = w.translate(MUL[EXP[-LOG[k] % 63]])
                    yield i; break
                w[:] = bytes(x ^ y for x, y in zip(w, piv[j].translate(MUL[k])))
    def support(v):
        while v:
            b = v & -v; yield b.bit_length() - 1; v ^= b
    def combine(A, c): return sumxor(A[i] for i in support(c))
    def eliminate(A):
        piv, ker = {}, []
        for j, v in enumerate(A):
            c = 1 << j
            while v:
                k = v.bit_length() - 1
                if k not in piv: piv[k] = (v, c); break
                u, b = piv[k]; v ^= u; c ^= b
            if not v: ker.append(c)
        return piv, ker
    def rank(A): return len(eliminate(A)[0])
    def solve(piv, v):
        c = 0
        while v:
            u, b = piv[v.bit_length() - 1]; v ^= u; c ^= b
        return c
    def lin(vectors, c):
        return sumxor(int.from_bytes(vectors[i], "little") for i in support(c)).to_bytes(len(vectors[0]), "little")
    def mask(deg, d): return sum(1 << i for i, a in enumerate(deg) if a == d)
    def pairing(a, b):
        out = []
        for v in a:
            row = [dot(v, w) for w in b]
            assert set(row) <= {0, 1}
            out.append(sum(val << i for i, val in enumerate(row)))
        return out
    def restrict(A, src, tgt, shift):
        for v, d in zip(A, src):
            assert all(d + shift >= tgt[j] and (d + shift - tgt[j]) % 6 == 0 for j in support(v))
        return [v & mask(tgt, d + shift) for v, d in zip(A, src)]
    def gram0(G, deg): return restrict(G, deg, [-d for d in deg], 0)
    def ports(c, j):
        a, b, h, d = 1, 12, 13, 5
        ids = ((a, b, h, d), (a, b, h, d), (a, a, d, d), (a, b, b, a))[j]
        return tuple(c[x] for x in ids), tuple(c[e] for e in range(1, 43) if e not in (a, b, h, d, MARK))
    def match(cols, j):
        left = {ports(c, j): i for i, c in enumerate(cols[j])}
        k = (j + 1) % 4
        right = {ports(c, k): i for i, c in enumerate(cols[k])}
        trans = []
        for sig in sorted(left.keys() & right.keys()):
            x = sig[0]; a = x[0]
            if j == 2:
                mass = {a: -4}
            else:
                b, = set(x) - {a}
                mass = {a: -2, b: -2, 3 - a - b: 2}
            ws = [EXP[(-8 * sum(sum(w for c, w in mass.items() if c != i) * LOG[pt[i - 1] ^ pt[i - 2]] for i in range(3))) % 63] for pt in POINTS]
            trans.append((left[sig], right[sig], *ws))
        return trans
    def move(row, terms, n, k):
        v = bytearray(n)
        for item in terms:
            v[item[1]] = MUL[row[item[0]]][item[2 + k]]
        return bytes(v)
    def analyze(degs, gram, maps, paired=False):
        n = [len(d) for d in degs]
        g0 = [gram0(g, d) for g, d in zip(gram, degs)]
        assert all(rank(g) == len(g) for g in g0[1:])
        out = [restrict(A, degs[j], degs[(j + 1) % 4], SHIFT[j]) for j, A in enumerate(maps)]
        for A in (maps, out):
            for j in range(4):
                assert all(combine(A[j], v) == 0 for v in A[j - 1])
        rad = eliminate(g0[0])[1]
        assert all(combine(out[0], r) == 0 for r in rad)
        if paired:
            out[3] = [combine(g0[0], v) for v in out[3]]
            n[0] -= len(rad)
        ranks = list(map(rank, out))
        h = [n[j] - ranks[j] - ranks[j - 1] for j in range(4)]
        hd = []
        for j, D in enumerate(degs):
            hist = {}
            for a in sorted(set(D)):
                cnt = D.count(a) - (sum(bool(r & mask(D, a)) for r in rad) if paired and j == 0 else 0)
                og = rank([x for x, d in zip(out[j], D) if d == a])
                ig = rank([x for x, d in zip(out[j - 1], degs[j - 1]) if d + SHIFT[j - 1] == a])
                if cnt > ig + og: hist[a] = cnt - ig - og
            assert sum(hist.values()) == h[j]
            hd.append(hist)
        return dict(dim=n, ranks=ranks, homology=h, graded=hd)

    webs = square()
    cols = [paint(g) for g in webs]
    assert [len(c) for c in cols] == [180, 168, 72, 84]
    samples = [sorted(records(g, c, j == 0), key=lambda r: r[0]) for j, (g, c) in enumerate(zip(webs, cols))]
    # Full 324x432 constant binary pairing check at both points
    aa, bb = [[r for r in samples[0] if r[0] == d] for d in (-1, 1)]
    P1 = pairing([r[2] for r in aa], [r[2] for r in bb])
    P0_x = pairing([r[1] for r in aa], [r[1] for r in bb])
    assert len(aa) == 324 and len(bb) == 432 and P0_x == P1 and rank(P0_x) == 19
    chosen = [[A[i] for i in independent(r[2] for r in A)] for A in samples]
    degs = [[r[0] for r in a] for a in chosen]
    assert list(map(sum, degs)) == [6, 0, 0, 0]
    vectors = [[[r[t] for r in a] for a in chosen] for t in (1, 2)]
    G = pairing(vectors[1][0], vectors[1][0])
    G0 = gram0(G, degs[0])
    ker = eliminate(G0)[1]
    assert rank(G) == 180 and rank(G0) == 178
    pivot = {}
    for c in ker:
        d, = {degs[0][i] for i in support(c)}
        p_ = max(support(c))
        pivot[d] = p_
        for vec in vectors:
            vec[0][p_] = lin(vec[0], c)
    assert set(pivot) == {1, 5}
    gram = [pairing(b, b) for b in vectors[1]]
    assert all(rank(g) == len(g) for g in gram)
    # A degree -5 generator is orthogonal at E=1 to every word with
    # degree d unless d-5 is a nonnegative multiple of 6. The unweighted
    # vector of the degree-one radical lift spans that orthogonal line.
    assert pivot == {1: 127, 5: 178}
    assert [i for i, d in enumerate(degs[0]) if d >= 5 and (d-5) % 6 == 0] == [178]
    assert gram[0][127] == 1 << 178
    y_rows = [v for d, _, v in samples[0] if d < 5 or (d-5) % 6]
    assert len(y_rows) == 4140 and len(list(independent(y_rows))) == 179
    u = vectors[1][0][127]
    assert all(dot(u, v) == 0 for v in y_rows)
    assert sum(bool(x) for x in u) == 54
    assert cols[0] == sorted(set(cols[0]))
    ids = (0, 6, 18)
    witness = tuple(cols[0][i] for i in ids)
    assert tuple(u[i] for i in ids) == (58, 59, 1)
    assert tuple(''.join(map(str, c[1:])) for c in witness) == (
        "012102021012211020010202121021102120221001",
        "012120210102010221210212010120012012120120",
        "012210201021021210120102102012201201012012")
    assert all({c[e] for e in row} == {0, 1, 2} for row in WEB for c in witness)
    common = [j for j, row in enumerate(WEB, 1)
              if all(len({c[e] for c in witness}) == 1 for e in row)]
    assert common == [1]
    print("[PASS] W4 degree -5 obstruction. Orthogonal line for 4140 words of rank 179,"
          " support 54, colors 0/6/18 with common star v1 alone.")
    maps = []
    for j in range(4):
        k = (j + 1) % 4
        trans = match(cols, j)
        P_img = [[move(v, trans, len(cols[k]), t) for v in vectors[t][j]] for t in (0, 1)]
        lhs = pairing(P_img[1], vectors[1][k])
        piv_k, _ = eliminate(gram[k])
        C = [solve(piv_k, p_) for p_ in lhs]
        assert rank(C) == len(trans)
        maps.append(C)
    assert list(map(rank, maps)) == [108, 60, 12, 72]
    res = dict(raw=analyze(degs, gram, maps), paired=analyze(degs, gram, maps, True))
    for d, p_ in pivot.items():
        ds = [a[:] for a in degs]
        ds[0][p_] -= 6
        assert sum(ds[0]) == 0 and rank(gram0(gram[0], ds[0])) == 180
        res["divide" + str(d)] = analyze(ds, gram, maps, True)
    assert res["raw"]["ranks"] == [107, 60, 12, 72] and res["raw"]["homology"] == [1, 1, 0, 0]
    assert res["paired"]["ranks"] == [107, 60, 12, 71] and res["paired"]["graded"] == [{}, {-4: 1}, {}, {4: 1}]
    assert res["divide1"]["ranks"] == [108, 60, 12, 72] and res["divide1"]["graded"] == [{}, {}, {}, {}]
    assert res["divide5"]["ranks"] == [107, 60, 12, 71] and res["divide5"]["homology"] == [2, 1, 0, 1]
    gz = gram0(gram[0], degs[0])
    enter = restrict(maps[3], degs[3], degs[0], 1)
    leave = restrict(maps[0], degs[0], degs[1], 1)
    deg0 = [i for i, d in enumerate(degs[3]) if d == 0]
    images = [enter[i] for i in deg0]
    paircols = [combine(gz, w) for w in images]
    assert rank(paircols) == 4
    rowids = list(independent(bytes((v >> i) & 1 for v in paircols) for i in range(180)))
    minor2 = [[(v >> i) & 1 for v in paircols] for i in rowids]
    assert deg0 == [40, 41, 42, 43] and rowids == [51, 52, 58, 59]
    assert minor2 == [[1, 1, 1, 1], [1, 0, 1, 0], [0, 1, 0, 0], [0, 1, 1, 0]]
    one = [i for i, d in enumerate(degs[0]) if d == 1]
    assert [rank([a[i] for i in one]) for a in (maps[0], leave)] == [16, 15]
    assert rank(images + [1 << pivot[1]]) == 5 and not leave[pivot[1]] and maps[0][pivot[1]]
    # Check Table 1 kernel vs. complement q-rank shift under dividing r_1 or r_5 by E
    def ksplit(d0_degs, matrix):
        ker_c, comp_c = Counter(), Counter()
        vals = sorted(set(d0_degs))
        prev_r = {}
        for b in vals:
            cols_le = [matrix[i] for i, a in enumerate(d0_degs) if a <= b and (b - a) % 6 == 0]
            rb = rank(cols_le)
            pr = prev_r.get(b % 6, 0)
            prev_r[b % 6] = rb
            comp_c[b] = rb - pr
            ker_c[b] = d0_degs.count(b) - comp_c[b]
        return ker_c, comp_c
    # Boozer, Math. Ann. 392 (2025), p. 53, Table 1, also preprint v1.
    # Include the terms in parentheses, without assuming the asserted
    # identification of the disappearing vectors with kernel generators.
    KERNEL=[
        [0,0,2,1,11,3,19,4,18,3,9,1,1],
        [0,1,1,9,9,18,16,19,15,11,7,2,0],
        [0,0,1,7,3,15,4,16,3,9,1,1,0],
        [0,0,0,1,0,3,0,4,0,3,0,1,0]]
    COMPLEMENT=[
        [1,0,9,9,18,16,19,16,11,7,2,0,0],
        [0,1,7,3,15,4,16,3,9,1,1,0,0],
        [0,1,0,3,0,4,0,3,0,1,0,0,0],
        [0,2,1,11,3,19,4,18,3,9,1,1,0]]
    for j, matrix in enumerate(maps):
        ker, comp = ksplit(degs[j], matrix)
        assert all(-6 <= d <= 6 for d in degs[j])
        assert [ker[d] for d in range(-6, 7)] == KERNEL[j]
        assert [comp[d] for d in range(-6, 7)] == COMPLEMENT[j]
    print("[PASS] W4 all eight Table 1 multiplicity rows (journal and preprint).")
    k_base, c_base = ksplit(degs[0], maps[0])
    d_div1 = degs[0][:]
    d_div1[pivot[1]] -= 6
    k_div1, c_div1 = ksplit(d_div1, maps[0])
    d_div5 = degs[0][:]
    d_div5[pivot[5]] -= 6
    k_div5, c_div5 = ksplit(d_div5, maps[0])
    diff_c = lambda a, b: {k: a[k] - b[k] for k in set(a) | set(b) if a[k] != b[k]}
    assert diff_c(k_div1, k_base) == {} and diff_c(c_div1, c_base) == {-5: 1, 1: -1}
    assert diff_c(k_div5, k_base) == {-1: 1, 5: -1} and diff_c(c_div5, c_base) == {}
    print("[PASS] W4 native enlargement exhaustion: det=(E^2,1,1,1), full 324x432 binary rank 19, paired (0,1,0,1), divide1 (0,0,0,0), Table 1 complement shift q^-5-q, second rank-4 minor.")
    return samples, P1




def verify_c30_and_w4_direct_geometry(w4_reference=None):
    """Verify planar empty-disk supports, spherical Euler characteristic, local
    Euler increments, and direct degree-0 closed pairings at both GF(64) points
    for C30#2 (edge 14) and W4 (edge e4), independently of I-H transfer code."""
    from collections import defaultdict as _dd
    from functools import lru_cache as _lru
    from itertools import product as _prod

    POINTS = ((2, 48, 17), (1, 59, 58))
    SHIFT = (1, 1, 2, 1)
    EXP = [1]
    for _ in range(62):
        a = 2 * EXP[-1]
        EXP.append(a ^ 67 if a >= 64 else a)
    LOG = {x: i for i, x in enumerate(EXP)}
    MUL = tuple(bytes(EXP[(LOG[i] + LOG[j]) % 63] if i and j and j < 64 else 0 for j in range(256)) for i in range(64))

    def rot(t): return min(t[i:] + t[:i] for i in range(3))
    def canon(g): return tuple(sorted(rot(r) for r in g))
    @_lru(None)
    def sphere(g):
        n = len(g)
        assert n and all(len(r) == len(set(r)) == 3 for r in g)
        inc = {}
        for v, r in enumerate(g):
            for e in r: inc.setdefault(e, []).append(v)
        assert all(len(u) == 2 for u in inc.values())
        twin = {(v, e): (w, e) for e, (a, b) in inc.items() for v, w in ((a, b), (b, a))}
        nxt = {(v, e): (v, r[(i + 1) % 3]) for v, r in enumerate(g) for i, e in enumerate(r)}
        start = next(iter(twin))
        reached = {start}; queue = [start]
        for d in queue:
            for u in (twin[d], nxt[d]):
                if u not in reached: reached.add(u); queue.append(u)
        assert len(reached) == 3 * n
        fc = 0
        while reached:
            fc += 1; d = start = next(iter(reached))
            while d in reached: reached.remove(d); d = nxt[twin[d]]
            assert d == start
        assert n - len(inc) + fc == 2
        return fc
    def join_labels(pairs):
        p_ = {e: e for pair in pairs for e in pair}
        for a, b in pairs:
            i, j = p_[a], p_[b]
            p_ = {x: min(i, j) if y in (i, j) else y for x, y in p_.items()}
        return p_
    def smooth_g(rest, pairs):
        p_ = join_labels(pairs)
        new = tuple(tuple(p_.get(x, x) for x in r) for r in rest)
        circles = set(p_.values()) - {e for r in new for e in r}
        return new, circles
    def faces_g(g):
        inc = _dd(list)
        for i, row in enumerate(g):
            for e in row: inc[e].append(i)
        left = {(i, e) for i, r in enumerate(g) for e in r}
        while left:
            start = i, e = min(left)
            vs, rim, ext = [], [], []
            while (i, e) in left:
                left.remove((i, e))
                row = g[i]; j = row.index(e)
                vs.append(i); ext.append(row[(j + 1) % 3])
                e = row[j - 1]; rim.append(e); i = sum(inc[e]) - i
            yield tuple(vs), tuple(rim), tuple(ext)
    def cut_g(g, e):
        ends = lambda r: (r[(r.index(e) + 1) % 3], r[r.index(e) - 1])
        (a, b), (c, d) = [ends(r) for r in g if e in r]
        return tuple(r for r in g if e not in r), (a, b, c, d)
    def branches(g, path=(), required=False):
        if not g: yield path; return
        if any(len(set(r)) < 3 for r in g):
            assert not required; return
        vs, r, x = min(faces_g(g), key=lambda z: (len(z[1]), z[1]))
        n = len(r)
        if n > 4:
            assert not required; return
        rest = tuple(row for i, row in enumerate(g) if i not in vs)
        if n == 3:
            yield from branches(rest + (x,), path + (("T", r, x, ()),), required)
        else:
            for j in range(2 if n == 4 else 1):
                y = x[j:] + x[:j]
                new, cs = smooth_g(rest, list(zip(y[::2], y[1::2])))
                yield from branches(new, path + (("S" if n == 4 else "B", r[j:] + r[:j], y, tuple(sorted(cs))),), required)
    def words_g(g, first, mark):
        if not first:
            yield from branches(g, required=True); return
        for e in sorted({u for r in g for u in r}):
            rest, (a, b, c, d) = cut_g(g, e)
            new, cs = smooth_g(rest, [(a, d), (b, c)])
            assert not cs
            yield from branches(new, (("Z", (e,), (a, d, b, c), ()),), required=(e == mark))
    def verify_path_disk(g, path):
        for idx, (kind, r, x, cs) in enumerate(path):
            sphere(g)
            n = len(r)
            assert len(set(r)) == n == dict(T=3, B=2, S=4, Z=1)[kind]
            assert set(x).isdisjoint(r)
            nodes = [(r[0], x[0], x[2]), (r[0], x[3], x[1])] if kind == "Z" else [(r[i - 1], x[i], r[i]) for i in range(n)]
            sub = list(canon(g))
            for v in nodes: sub.remove(rot(v))
            assert not any(set(t) & set(r) for t in sub)
            if kind == "T":
                g = tuple(sub) + (x,); assert not cs
            else:
                g, got = smooth_g(sub, list(zip(x[::2], x[1::2])))
                assert got == set(cs)
                assert (idx == len(path) - 1) == (len(got) == 1 and not g)
                assert idx == len(path) - 1 or not got
        assert not g
    def colors_edge(g):
        ends = {}
        for v, r in enumerate(g):
            for e in r: ends.setdefault(e, []).append(v)
        c = [-1] * (1 + max(ends)); mask = [0] * len(g)
        def visit(todo):
            if not todo:
                yield tuple(c); return
            e = max(todo, key=lambda u: (mask[ends[u][0]] | mask[ends[u][1]]).bit_count())
            a, b = ends[e]; used = mask[a] | mask[b]
            for i in range(3):
                if used & (1 << i): continue
                c[e] = i; mask[a] ^= 1 << i; mask[b] ^= 1 << i
                yield from visit(todo - {e})
                mask[a] ^= 1 << i; mask[b] ^= 1 << i; c[e] = -1
        return sorted(visit(set(ends)))
    @_lru(None)
    def val64(pt, h, p_):
        e = sum(p_[k] * LOG[pt[k]] - 32 * h[k] * LOG[pt[k - 1] ^ pt[k - 2]] for k in range(3))
        return EXP[e % 63]
    def geom_eval(g, path, cols):
        verify_path_disk(g, path)
        slots = []
        for kind, r, _, cs in path:
            if kind == "B": slots.append((r[0], 2))
            for u in cs: slots.append((u, 3))
        data = []
        for idx, c in enumerate(cols):
            h = [0, 0, 0]; ok = True
            for kind, r, x, cs in path:
                if kind == "T":
                    if len({c[e] for e in x}) != 3: ok = False; break
                else:
                    if any(c[a] != c[b] for a, b in zip(x[::2], x[1::2])): ok = False; break
                    lo = [c[a] for a in x[::2]]
                    if kind == "S":
                        if c[r[1]] != c[r[3]]: ok = False; break
                        sh, sm = lo + [c[r[0]], c[r[2]], c[r[1]]], 2
                    else:
                        sh, sm = lo + [c[u] for u in r], 1
                    for k in range(3): h[k] += sum(i != k for i in sh) - sm - sum(i != k for i in lo)
                for u in cs:
                    for k in range(3): h[k] += int(c[u] != k)
            if ok:
                data.append((idx, tuple(h), tuple(c[u] for u, _ in slots)))
        # Each path ends in one circle. Its undotted degree is determined
        # even when no coloring extends.
        base = -2 + sum(int(m == "Z") - int(m == "B") for m, *_ in path)
        assert all(-sum(h) == base for _, h, _ in data)
        return base, slots, data
    def indep(vecs):
        piv = {}
        for i, v in enumerate(vecs):
            w = bytearray(v)
            for j, k in enumerate(w):
                if not k: continue
                if j not in piv:
                    piv[j] = w.translate(MUL[EXP[-LOG[k] % 63]]); yield i; break
                w[:] = bytes(a ^ b for a, b in zip(w, piv[j].translate(MUL[k])))
    def elim_f2(A):
        piv, ker = {}, []
        for j, v in enumerate(A):
            c = 1 << j
            while v:
                k = v.bit_length() - 1
                if k not in piv: piv[k] = (v, c); break
                u, b = piv[k]; v ^= u; c ^= b
            if not v: ker.append(c)
        return piv, ker
    def rank_f2(A): return len(elim_f2(A)[0])
    def solve_f2(piv, v):
        c = 0
        while v:
            u, b = piv[v.bit_length() - 1]; v ^= u; c ^= b
        return c
    def comb_f2(A, c):
        out = 0
        while c:
            b = c & -c; out ^= A[b.bit_length() - 1]; c ^= b
        return out
    def closed_pair(src, tgt, shift):
        rows = []
        for s_ in src:
            f = 0
            for i, t_ in enumerate(tgt):
                if s_[0] + t_[0] + shift: continue
                b0 = 0
                for a, b in zip(s_[1], t_[1]):
                    if a and b: b0 ^= MUL[a][b]
                b1 = 0
                for a, b in zip(s_[2], t_[2]):
                    if a and b: b1 ^= MUL[a][b]
                assert b0 == b1 and b0 in (0, 1)
                if b0: f |= 1 << i
            rows.append(f)
        return rows
    def run_direct(name, g, mark, exp_dims, exp_paths, exp_words, exp_ranks, exp_h):
        rest, (a, b, c, d) = cut_g(g, mark)
        H = rest + ((mark, d, a), (mark, b, c))
        k0, r0 = smooth_g(rest, [(a, b), (c, d)])
        k1, r1 = smooth_g(rest, [(a, d), (b, c)])
        assert not r0 and not r1
        webs = (g, H, k0, k1)
        for w in webs: sphere(w)
        cols = [colors_edge(w) for w in webs]
        assert [len(x) for x in cols] == exp_dims
        A = []
        for j, (w, cl) in enumerate(zip(webs, cols)):
            p_cnt = 0; ws = []
            for path in words_g(w, j == 0, mark):
                p_cnt += 1
                base, slots, data = geom_eval(w, path, cl)
                for ds in _prod(*(range(m) for _, m in slots)):
                    y, x = bytearray(len(cl)), bytearray(len(cl))
                    for idx, h, sc in data:
                        p_ = [0, 0, 0]
                        for d_, c_ in zip(ds, sc): p_[c_] += d_
                        ptup = tuple(p_)
                        y[idx] = val64(POINTS[1], h, ptup)
                        x[idx] = val64(POINTS[0], h, ptup)
                    ws.append((base + 2 * sum(ds), bytes(y), bytes(x)))
            assert p_cnt == exp_paths[j] and len(ws) == exp_words[j]
            ws.sort(key=lambda z: z[0])
            if name == "W4":
                if w4_reference is not None:
                    # Geometry uses (d,y,x). The lattice uses (d,x,y).
                    assert [(d, x, y) for d, y, x in ws] == w4_reference[0][j]
                if j == 0:
                    assert sum(-6 <= d <= 6 for d, _, _ in ws) == 4242
                    assert sum(d == 8 for d, _, _ in ws) == 6
                    # Repeat the arbitrary-tester bound on these disk paths alone.
                    for pos, dim in ((2, 30), (1, 29)):
                        def span(pred):
                            V = [z[pos] for z in ws if pred(z[0])]
                            return [V[i] for i in indep(V)]
                        even = span(lambda d: d % 2 == 0)
                        neg = span(lambda d: d < 0 and d % 2)
                        low = span(lambda d: d == -3)
                        assert (len(even), len(neg), len(low)) == (120, dim, 10)
                        def product64(v, w):
                            s = 0
                            for a, b in zip(v, w):
                                s ^= MUL[a][b]
                            return s
                        G = [bytes(product64(v, w) for w in even) for v in even]
                        assert len(list(indep(G))) == 120
                        assert not any(product64(v, w) for v in neg for w in even + neg)
                        assert not any(product64(v, z[pos]) for v in low for z in ws if z[0] == 1)
                    src, tgt = [[z for z in ws if z[0] == d] for d in (-1, 1)]
                    block = closed_pair(src, tgt, 0)
                    assert (len(src), len(tgt), rank_f2(block)) == (324, 432, 19)
                    if w4_reference is not None:
                        assert block == w4_reference[1]
                        print("[PASS] W4 disk and lattice samples match. Two-point bound on disk paths gives 19.")
            sel = [ws[i] for i in indep(z[1] for z in ws)]
            assert len(sel) == exp_dims[j]
            A.append(sel)
        B = [closed_pair(h, h, 0) for h in A]
        # Build 4 marked cobordism transitions from exterior signatures
        outer = sorted({e for row in g for e in row} - {mark, a, b, c, d})
        ports_t = ((a, b, c, d), (a, b, c, d), (min(a, b),) * 2 + (min(c, d),) * 2, (min(a, d), min(b, c), min(b, c), min(a, d)))
        sigs = {}
        for j, cl in enumerate(cols):
            for i, r in enumerate(cl):
                key = tuple(r[z] for z in ports_t[j] + tuple(outer))
                assert j not in sigs.setdefault(key, {})
                sigs[key][j] = i
        hits = [[] for _ in range(4)]
        for key, ix in sigs.items():
            v = key[:4]
            t = tuple(u != v[0] for u in v)
            j = ((0, 1, 0, 1), (0, 0, 1, 1), (0, 0, 0, 0), (0, 1, 1, 0)).index(t)
            assert set(ix) == {j, (j + 1) % 4}
            h = tuple(int(any(z != q for z in v)) - sum(z != q for z in v) // 2 for q in range(3))
            assert -sum(h) == SHIFT[j]
            hits[j].append((ix[j], ix[(j + 1) % 4], val64(POINTS[0], h, (0, 0, 0)), val64(POINTS[1], h, (0, 0, 0))))
        C = []
        for j in range(4):
            k = (j + 1) % 4
            im = []
            for d_, y, x in A[j]:
                u, v_ = bytearray(exp_dims[k]), bytearray(exp_dims[k])
                for i0, j0, cx, cy in hits[j]:
                    u[j0] = MUL[y[i0]][cy]; v_[j0] = MUL[x[i0]][cx]
                im.append((d_ + SHIFT[j], bytes(u), bytes(v_)))
            C.append(closed_pair(im, A[k], 0))
        got_ranks = [[rank_f2(P) for P in B], [rank_f2(P) for P in C]]
        assert got_ranks == exp_ranks
        if got_ranks[0] == exp_dims:
            diffs = []
            for j in range(4):
                piv, ker = elim_f2(B[(j + 1) % 4])
                assert not ker
                diffs.append([solve_f2(piv, f) for f in C[j]])
            for j in range(4):
                assert all(comb_f2(diffs[j], w) == 0 for w in diffs[j - 1])
        hh = []
        for j in range(4):
            row = {}
            for d_ in sorted({z[0] for z in A[j]}):
                r_ = rank_f2([c_ for c_, z in zip(B[j], A[j]) if z[0] == d_])
                o_ = rank_f2([c_ for c_, z in zip(C[j], A[j]) if z[0] == d_])
                i_ = rank_f2([c_ for c_, z in zip(C[j - 1], A[j - 1]) if z[0] + SHIFT[j - 1] == d_])
                assert r_ >= o_ + i_
                if r_ > o_ + i_: row[d_] = r_ - o_ - i_
            hh.append(row)
        assert hh == exp_h
        return len(sigs), [len(x) for x in hits]

    # (a) C30#2 (edge 14 -> 1-based mark 15): unconditional geometric witness H = (0, 2, 4, 2)
    c30_rot = [
        [4,7,1],[0,9,2],[1,11,3],[2,13,4],[3,5,0],[4,15,6],[5,17,7],[6,8,0],[7,19,9],[8,10,1],
        [9,21,11],[10,12,2],[11,23,13],[12,14,3],[13,24,15],[14,16,5],[15,26,17],[16,18,6],[17,27,19],[18,20,8],
        [19,28,21],[20,22,10],[21,29,23],[22,24,12],[23,25,14],[24,29,26],[25,27,16],[26,28,18],[27,29,20],[28,25,22],
    ]
    c30_edges = [(i, j) for i, r in enumerate(c30_rot) for j in r if i < j]
    assert len(c30_edges) == 45 and c30_edges[14] == (7, 8)
    c30_web = tuple(tuple(1 + c30_edges.index(tuple(sorted((i, j)))) for j in r) for i, r in enumerate(c30_rot))
    run_direct(
        "C30#2", c30_web, 15,
        [132, 222, 204, 114], [377, 16, 14, 8], [4968, 222, 204, 114],
        [[132, 222, 204, 114], [78, 142, 58, 54]],
        [{}, {3: 1, 4: 1}, {-2: 1, -1: 1, 0: 1, 1: 1}, {-4: 1, -3: 1}],
    )
    print("[PASS] C30#2 (edge 14) direct closed-pairing geometric certificate: 377/16/14/8 disk paths, Gram=(132,222,204,114), transfers=(78,142,58,54), H=(0,2,4,2).")

    # (b) W4 = webpaper4 (edge e4): empty-disk support + 252 exterior colorings + direct paired homology
    w4_web = (
        (1,2,3),(1,12,4),(4,13,5),(5,14,6),(2,6,7),(7,15,8),(8,16,9),
        (3,9,10),(10,17,11),(11,18,12),(19,30,37),(13,19,20),(20,38,21),
        (14,21,22),(22,39,23),(15,23,24),(24,40,25),(16,25,26),(26,41,27),
        (17,27,28),(28,42,29),(18,29,30),(31,37,36),(31,32,38),
        (32,33,39),(33,34,40),(34,35,41),(35,36,42))
    nsig, hcnts = run_direct(
        "W4", w4_web, 4,
        [180, 168, 72, 84], [294, 14, 8, 7], [4248, 168, 72, 84],
        [[178, 168, 72, 84], [107, 60, 12, 71]],
        [{}, {-4: 1}, {}, {4: 1}],
    )
    assert nsig == 252 and hcnts == [108, 60, 12, 72]
    print("[PASS] W4 (edge e4) direct disk-support geometry: 294/14/8/7 disk paths, 252 exterior colorings (108,60,12,72), paired H=(0,1,0,1).")


def verify_dodecahedral_collars():
    """Rebuild every short boundary disk, the graded pairing and all 30 squares."""
    web, nxt = make_web_from_ccw(BENCHMARKS["C20#1(Ih)"][-1])
    K = enumerate_tait_web(web)
    orbits = kempe_classes_with_cycles(web, K)
    assert len(orbits) == 10
    assert all(d == 3 and len(g) == 6 and set(g.values()) == {(1, 1, 1)} for d, g in orbits)
    xs = (1, 59, 58)
    inv = tuple(F.inv[F.sqrt[xs[i] ^ xs[j]]] for i, j in ((0, 1), (0, 2), (1, 2)))
    def basis(items):
        piv = {}
        for label, val in items:
            while val:
                i = val.bit_length()
                if i not in piv:
                    piv[i] = val
                    yield label
                    break
                val ^= piv[i]

    # In the F4 subfield of F64, 59 is omega and 58 is 1+omega.
    # Store the coefficients of 1 and omega in consecutive bits.
    bits = {0: 0, 1: 1, 59: 2, 58: 3}

    def binary(v):
        return sum(bits[a] << (2*i) for i, a in enumerate(v))

    def pair(v, w):
        z = 0
        for i, a in enumerate(v):
            z ^= F.mul[a][w[i]]
        assert z in (0, 1)
        return z

    def matrix(vs, ws, ordinary=True):
        return [sum(pair(v, w) << j for j, (b, w) in enumerate(ws)
                    if not ordinary or d+b == 0) for d, v in vs]

    def rank(m):
        return len(list(basis(enumerate(m))))

    def smooth(e, pairs):
        u, v = web.endpoints[e]
        out = web.copy()
        del out.adj[u], out.adj[v], out.endpoints[e]
        for left, right in pairs:
            a, b = (next(t for t in web.endpoints[k] if t not in (u, v)) for k in (left, right))
            out.adj[b][out.adj[b].index(right)] = left
            out.endpoints[left] = (a, b)
            del out.endpoints[right]
        return out

    def build(g, n):
        colors, vs, ds = reduce_web_basis_gf64(g, [nxt[0]], xs, inv, check_disk=True)
        sample = list(zip(ds, vs))
        assert len(colors[1]) == len(sample) == rank(matrix(sample, sample)) == n
        return colors, sample

    primary = get_1step_foams(web, nxt, K, xs, check_disk=True)
    assert len(primary) == 2160
    a0 = list(basis((z, binary(z[1])) for z in sorted(primary, key=lambda z: z[0])))
    assert Counter(d for d, v in a0) == {-3: 9, -1: 20, 1: 20, 3: 11}
    assert rank(matrix(a0, a0, False)) == 60
    # Keep the full list for the pairing ranks, and select an ordinary basis.
    full = a0
    g = matrix(full, full)
    a0 = [full[i] for i in basis(enumerate(g))]
    assert len(a0) == rank(matrix(a0, a0)) == 58
    assert Counter(d for d, _ in a0) == {-3: 9, -1: 20, 1: 20, 3: 9}
    # One undotted cone extends the regular image at E=0 to rank 60.
    cone = (-3, [int(i in orbits[0][1]) for i in range(60)])
    plus = full + [cone]
    conical = [plus[i] for i in basis(enumerate(matrix(plus, plus)))]
    assert len(conical) == rank(matrix(conical, conical)) == 60
    assert Counter(d for d, _ in conical) == {-3: 10, -1: 20, 1: 20, 3: 10}
    low = {1: {-3: [], -1: []}, 3: {-3: [], -1: []}}
    pairs_at_first_edge = {1: [], 3: []}
    assert [min(g) for _,g in orbits] == list(range(10))
    assert [v for v,_ in K[1][:10]] == sorted(v for v,_ in K[1])[:10]
    for e in K[0]:
        h, (_, a, d, c, b) = ih_move(web, e)
        pairs = [(), (), ((a, b), (c, d)), ((a, d), (c, b))]
        corners = [(K, a0), build(h, 72), build(smooth(e, pairs[2]), 48),
                   build(smooth(e, pairs[3]), 36)]
        outer = [k for k in K[0] if k not in (e, a, b, c, d)]
        keys = []
        for j, ((labels, colors, _), samples) in enumerate(corners):
            row = {}
            for i, (word, _) in enumerate(colors):
                paint = dict(zip(labels, word))
                for left, right in pairs[j]:
                    paint[right] = paint[left]
                row[tuple(paint[k] for k in [a, b, c, d]+outer)] = i
            assert len(row) == len(colors)
            keys.append(row)

        def transport(s, t, saddle=False):
            common = keys[s].keys() & keys[t].keys()
            links = []
            for key in common:
                palette = set(key[:4])
                assert len(palette) == (1 if saddle else 2)
                scale = xs[key[0]] if saddle else F.sqrt[xs[min(palette)] ^ xs[max(palette)]]
                links.append((keys[s][key], keys[t][key], scale))
            for weight, v in corners[s][1]:
                out = [0]*len(keys[t])
                for i, j, k in links:
                    out[j] = F.mul[k][v[i]]
                yield weight + 1 + int(saddle), out
        for j in (1, 3):
            factor = 6 if j == 1 else 3
            assert Counter(d for d, _ in corners[j][1]) == {
                d: factor*k for d,k in zip((-4,-2,0,2,4), (1,3,4,3,1))}
            for wt, v in transport(j, 0):
                if wt >= 0:
                    continue
                assert wt in (-3, -1)
                if wt == -3:
                    vals = [set(v[i] for i in cl) for _, cl in orbits]
                    assert vals.count({1}) == 2 and vals.count({0}) == 8
                    if e == K[0][0]:
                        pairs_at_first_edge[j].append(tuple(i for i,x in enumerate(vals) if x == {1}))
                low[j][wt].append(v)
        def solve(forms, rows):
            # forms are columns of a symmetric Gram matrix
            piv = {}
            for j, x in enumerate(forms):
                word = 1 << j
                while x:
                    p = x.bit_length()
                    if p not in piv:
                        piv[p] = x, word
                        break
                    y, w = piv[p]
                    x ^= y
                    word ^= w
                assert x
            for x in rows:
                word = 0
                while x:
                    y, w = piv[x.bit_length()]
                    x ^= y
                    word ^= w
                yield word

        maps = []
        for j, expected in enumerate((35, 35, 11, 23)):
            k = (j+1) % 4
            transferred = list(transport(j, k, j == 2))
            targets = corners[k][1]
            cols = list(solve(matrix(targets, targets), matrix(transferred, targets)))
            assert rank(cols) == expected
            maps.append(cols)
        for j, cols in enumerate(maps):
            nxt_map = maps[(j+1) % 4]
            for x in cols:
                y = 0
                while x:
                    i = x.bit_length() - 1
                    x ^= 1 << i
                    y ^= nxt_map[i]
                assert y == 0
            assert len(cols) - rank(cols) - rank(maps[j-1]) == (0, 2, 2, 2)[j]
            # Restrict each arrow before subtracting its rank. The saddle
            # raises degree by two and each of the other three maps by one.
            ds = [d for d, _ in corners[j][1]]
            prev = [d for d, _ in corners[j-1][1]]
            after = [d for d, _ in corners[(j+1) % 4][1]]
            assert all(ds[i] + 1 + int(j == 2) == after[t]
                       for i, x in enumerate(cols) for t in range(len(after)) if (x >> t) & 1)
            surviving = []
            for d in sorted(set(ds)):
                outgoing = rank([x for i, x in enumerate(cols) if ds[i] == d])
                incoming = rank([x for i, x in enumerate(maps[j-1])
                                 if prev[i] + 1 + int(j == 3) == d])
                copies = ds.count(d) - incoming - outgoing
                assert copies >= 0
                surviving.extend([d] * copies)
            assert surviving == ([], [-2, 0], [-5, 4], [0, 2])[j]

        # Only the two arrows adjacent to the enlarged corner change basis.
        corners[0] = K, conical
        for j, expected in ((0, 35), (3, 23)):
            target = corners[(j+1) % 4][1]
            images = list(transport(j, (j+1) % 4))
            maps[j] = list(solve(matrix(target, target), matrix(images, target)))
            assert rank(maps[j]) == expected
        for j, cols in enumerate(maps):
            assert len(cols) - rank(cols) - rank(maps[j-1]) == 2
            for x in cols:
                y = 0
                while x:
                    y ^= maps[(j+1) % 4][x.bit_length()-1]
                    x ^= 1 << (x.bit_length()-1)
                assert y == 0
    assert pairs_at_first_edge == {1: [(0,6),(0,5),(4,5),(1,4),(6,7),(4,6)],
                                  3: [(2,9),(2,8),(3,9)]}
    for wt, count, dim in ((-3, 90, 9), (-1, 270, 20)):
        ih, zip_in = low[1][wt], low[3][wt]
        assert (len(ih), len(zip_in)) == (2*count, count)
        for vs in (ih, zip_in, ih+zip_in):
            independent = list(basis((v, binary(v)) for v in vs))
            assert len(independent) == dim
            assert rank(matrix([(wt, v) for v in independent], full)) == dim
            assert rank(matrix([(wt, v) for v in independent], a0)) == dim
    print("[PASS] C20 nine degree -3 supports at the first edge and all 30 conical diagrams, H=(2,2,2,2).")
    print("[PASS] C20 all 30 edges, 1080 negative images, ranks 9+20, Gram rank 58, "
          "ordinary map ranks (35,35,11,23), H=(0,2,2,2), degrees ([],[-2,0],[-5,4],[0,2]).")


def verify_fixed_matching_torus():
    """Verify the existential matching quantifier on H(4,1,2), ineligible H(3,1,2)
    direction coloring (V=6), and the fixed-matching exact-2 equivalence through pq <= 12."""
    # (a) Ineligible direction coloring on H(3,1,2) has V = 6 (4 does not divide 6)
    k33 = build_toroidal_fullerene(3, 1, 2)
    # Direction coloring: each black vertex 2*u has neighbors (2*u+1, ..., ...) in order 0,1,2
    # Every vertex has cyclic order (0,1,2) => +1, so V = 6 for 6 vertices!
    edges_k33, _, cols_k33, _, _, _ = enumerate_tait_and_vigneron(k33)
    dir_col = {}
    for u in range(0, 6, 2):
        for col_idx, nb in enumerate(k33[u]):
            dir_col[tuple(sorted((u, nb)))] = col_idx
    v_dir = 0
    for v in range(6):
        c0, c1, c2 = [dir_col[tuple(sorted((v, nb)))] for nb in k33[v]]
        v_dir += 1 if (c0, c1, c2) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1
    assert v_dir == 6 and v_dir % 4 != 0

    # (b) H(4,1,2): direction coloring keeping color 0, 1, 2 gives [-8,8], [-8,0,8], [-8,8]
    h412 = build_toroidal_fullerene(4, 1, 2)
    edges4, _, cols4, _, _, _ = enumerate_tait_and_vigneron(h412)
    eidx4 = {e: i for i, e in enumerate(edges4)}
    dir_edges = [set() for _ in range(3)]
    for u in range(0, 8, 2):
        for k, nb in enumerate(h412[u]):
            dir_edges[k].add(eidx4[tuple(sorted((u, nb)))])
    charges_by_k = [set() for _ in range(3)]
    for c in cols4:
        vsum = 0
        for v in range(8):
            c0, c1, c2 = [c[eidx4[tuple(sorted((v, nb)))]] for nb in h412[v]]
            vsum += 1 if (c0, c1, c2) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1
        for k in range(3):
            if all(c[ei] == k for ei in dir_edges[k]):
                charges_by_k[k].add(vsum)
    assert [sorted(s) for s in charges_by_k] == [[-8, 8], [-8, 0, 8], [-8, 8]]

    # (c) Exhaustive fixed-matching equivalence on all 27 canonical maps through pq <= 12
    def canon_torus(g):
        n = len(g)
        best = None
        for start in range(n):
            for step in (1, -1):
                for off in range(3):
                    ren = {start: 0}
                    order = [start]
                    q = [start]
                    first_nb = g[start][off]
                    ren[first_nb] = 1
                    order.append(first_nb)
                    q.append(first_nb)
                    qi = 0
                    while qi < len(q):
                        u = q[qi]; qi += 1
                        row = g[u] if step == 1 else list(reversed(g[u]))
                        if u == start:
                            idx0 = row.index(first_nb)
                        else:
                            idx0 = min((row.index(w) for w in row if w in ren), default=0)
                        for k in range(3):
                            w = row[(idx0 + k) % 3]
                            if w not in ren:
                                ren[w] = len(order)
                                order.append(w)
                                q.append(w)
                    code = tuple(
                        tuple(ren[w] for w in (g[u] if step == 1 else list(reversed(g[u]))))
                        for u in order
                    )
                    # Canonicalize each vertex rotation relative to min neighbor label
                    code = tuple(
                        (r[i:] + r[:i]) for r in code for i in [r.index(min(r))]
                    )
                    if best is None or code < best:
                        best = code
        return best

    def null_complement(p, q, t, dirs):
        # Complement C_{12} has homology class sum of (e_d) for d not equal to dirs[u],
        # mod 2 in H_1(T^2; F_2) = Z_2^2. On each black vertex, total of all 3 edge steps is
        # (0,0) + (1,0) + (0,1) = (1,1), while matching step is d in {0,1,2}.
        # More directly: trace cycles of complement and sum their Z^2 lift displacements mod lattice.
        n = p * q
        # Each complement edge from black (i,j) in dir d goes to white (i',j') with lift shift (0,0),(1,0),(0,1)
        # In H_1(T^2; F_2) with basis {(p,0), (-t,q)}, a vector (x,y) in lattice satisfies:
        # y = beta * q => beta = y // q; x + beta * t = alpha * p => alpha = (x + beta * t) // p.
        # Compute directly by tracing cycles of the 2-regular complement.
        adj_b = [None] * n
        adj_w = [[] for _ in range(n)]
        for i in range(p):
            for j in range(q):
                u = i * q + j
                keep = dirs[u]
                steps = []
                for d in range(3):
                    if d == keep:
                        continue
                    if d == 0:
                        wi, wj, dx, dy = i, j, 0, 0
                    elif d == 1:
                        wi, wj, dx, dy = (i - 1) % p, j, -1, 0
                    else:
                        wi, wj, dx, dy = ((i - t) % p if j == 0 else i), (j - 1) % q, 0, -1
                    w = wi * q + wj
                    steps.append((w, dx, dy))
                    adj_w[w].append((u, -dx, -dy))
                adj_b[u] = steps
        vis = [False] * n
        tot_a, tot_b = 0, 0
        for start in range(n):
            if vis[start]:
                continue
            cur = start
            prev_w = -1
            sx = sy = 0
            while not vis[cur]:
                vis[cur] = True
                for w, dx, dy in adj_b[cur]:
                    if w != prev_w:
                        sx += dx; sy += dy
                        nxt_u, dx2, dy2 = adj_w[w][0] if adj_w[w][0][0] != cur else adj_w[w][1]
                        sx += dx2; sy += dy2
                        prev_w = w
                        cur = nxt_u
                        break
            assert cur == start and sy % q == 0
            beta = sy // q
            assert (sx + beta * t) % p == 0
            alpha = (sx + beta * t) // p
            tot_a ^= alpha & 1
            tot_b ^= beta & 1
        return (tot_a == 0 and tot_b == 0)

    seen_maps = set()
    hist = Counter()
    matched = Counter()
    for p in range(2, 13):
        for q in range(1, 12 // p + 1):
            if p * q < 3:
                continue
            for t in range(2 if q == 1 else 0, p):
                g = build_toroidal_fullerene(p, q, t)
                code = canon_torus(g)
                if code in seen_maps:
                    continue
                seen_maps.add(code)
                n = p * q
                edges, _, cols, _, _, _ = enumerate_tait_and_vigneron(g)
                eidx = {e: i for i, e in enumerate(edges)}
                # Precompute black-vertex neighbor edge indices in order (dir 0, dir 1, dir 2)
                b_eidx = [[eidx[tuple(sorted((2 * u, nb)))] for nb in g[2 * u]] for u in range(n)]
                v_eidx = [[eidx[tuple(sorted((v, nb)))] for nb in g[v]] for v in range(2 * n)]
                exact = Counter()
                keys_seen = set()
                tests = []
                for c in cols:
                    sgn = [1 if (c[r[0]], c[r[1]], c[r[2]]) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1 for r in v_eidx]
                    charge = sum(sgn)
                    choices = []
                    for k in range(3):
                        dirs = tuple(next(d for d in range(3) if c[b_eidx[u][d]] == k) for u in range(n))
                        key = (k, dirs)
                        keys_seen.add(key)
                        choices.append(key)
                        if all(sgn[2 * u] + sgn[g[2 * u][d]] == 0 for u, d in enumerate(dirs)):
                            exact[key] += 1
                    tests.append((charge, choices))
                for k, dirs in keys_seen:
                    cnt = exact[(k, dirs)]
                    assert cnt == 2 * int(null_complement(p, q, t, dirs))
                    matched[cnt] += 1
                for charge, choices in tests:
                    m = sum(1 for key in choices if exact[key] > 0)
                    assert (m in (1, 3)) if charge % 4 == 0 else m == 0
                    hist[m] += 1
    assert len(seen_maps) == 27 and dict(matched) == {0: 3915, 2: 2232}
    assert dict(hist) == {0: 816, 1: 8622, 3: 2778}
    print("[PASS] Fixed-matching torus check: H(3,1,2) dir V=6, H(4,1,2) [-8,8]/[-8,0,8]/[-8,8], 27 maps (pq<=12): 2,232/6,147 named matchings admit 2 extensions.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled (do not run with -O).")
    cert = BinaryPolyCertifier(n_pts=15, max_deg=42)
    print(f"[PASS] Binary evaluation certificate: 15 GF(64) points -> 90 F_2 rows, full column rank for all even d <= 42.")
    states = verify_3var_theorem(cert)
    verify_conical_and_2step(cert, states)
    verify_dodecahedral_collars()
    verify_w4_closed_minor_and_twopoint()
    verify_c30_and_w4_direct_geometry(verify_w4_enlargement_exhaustion())
    verify_surface_theorems()
    verify_fixed_matching_torus()
    if len(sys.argv) == 3 and sys.argv[1] == "--with-engine":
        import subprocess
        subprocess.run([sys.argv[2], "w4_stars"], check=True)
        subprocess.run([sys.argv[2], "c20_collars"], check=True)
        verify_squares_coordinates(sys.argv[2])
    print("\nALL VERIFICATION ASSERTIONS PASSED!")
