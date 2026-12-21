#!/usr/bin/env python3
"""
verify_snark_5cdc.py
Authors: Gemini 4 Neon, GPT 6.3 Astra and Igniz

Independent Python verification suite for:
  "Kempe Reconfiguration of 5-Cycle Double Covers on Snarks:
   Petersen Subdivisions, Exact Truncation Doubling, and Frozen Embeddings"

Run using Python 3.10+ with assertions enabled:
  python3 verify_snark_5cdc.py

Independent circuit-cover enumeration and simple Kempe adjacency on all
15 graphs, with full component sizes, counts and edge totals from Table 1.
  Group 1: Seven small graphs, frozen criterion and cube regression.
  Group 2: Petersen joint surface/face statistics, both subdivision
           isomorphisms and the action of the 120 ground-set permutations.
  Group 3: Both truncations, projections, 1+2 fibres and neighbour images.
  Group 4: Both Blanusa graphs and all six order-20 graphs, including girth,
           cyclic connectivity, automorphisms and absence of Tait colourings.
           Check the Blanusa 1 satellites and the J5 frozen orbit.
"""

if not __debug__:
    raise SystemExit("Assertions must be enabled (run without -O).")

from collections import Counter, defaultdict, deque
from itertools import combinations, permutations, product


def build_petersen_std():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((i, i + 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
    return 10, edges


def build_petersen_kg():
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    p2v = {p: idx for idx, p in enumerate(pairs5)}
    edges = []
    for u in range(10):
        for v in range(u + 1, 10):
            if set(pairs5[u]).isdisjoint(pairs5[v]):
                edges.append((u, v))
    return 10, edges, pairs5, p2v


def truncate_vertex(n, edges, tv):
    tnodes = [tv, n, n + 1]
    seen = 0
    new_edges = []
    for u, v in edges:
        if u == tv:
            new_edges.append((tnodes[seen], v))
            seen += 1
        elif v == tv:
            new_edges.append((u, tnodes[seen]))
            seen += 1
        else:
            new_edges.append((u, v))
    assert seen == 3
    tri_edges = [(tnodes[0], tnodes[1]), (tnodes[1], tnodes[2]), (tnodes[2], tnodes[0])]
    tri_indices = [len(new_edges), len(new_edges) + 1, len(new_edges) + 2]
    new_edges.extend(tri_edges)
    return n + 2, new_edges, tri_indices


def build_blanusa(tp):
    _, pe = build_petersen_std()
    e1 = (0, 1)
    e2 = (7, 9) if tp == 1 else (2, 3)
    edges = []
    for u, v in pe:
        ep = (min(u, v), max(u, v))
        if ep in (e1, e2):
            continue
        edges.append((u, v))
    for u, v in pe:
        if u <= 1 or v <= 1:
            continue
        edges.append((10 + u - 2, 10 + v - 2))
    edges.extend([(e1[0], 12), (e1[1], 13), (e2[0], 10), (e2[1], 14)])
    return 18, edges


def build_flower(k):
    edges = []
    for i in range(k):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        edges.extend([(b, a), (b, c), (b, d), (a, 4 * ((i + 1) % k))])
        if i < k - 1:
            edges.extend([(c, 4 * (i + 1) + 2), (d, 4 * (i + 1) + 3)])
        else:
            edges.extend([(c, 3), (d, 2)])
    return 4 * k, edges


def build_flower_j5():
    return build_flower(5)


def subdivide_and_join(n, edges, eA, eB):
    kA = (min(eA[0], eA[1]), max(eA[0], eA[1]))
    kB = (min(eB[0], eB[1]), max(eB[0], eB[1]))
    vA, vB = n, n + 1
    out = []
    foundA = foundB = False
    for u, v in edges:
        key = (min(u, v), max(u, v))
        if key == kA:
            out.extend([(u, vA), (vA, v)])
            foundA = True
        elif key == kB:
            out.extend([(u, vB), (vB, v)])
            foundB = True
        else:
            out.append((u, v))
    assert foundA and foundB
    out.append((vA, vB))
    return n + 2, out


# ============================================================
# Independent algorithm: circuit exact-cover + vertex-disjoint grouping
# (Completely distinct from C++'s edge-coloring backtracking)
# ============================================================
def enum_5cdcs_via_circuits(n, edges):
    adj = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei))
        adj[v].append((u, ei))

    # 1. Enumerate all simple circuits (canonicalized by least vertex & direction)
    circuits = []  # list of (edge_mask, vertex_mask, corner_mask)
    corner_id = {}
    cid = 0
    for v in range(n):
        inc_e = sorted(ei for _, ei in adj[v])
        assert len(inc_e) == 3
        for a, b in combinations(inc_e, 2):
            corner_id[(v, a, b)] = cid
            cid += 1
    assert cid == 3 * n

    for s in range(n):
        def dfs_c(curr, first_nbr, prev_e, vmask, emask, cmask):
            for nxt, ei in adj[curr]:
                if ei == prev_e:
                    continue
                if nxt == s:
                    if curr > first_nbr:
                        a, b = (prev_e, ei) if prev_e < ei else (ei, prev_e)
                        c1 = corner_id[(curr, a, b)]
                        # Also corner at s between first edge and ei
                        # Recompute first edge from first_nbr
                        fe = next(e0 for w0, e0 in adj[s] if w0 == first_nbr)
                        a0, b0 = (fe, ei) if fe < ei else (ei, fe)
                        c0 = corner_id[(s, a0, b0)]
                        circuits.append((emask | (1 << ei), vmask, cmask | (1 << c1) | (1 << c0)))
                    continue
                if nxt < s or ((vmask >> nxt) & 1):
                    continue
                if curr == s:
                    dfs_c(nxt, nxt, ei, vmask | (1 << nxt), emask | (1 << ei), 0)
                else:
                    a, b = (prev_e, ei) if prev_e < ei else (ei, prev_e)
                    c1 = corner_id[(curr, a, b)]
                    dfs_c(nxt, first_nbr, ei, vmask | (1 << nxt), emask | (1 << ei), cmask | (1 << c1))

        dfs_c(s, -1, -1, 1 << s, 0, 0)

    # 2. Exact cover of all 3n corners by simple circuits -> uncolored CDCs
    # Bit j denotes circuit j. Two circuits conflict exactly when they
    # use a common corner. For the pivot corner try each admissible circuit.
    by_corner = [0] * (3 * n)
    for j, (_, _, cm) in enumerate(circuits):
        while cm:
            bit = cm & -cm
            by_corner[bit.bit_length() - 1] |= 1 << j
            cm ^= bit

    conflict = []
    for _, _, cm in circuits:
        clashes = 0
        while cm:
            bit = cm & -cm
            clashes |= by_corner[bit.bit_length() - 1]
            cm ^= bit
        conflict.append(clashes)

    def exact_cover(missing, available, chosen):
        if not missing:
            yield chosen
            return
        pivots = missing
        choices = available
        count = choices.bit_count()
        while pivots:
            bit = pivots & -pivots
            options = available & by_corner[bit.bit_length() - 1]
            if not options:
                return
            if options.bit_count() < count:
                choices, count = options, options.bit_count()
                if count == 1:
                    break
            pivots ^= bit
        while choices:
            bit = choices & -choices
            j = bit.bit_length() - 1
            yield from exact_cover(missing ^ circuits[j][2], available & ~conflict[j], chosen + (j,))
            choices ^= bit

    # 3. Partition each uncolored CDC into <= 5 groups of pairwise vertex-disjoint circuits
    states = set()
    num_raw = 0
    for cdc in exact_cover((1 << (3 * n)) - 1, (1 << len(circuits)) - 1, ()):
        num_raw += 1
        k_len = len(cdc)
        groups_v = [0] * 5
        groups_e = [0] * 5

        def group_bt(pos, used_g):
            if pos == k_len:
                state = tuple(sorted(groups_e))
                assert state not in states  # supports recover their individual circuits
                states.add(state)
                return
            em, vm, _ = circuits[cdc[pos]]
            for g in range(used_g):
                if (groups_v[g] & vm) == 0:
                    groups_v[g] ^= vm
                    groups_e[g] ^= em
                    group_bt(pos + 1, used_g)
                    groups_v[g] ^= vm
                    groups_e[g] ^= em
            if used_g < 5:
                groups_v[used_g] = vm
                groups_e[used_g] = em
                group_bt(pos + 1, used_g + 1)
                groups_v[used_g] = 0
                groups_e[used_g] = 0

        group_bt(0, 0)

    return num_raw, sorted(states)


def kempe_graph_from_states(n, edges, states):
    """Build simple Kempe reconfiguration graph from sorted 5-tuple edge masks."""
    inc = [0] * n
    for ei, (u, v) in enumerate(edges):
        inc[u] |= 1 << ei
        inc[v] |= 1 << ei
    linked = [inc[u] | inc[v] for u, v in edges]

    state_set = set(states)
    adj_k = {s: set() for s in states}
    for s in states:
        for i in range(5):
            for j in range(i + 1, 5):
                diff = s[i] ^ s[j]
                rem = diff
                while rem:
                    comp = 0
                    frontier = rem & -rem
                    while frontier:
                        b = frontier & -frontier
                        rem ^= b
                        comp |= b
                        frontier = (frontier | linked[b.bit_length() - 1]) & rem
                    nxt = list(s)
                    nxt[i] ^= comp
                    nxt[j] ^= comp
                    t = tuple(sorted(nxt))
                    assert t in state_set
                    if t != s:
                        adj_k[s].add(t)
    # Verify symmetry
    for s, nbrs in adj_k.items():
        for t in nbrs:
            assert s in adj_k[t]
    num_edges = sum(len(v) for v in adj_k.values()) // 2

    # Connected components
    vis = set()
    comps = []
    for s in states:
        if s in vis:
            continue
        q = deque([s])
        vis.add(s)
        comp = []
        while q:
            u = q.popleft()
            comp.append(u)
            for v in adj_k[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        comps.append(comp)
    comps.sort(key=len, reverse=True)
    return adj_k, num_edges, comps


def state_surface_info(n, edges, s):
    """Return (face_lengths_tuple, orientable, chi, face_edge_masks_list)."""
    m = len(edges)
    cycles = []
    edge_cycles = [[] for _ in range(m)]
    for em in s:
        if em == 0:
            continue
        adj_c = [[] for _ in range(n)]
        for ei, (u, v) in enumerate(edges):
            if (em >> ei) & 1:
                adj_c[u].append((v, ei))
                adj_c[v].append((u, ei))
        vis = [False] * n
        for st in range(n):
            if not vis[st] and adj_c[st]:
                cyc = []
                cmask = 0
                curr, prev_e = st, -1
                while True:
                    vis[curr] = True
                    (v1, e1), (v2, e2) = adj_c[curr]
                    nxt, ei = (v1, e1) if e1 != prev_e else (v2, e2)
                    cyc.append((curr, nxt, ei))
                    cmask |= 1 << ei
                    prev_e, curr = ei, nxt
                    if curr == st:
                        break
                cid = len(cycles)
                cycles.append((len(cyc), cmask))
                for u, v, ei in cyc:
                    edge_cycles[ei].append((cid, 1 if (u, v) == edges[ei] else -1))
    F = len(cycles)
    chi = n - m + F
    c_adj = [[] for _ in range(F)]
    for ei in range(m):
        (c1, d1), (c2, d2) = edge_cycles[ei]
        req = -d1 * d2
        c_adj[c1].append((c2, req))
        c_adj[c2].append((c1, req))
    sign = [0] * F
    orientable = True
    for i in range(F):
        if sign[i] == 0:
            sign[i] = 1
            q = deque([i])
            while q:
                u = q.popleft()
                for v, req in c_adj[u]:
                    if sign[v] == 0:
                        sign[v] = sign[u] * req
                        q.append(v)
                    elif sign[v] != sign[u] * req:
                        orientable = False
    flens = tuple(sorted(L for L, _ in cycles))
    fmasks = [cm for _, cm in cycles]
    return flens, orientable, chi, fmasks


# ============================================================
# GROUP 1: Independent circuit enumeration + Q_3 regression test
# ============================================================
def verify_group1():
    print("[Group 1] Independent circuit-cover enumeration, frozen check & Q_3 regression...")
    p10_n, p10_e = build_petersen_std()
    t1_n, t1_e, _ = truncate_vertex(p10_n, p10_e, 0)
    t2_n, t2_e, _ = truncate_vertex(t1_n, t1_e, 5)
    benchmarks = [
        ("K_4", 4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)], 2, 2, 0, [1, 1]),
        ("Prism_3", 6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)], 4, 5, 1, [2, 1, 1, 1]),
        ("K_{3,3}", 6, [(i, 3 + j) for i in range(3) for j in range(3)], 8, 8, 0, [1] * 8),
        ("Cube Q_3", 8, [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4),(1,5),(2,6),(3,7)], 26, 35, 54, [35]),
        ("Petersen P_10", p10_n, p10_e, 52, 50, 60, [25, 25]),
        ("Trunc_0(P_10)", t1_n, t1_e, 104, 150, 230, [50, 50, 25, 25]),
        ("Trunc^2(P_10)", t2_n, t2_e, 208, 450, 856, [100, 100, 50, 50, 50, 50, 25, 25]),
    ]
    for name, n, edges, exp_raw, exp_5cdc, exp_ke, exp_sizes in benchmarks:
        raw, states = enum_5cdcs_via_circuits(n, edges)
        adj_k, ke, comps = kempe_graph_from_states(n, edges, states)
        sizes = [len(c) for c in comps]
        assert raw == exp_raw and len(states) == exp_5cdc and ke == exp_ke and sizes == exp_sizes, (
            f"{name}: raw={raw}, 5cdc={len(states)}, ke={ke}, sizes={sizes}"
        )
        # Check frozen iff all H_{ij} have <= 1 component
        inc = [0] * n
        for ei, (u, v) in enumerate(edges):
            inc[u] |= 1 << ei
            inc[v] |= 1 << ei
        linked = [inc[u] | inc[v] for u, v in edges]
        for s in states:
            max_comp = 0
            for i in range(5):
                for j in range(i + 1, 5):
                    rem = s[i] ^ s[j]
                    nc = 0
                    while rem:
                        nc += 1
                        frontier = rem & -rem
                        while frontier:
                            b = frontier & -frontier
                            rem ^= b
                            frontier = (frontier | linked[b.bit_length() - 1]) & rem
                    if nc > max_comp:
                        max_comp = nc
            assert (len(adj_k[s]) == 0) == (max_comp <= 1)
        if name == "K_{3,3}":
            assert sum(s.count(0) == 2 for s in states) == 2
        if name == "Cube Q_3":
            cube_edges, cube_graph = edges, adj_k
        if n >= 10:
            assert all(0 not in s for s in states)
        expected_cut = {4: None, 6: 3 if name == "Prism_3" else None,
                        8: 4, 10: 5, 12: 3, 14: 3}[n]
        assert cyclic_connectivity(graph(n, edges)) == expected_cut
        print(f"  {name}: raw={raw} N={len(states)} edges={ke} sizes={sizes}")

    # Regression test for the Cube Q_3 counterexample to the old Theorem 2.1(b) proof step
    eidx = {e: i for i, e in enumerate(cube_edges)}
    E1 = sum(1 << eidx[e] for e in [(0,1),(1,2),(2,3),(3,0)])
    E2 = sum(1 << eidx[e] for e in [(4,5),(5,6),(6,7),(7,4)])
    E3 = sum(1 << eidx[e] for e in [(0,4),(1,5),(2,6),(3,7),(0,1),(2,3),(4,5),(6,7)])
    E4 = sum(1 << eidx[e] for e in [(0,4),(1,5),(2,6),(3,7),(1,2),(3,0),(5,6),(7,4)])
    E5 = 0
    s_before = tuple(sorted([E1, E2, E3, E4, E5]))
    # Component C = E1 of H_{12} = E1 ^ E2 satisfies E1 ^ C == E5, yet changes the 5-CDC!
    C = E1
    assert (E1 ^ C) == E5
    s_after = tuple(sorted([E1 ^ C, E2 ^ C, E3, E4, E5]))
    assert s_before in cube_graph and s_after in cube_graph
    assert s_after in cube_graph[s_before]
    print("  PASSED: 7 independent circuit-cover benchmarks, frozen check & Q_3 regression verified.")


# ============================================================
# GROUP 2: Petersen P_10 joint distribution & S(P_10) U S(P_10) isomorphism
# ============================================================
def verify_group2():
    print("[Group 2] Petersen P_10 joint distribution, S(P_10) U S(P_10) bijection & S_5 action...")
    n, edges, pairs5, p2v = build_petersen_kg()
    e2i = {e: i for i, e in enumerate(edges)}
    raw, states = enum_5cdcs_via_circuits(n, edges)
    assert raw == 52 and len(states) == 50
    adj_k, ke, comps = kempe_graph_from_states(n, edges, states)
    assert ke == 60 and [len(c) for c in comps] == [25, 25]

    # Find the 12 pentagons and the 2 disjoint 6-pentagon RP^2 systems
    adj_g = [[] for _ in range(10)]
    for ei, (u, v) in enumerate(edges):
        adj_g[u].append((v, ei))
        adj_g[v].append((u, ei))
    pents = set()
    def find_c5(st, curr, depth, vm, em):
        if depth == 5:
            if curr == st:
                pents.add(em)
            return
        for nxt, ei in adj_g[curr]:
            if depth == 4:
                if nxt == st:
                    find_c5(st, nxt, 5, vm, em | (1 << ei))
            elif nxt > st and not ((vm >> nxt) & 1):
                find_c5(st, nxt, depth + 1, vm | (1 << nxt), em | (1 << ei))
    for st in range(10):
        find_c5(st, st, 0, 1 << st, 0)
    pents = sorted(pents)
    assert len(pents) == 12
    rp2 = []
    for comb in combinations(pents, 6):
        cnt = [0] * 15
        for pm in comb:
            for ei in range(15):
                if (pm >> ei) & 1:
                    cnt[ei] += 1
        if all(c == 2 for c in cnt):
            rp2.append(set(comb))
    assert len(rp2) == 2 and rp2[0].isdisjoint(rp2[1])
    assert all((a & b).bit_count() == 1 for system in rp2 for a, b in combinations(system, 2))
    assert all(0 not in s and len(set(s)) == 5 for s in states)
    assert len(states) * 120 == 6000
    assert len(list(isomorphisms(graph(n, edges), graph(n, edges)))) == 120

    # State-by-state JOINT verification & canonical bijection to S(P_10) in EACH component
    seen_basins = set()
    for comp in comps:
        comp_edges = sum(len(adj_k[s]) for s in comp) // 2
        assert comp_edges == 30
        joint = Counter()
        v_map = {}  # vertex v of P_10 -> torus state
        e_map = {}  # edge ei of P_10 -> Klein-bottle state
        state_ori = {}
        for s in comp:
            flens, ori, chi, fmasks = state_surface_info(n, edges, s)
            assert chi == 0 and len(flens) == 5
            in0 = sum(fm in rp2[0] for fm in fmasks)
            in1 = sum(fm in rp2[1] for fm in fmasks)
            assert (in0 > 0) ^ (in1 > 0)
            basin = 0 if in0 > 0 else 1
            joint[(flens, ori, basin, in0, in1)] += 1
            state_ori[s] = ori
            if ori:
                assert flens == (5, 5, 5, 6, 9)
                # Unique vertex missed by the 9-cycle
                c9 = next(fm for fm in fmasks if fm.bit_count() == 9)
                used_v = set()
                for ei, (u, v) in enumerate(edges):
                    if (c9 >> ei) & 1:
                        used_v.add(u)
                        used_v.add(v)
                missed = set(range(10)) - used_v
                assert len(missed) == 1
                mv = missed.pop()
                assert mv not in v_map
                v_map[mv] = s
            else:
                assert flens == (5, 5, 6, 6, 8)
                # Unique edge shared by the two pentagons
                p_list = [fm for fm in fmasks if fm.bit_count() == 5]
                assert len(p_list) == 2
                shared = p_list[0] & p_list[1]
                assert shared.bit_count() == 1
                sei = shared.bit_length() - 1
                assert sei not in e_map
                e_map[sei] = s

        # Verify joint counts and pure basin
        basins = {k[2] for k in joint}
        assert len(basins) == 1
        b = basins.pop()
        seen_basins.add(b)
        if b == 0:
            assert joint == {((5,5,5,6,9), True, 0, 3, 0): 10, ((5,5,6,6,8), False, 0, 2, 0): 15}
        else:
            assert joint == {((5,5,5,6,9), True, 1, 0, 3): 10, ((5,5,6,6,8), False, 1, 0, 2): 15}

        # Verify exact S(P_10) incidence isomorphism & orientability flip on every edge
        assert len(v_map) == 10 and len(e_map) == 15
        for v in range(10):
            inc_states = {e_map[ei] for _, ei in adj_g[v]}
            assert adj_k[v_map[v]] == inc_states
        for ei, (u, v) in enumerate(edges):
            assert adj_k[e_map[ei]] == {v_map[u], v_map[v]}
        for s in comp:
            for t in adj_k[s]:
                assert state_ori[s] != state_ori[t]
    assert seen_basins == {0, 1}

    # Verify Aut(P_10) = S_5 action: A_5 preserves components, S_5 \ A_5 swaps them
    c0 = set(comps[0])
    c1 = set(comps[1])
    s0 = next(iter(c0))
    for perm in permutations(range(5)):
        vmap = {u: p2v[tuple(sorted((perm[a], perm[b])))] for u, (a, b) in enumerate(pairs5)}
        em_perm = []
        for em in s0:
            nem = 0
            for ei, (u, v) in enumerate(edges):
                if (em >> ei) & 1:
                    nu, nv = sorted((vmap[u], vmap[v]))
                    nem |= 1 << e2i[(nu, nv)]
            em_perm.append(nem)
        img = tuple(sorted(em_perm))
        inv = sum(perm[i] > perm[j] for i in range(5) for j in range(i + 1, 5))
        assert img in (c0 if inv % 2 == 0 else c1)
    print("  PASSED: P_10 joint distribution, exact S(P_10) U S(P_10) isomorphism & S_5 parity verified.")


# ============================================================
# GROUP 3: Exact Vertex-Truncation Doubling verification
# ============================================================
def verify_group3():
    print("[Group 3] Exact Vertex-Truncation Doubling (projections, 1+2 fibres, Type II edges)...")
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(5), 2)]
    extensions = {(x, y, z) for x, y, z in product(pairs, repeat=3)
                  if x ^ z == 3 and x ^ y == 6 and y ^ z == 5}
    assert extensions == {(5, 3, 6), (10, 12, 9), (18, 20, 17)}
    n0, e0 = build_petersen_std()
    n1, e1, tri1 = truncate_vertex(n0, e0, 0)
    n2, e2, tri2 = truncate_vertex(n1, e1, 5)
    assert next(isomorphisms(graph(n1, e1), graph(*build_flower(3))), None) is not None

    def check_trunc_step(nb, eb, nu, eu, tri_idx, label):
        _, sb = enum_5cdcs_via_circuits(nb, eb)
        adj_b, _, comps_b = kempe_graph_from_states(nb, eb, sb)
        _, su = enum_5cdcs_via_circuits(nu, eu)
        adj_u, _, comps_u = kempe_graph_from_states(nu, eu, su)
        assert len(su) == 3 * len(sb) and len(comps_u) == 2 * len(comps_b)

        tri_mask = sum(1 << ei for ei in tri_idx)
        base_mask = (1 << len(eb)) - 1  # first len(eb) edges correspond 1-to-1 with eb!
        proj = {}
        stype = {}
        fibres = defaultdict(list)
        for s in su:
            p = tuple(sorted(em & base_mask for em in s))
            assert p in adj_b
            proj[s] = p
            t_colors = sum(1 for em in s if (em & tri_mask) != 0)
            assert t_colors in (3, 4)
            stype[s] = 1 if t_colors == 3 else 2
            fibres[p].append(s)

        # Fibre sizes: 1 Type I + 2 Type II over every base state; the 2 Type II lifts are adjacent!
        for p in sb:
            f = fibres[p]
            assert len(f) == 3
            f1 = [x for x in f if stype[x] == 1]
            f2 = [x for x in f if stype[x] == 2]
            assert len(f1) == 1 and len(f2) == 2
            assert f2[1] in adj_u[f2[0]]

        # Type purity, neighbour projections, and exact lifting of every base edge in both types
        for s in su:
            for t in adj_u[s]:
                assert stype[s] == stype[t]
                if proj[s] == proj[t]:
                    assert stype[s] == 2
                else:
                    assert proj[t] in adj_b[proj[s]]
        for p in sb:
            f1 = [x for x in fibres[p] if stype[x] == 1][0]
            f2 = [x for x in fibres[p] if stype[x] == 2]
            assert {proj[t] for t in adj_u[f1]} == adj_b[p]
            for x in f2:
                assert {proj[t] for t in adj_u[x] if proj[t] != p} == adj_b[p]

        # Exact size doubling per base component
        exp_sizes = sorted([len(c) for c in comps_b] + [2 * len(c) for c in comps_b], reverse=True)
        assert [len(c) for c in comps_u] == exp_sizes
        print(f"  Verified {label}: |CDC_5|={len(su)}, sizes={exp_sizes}")

    check_trunc_step(n0, e0, n1, e1, tri1, "Trunc_0(P_10) -> P_10")
    check_trunc_step(n1, e1, n2, e2, tri2, "Trunc_5(Trunc_0(P_10)) -> Trunc_0(P_10)")
    print("  PASSED: Exact Vertex-Truncation Doubling verified on both truncation steps.")


# ============================================================
# Graph checks shared by the four groups
# ============================================================
def graph(n, edges):
    """Check the labelled graph and return simple cubic adjacency sets."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(a) == 3 for a in adj)
    seen, queue = {0}, [0]
    for u in queue:
        for v in adj[u] - seen:
            seen.add(v)
            queue.append(v)
    assert len(seen) == n
    return adj


def girth(adj):
    # Remove each edge and take the length of a shortest replacement path + 1.
    best = None
    for s, ns in enumerate(adj):
        for t in ns:
            if s >= t:
                continue
            dist = {s: 0}
            queue = [s]
            for u in queue:
                for v in adj[u]:
                    if v in dist or (u == s and v == t):
                        continue
                    dist[v] = dist[u] + 1
                    queue.append(v)
            if t in dist:
                length = dist[t] + 1
                best = length if best is None else min(best, length)
    return best


def cyclic_connectivity(adj):
    """Test every unordered nontrivial cut. None means no cycle-separating cut."""
    n = len(adj)
    full = (1 << n) - 1
    neighbours = [sum(1 << v for v in a) for a in adj]

    def has_cycle(vertices):
        # A connected component contains a cycle iff |E| >= |V|.
        while vertices:
            frontier = vertices & -vertices
            vertices ^= frontier
            degrees = order = 0
            allowed = vertices | frontier
            while frontier:
                bit = frontier & -frontier
                frontier ^= bit
                nbs = neighbours[bit.bit_length() - 1] & allowed
                degrees += nbs.bit_count()
                order += 1
                new = nbs & vertices
                vertices ^= new
                frontier |= new
            if degrees >= 2 * order:
                return True
        return False

    # Keep the final vertex on the other shore. For each subset, remove
    # its lowest bit to reuse the boundary size of a smaller subset.
    cuts = [0] * (1 << (n - 1))
    best = None
    for shore in range(1, len(cuts)):
        bit = shore & -shore
        rest = shore ^ bit
        d = (neighbours[bit.bit_length() - 1] & rest).bit_count()
        size = cuts[shore] = cuts[rest] + 3 - 2 * d
        if best is None or size < best:
            if has_cycle(shore) and has_cycle(full ^ shore):
                best = size
    return best


def isomorphisms(source, target):
    """Enumerate bijections by extending a partial induced isomorphism."""
    n = len(source)
    assert len(target) == n
    mapping = {}

    def extend():
        if len(mapping) == n:
            yield tuple(mapping[i] for i in range(n))
            return
        u = max((i for i in range(n) if i not in mapping),
                key=lambda i: len(source[i] & mapping.keys()))
        used = set(mapping.values())
        required = {mapping[v] for v in source[u] if v in mapping}
        candidates = target[next(iter(required))] if required else range(n)
        for v in candidates:
            if v not in used and target[v] & used == required:
                mapping[u] = v
                yield from extend()
                del mapping[u]

    yield from extend()


def matching_profile(adj):
    """Count perfect matchings by the number of odd cycles in their complement."""
    def match(left, mate):
        if not left:
            yield mate
            return
        u = min(left)
        for v in adj[u] & left:
            yield from match(left - {u, v}, {**mate, u: v, v: u})

    counts = Counter()
    for mate in match(set(range(len(adj))), {}):
        unseen = set(range(len(adj)))
        odd = 0
        while unseen:
            queue = [unseen.pop()]
            for u in queue:
                for v in (adj[u] - {mate[u]}) & unseen:
                    queue.append(v)
                    unseen.remove(v)
            odd += len(queue) % 2
        counts[odd] += 1
    return counts


def check_blanusa_satellites(adj_k, comps):
    petersen = graph(*build_petersen_std())
    satellites = [c for c in comps if len(c) == 25]
    assert len(satellites) == 4
    for sat in satellites:
        deg3 = [s for s in sat if len(adj_k[s]) == 3]
        deg2 = [s for s in sat if len(adj_k[s]) == 2]
        assert len(deg3) == 10 and len(deg2) == 15
        v_id = {s: i for i, s in enumerate(deg3)}
        suppressed = []
        for s in deg2:
            u, v = adj_k[s]
            assert u in v_id and v in v_id
            suppressed.append((v_id[u], v_id[v]))
        # The graph constructor checks simplicity before the isomorphism test.
        assert next(isomorphisms(graph(10, suppressed), petersen), None) is not None
    print("  All four Blanusa 1 satellites are subdivided Petersen graphs.")


def check_flower_orbit(edges, aut, adj_k):
    frozen = {s for s, nbrs in adj_k.items() if not nbrs}
    assert len(frozen) == 4
    seed = min(frozen)
    edge_id = {frozenset(e): i for i, e in enumerate(edges)}
    orbit = set()
    for p in aut:
        perm = [edge_id[frozenset((p[u], p[v]))] for u, v in edges]
        assert sorted(perm) == list(range(len(edges)))
        image = tuple(sorted(sum(1 << j for i, j in enumerate(perm) if (mask >> i) & 1)
                             for mask in seed))
        orbit.add(image)
    assert orbit == frozen
    for s in frozen:
        lengths, orientable, chi, _ = state_surface_info(20, edges, s)
        assert lengths == (12,) * 5 and not orientable and chi == -5
        # Directly verify a single circuit for each of the ten differences.
        for x, y in combinations(s, 2):
            sub = defaultdict(set)
            for i, (u, v) in enumerate(edges):
                if ((x ^ y) >> i) & 1:
                    sub[u].add(v)
                    sub[v].add(u)
            assert sub and all(len(a) == 2 for a in sub.values())
            seen = {min(sub)}
            queue = list(seen)
            for u in queue:
                for v in sub[u] - seen:
                    seen.add(v)
                    queue.append(v)
            assert seen == set(sub)
    print(f"  J5: all {len(aut)} automorphisms on seed {seed} give exactly the four frozen states.")
    print("  Each has five 12-cycles, chi=-5, and ten connected symmetric differences.")


# ============================================================
# GROUP 4: Eight large graphs, including the six order-20 snarks
# ============================================================
def verify_group4():
    print("[Group 4] Circuit census, snark membership, satellites and J5 orbit...")
    # Positive control. Each perfect matching of K4 leaves an even cycle.
    assert matching_profile(graph(4, list(combinations(range(4), 2)))) == {0: 3}
    b1 = build_blanusa(1)
    b2 = build_blanusa(2)
    inputs = [
        ("B1", b1),
        ("B2", b2),
        ("J5", build_flower_j5()),
        ("S20_1", subdivide_and_join(*b1, (1, 2), (0, 12))),
        ("S20_2", subdivide_and_join(*b1, (0, 12), (1, 13))),
        ("S20_3", subdivide_and_join(*b2, (1, 2), (0, 12))),
        ("S20_4", subdivide_and_join(*b2, (0, 5), (1, 13))),
        ("S20_5", subdivide_and_join(*b2, (1, 6), (0, 12))),
    ]
    # Raw circuit covers, unordered states, simple edges, component sizes.
    expected = {
        "B1": (6966, 9476, 18654, [4688]*2 + [25]*4),
        "B2": (6389, 9314, 21689, [5346, 3964, 2, 2]),
        "J5": (45930, 44184, 112920, [22090]*2 + [1]*4),
        "S20_1": (26311, 35478, 89765, [17651, 17625, 34] + [29]*4 + [25]*2 + [2]),
        "S20_2": (22508, 36308, 103492, [18004]*2 + [50]*4 + [25]*4),
        "S20_3": (22806, 33432, 83124, [15950]*2 + [50]*8 + [29]*32 + [25]*8 + [2]*2),
        "S20_4": (25772, 35500, 94326, [19657, 15839, 2, 2]),
        "S20_5": (21032, 36778, 115589, [20300, 16476, 2]),
    }
    earlier = []
    matching_totals = (20, 19, 32, 27, 26, 26, 28, 27)
    for (name, (n, edges)), total in zip(inputs, matching_totals, strict=True):
        adj = graph(n, edges)
        assert n == (18 if name in ("B1", "B2") else 20)
        assert girth(adj) == 5
        cut = cyclic_connectivity(adj)
        assert cut == (5 if name == "J5" else 4)
        for other in earlier:
            if len(other) == n:
                assert next(isomorphisms(adj, other), None) is None
        earlier.append(adj)
        aut = list(isomorphisms(adj, adj))
        assert aut and len(set(aut)) == len(aut)
        if name in ("B1", "B2", "J5"):
            assert len(aut) == {"B1": 8, "B2": 4, "J5": 20}[name]
        # A Tait colouring exists exactly when one matching leaves only
        # even cycles, which could be coloured alternately with two colours.
        profile = matching_profile(adj)
        assert sum(profile.values()) == total and profile[0] == 0
        print(f"  {name}: girth=5 cut={cut} |Aut|={len(aut)} matchings={total} Tait=no")

        raw, states = enum_5cdcs_via_circuits(n, edges)
        assert all(0 not in s for s in states)
        adj_k, ke, comps = kempe_graph_from_states(n, edges, states)
        sizes = [len(c) for c in comps]
        assert (raw, len(states), ke, sizes) == expected[name], (name, raw, len(states), ke, sizes)
        assert sum(sizes) == len(states)
        assert sizes.count(1) == (4 if name == "J5" else 0)
        print(f"  {name}: raw={raw} N={len(states)} edges={ke} kappa={len(sizes)} sizes={sizes}")
        if name == "B1":
            check_blanusa_satellites(adj_k, comps)
        if name == "J5":
            check_flower_orbit(edges, aut, adj_k)
        del adj_k, states, comps
    print("  PASSED: Eight large graphs, including six pairwise non-isomorphic order-20 snarks.")


if __name__ == "__main__":
    verify_group1()
    verify_group2()
    verify_group3()
    verify_group4()
    print("\n[ALL 4 VERIFICATION GROUPS PASSED]")
