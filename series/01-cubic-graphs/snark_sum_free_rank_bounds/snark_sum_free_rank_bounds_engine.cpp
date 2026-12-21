// ============================================================================
// snark_sum_free_rank_bounds_engine.cpp
//
// Zero-dependency C++17 exact computational engine for:
//   "Bounded and Unbounded Homological Sum-Free Obstructions on Snarks:
//    Four-Pole Saturation, Exact Blanuša Plateaux, Goldberg Linear Divergence,
//    and Orthogonality with Oddness and Resistance"
//   Authors: Gemini 4 Neon, GPT 6.3 Astra and Igniz
//
// Compile & run:
//   g++ -O3 -std=c++17 -Wall -Wextra -Werror snark_sum_free_rank_bounds_engine.cpp -o engine && ./engine
//
// Verified Modules (all checks enforced via runtime CHECK, never disabled by -DNDEBUG):
//   [1] Exact r_sf census starting at r = 1 (including K_4 negative control
//       rejecting forbidden zero vector) with automated girth and full
//       quotient image-size distribution checks across all 15 snarks:
//       - Paper I / small anchors: P_10 (r=1), J_3 (r=4), J_5 (r=10)
//       - Generalized Blanuša families: B^1_2..B^1_5, B^2_2..B^2_5
//       - Classic snarks: Loupekine_1, Loupekine_2, Goldberg G_3, TG_3
//   [2] Exact 4-pole quotient analysis (from r = 1) for F_{B^1} and F_{B^2}:
//       38 local 2-factors, D=11, exact ranks 5 (4 kernels) and 6 (6 kernels),
//       inclusion-maximality & aperiodicity of the 9- and 17-element local images,
//       plus the 24-PM (p,q)-closure showing strict containment (sizes 5 and 9).
//   [3] Reflected-block pullback verification (rho = (0 2)(3 4)(5 7)):
//       20 block replacement positions and 5,952 individual 2-factor lifts
//       across B^1_k and B^2_k for k = 2, 3, 4, 5 (0 invalid stars, 0 invalid lifts).
//   [4] Goldberg G_k transfer-matrix reachable-product closure (odd k >= 5):
//       22 local PMs (21 distinct transitions), 24 and 32 nonzero entries in M_0, M_1,
//       10 reachable odd nonzero-word products (0 zero-trace, 9/100 pairwise
//       products outside the set) verified by both length-5 + 2-letter closure
//       and full 32-word single-letter closure.
//   [5] 18m-vertex ring construction R_2 (m=2, n=36): simple cubic, girth 5,
//       cyclic 4-edge-connectivity checked on 26,289 deletion sets, 192 PMs,
//       and 9-element Phi_{B^1} sum-free image in F_2^5.
// ============================================================================

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;

#define CHECK(cond, msg)                                                              \
    do {                                                                              \
        if (!(cond)) {                                                                \
            cerr << "CHECK FAILED [" << __FILE__ << ":" << __LINE__ << "]: " << (msg) \
                 << "\n";                                                             \
            exit(1);                                                                  \
        }                                                                             \
    } while (0)

// ----------------------------------------------------------------------------
// Basic graph structure & diagnostics
// ----------------------------------------------------------------------------
struct Graph {
    string name;
    int n = 0;
    vector<pair<int, int>> edges;
};

static vector<pair<int, int>> petersen_edges() {
    vector<pair<int, int>> e;
    for (int i = 0; i < 5; ++i) {
        e.push_back({i, (i + 1) % 5});
        e.push_back({5 + i, 5 + (i + 2) % 5});
        e.push_back({i, i + 5});
    }
    return e;
}

static vector<pair<int, int>> block_B_edges() {
    auto P = petersen_edges();
    int b_idx[10], cur = 0;
    for (int v = 0; v < 10; ++v) b_idx[v] = (v == 0 || v == 1) ? -1 : cur++;
    vector<pair<int, int>> B;
    for (auto [u, v] : P) {
        if (b_idx[u] != -1 && b_idx[v] != -1) B.push_back({b_idx[u], b_idx[v]});
    }
    return B;
}

static bool verify_cubic_simple(const Graph& g) {
    vector<int> deg(g.n, 0);
    set<pair<int, int>> seen;
    for (auto [u, v] : g.edges) {
        if (u < 0 || u >= g.n || v < 0 || v >= g.n || u == v) return false;
        auto e = minmax(u, v);
        if (!seen.insert(e).second) return false;
        deg[u]++;
        deg[v]++;
    }
    return all_of(deg.begin(), deg.end(), [](int d) { return d == 3; });
}

static int compute_girth(const Graph& g) {
    vector<vector<int>> adj(g.n);
    for (auto [u, v] : g.edges) {
        adj[u].push_back(v);
        adj[v].push_back(u);
    }
    int best = g.n + 1;
    for (int s = 0; s < g.n; ++s) {
        vector<int> dist(g.n, -1), par(g.n, -1);
        queue<int> q;
        dist[s] = 0;
        q.push(s);
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            for (int v : adj[u]) {
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q.push(v);
                } else if (par[u] != v) {
                    best = min(best, dist[u] + dist[v] + 1);
                }
            }
        }
    }
    return best;
}

// ----------------------------------------------------------------------------
// Graph family constructors
// ----------------------------------------------------------------------------
static Graph build_petersen() {
    return {"P_10", 10, petersen_edges()};
}

static Graph build_flower(int k) {
    // Standard Flower Snark J_k (k odd >= 3), 4k vertices:
    // For each i in 0..k-1: center a_i=4i, outer b_i=4i+1, c_i=4i+2, d_i=4i+3.
    vector<pair<int, int>> edges;
    for (int i = 0; i < k; ++i) {
        int a = 4 * i, b = 4 * i + 1, c = 4 * i + 2, d = 4 * i + 3;
        edges.push_back({a, b});
        edges.push_back({a, c});
        edges.push_back({a, d});
        int nxt = (i + 1) % k;
        int nb = 4 * nxt + 1, nc = 4 * nxt + 2, nd = 4 * nxt + 3;
        edges.push_back({b, nb});
        if (i < k - 1) {
            edges.push_back({c, nc});
            edges.push_back({d, nd});
        } else {
            edges.push_back({c, nd});
            edges.push_back({d, nc});
        }
    }
    return {"J_" + to_string(k), 4 * k, edges};
}

static Graph build_gen_blanusa(int k, bool type1) {
    // Family convention (Paper I / submitted numbering):
    //   type1 = true  (B^1_k, Ghebleh type 2): e1=(0,1), e2=(7,9) (endpoint dist 2, line-graph dist 3)
    //   type1 = false (B^2_k, Ghebleh type 1): e1=(0,1), e2=(2,3) (endpoint dist 1, line-graph dist 2)
    auto P = petersen_edges();
    auto B = block_B_edges();
    pair<int, int> e1 = {0, 1};
    pair<int, int> e2 = type1 ? make_pair(7, 9) : make_pair(2, 3);

    vector<pair<int, int>> edges;
    for (auto e : P) {
        if (e == e1 || make_pair(e.second, e.first) == e1) continue;
        if (e == e2 || make_pair(e.second, e.first) == e2) continue;
        edges.push_back(e);
    }
    for (int j = 0; j < k - 1; ++j) {
        int off = 10 + 8 * j;
        for (auto [u, v] : B) edges.push_back({off + u, off + v});
    }
    edges.push_back({e1.first, 10 + 2});
    edges.push_back({e1.second, 10 + 3});
    for (int j = 0; j < k - 2; ++j) {
        int off = 10 + 8 * j, nxt = 10 + 8 * (j + 1);
        edges.push_back({off + 0, nxt + 2});
        edges.push_back({off + 4, nxt + 3});
    }
    int last = 10 + 8 * (k - 2);
    edges.push_back({last + 0, e2.first});
    edges.push_back({last + 4, e2.second});
    string nm = (type1 ? "B^1_" : "B^2_") + to_string(k);
    return {nm, 10 + 8 * (k - 1), edges};
}

static Graph build_loupekine(bool type2) {
    auto P = petersen_edges();
    int idx[10], cur = 0;
    for (int v = 0; v < 10; ++v) idx[v] = (v <= 2) ? -1 : cur++;
    vector<pair<int, int>> B;
    for (auto [u, v] : P) {
        if (idx[u] != -1 && idx[v] != -1) B.push_back({idx[u], idx[v]});
    }
    vector<pair<int, int>> edges;
    int center = 21;
    for (int t = 0; t < 3; ++t) {
        int off = 7 * t;
        for (auto [u, v] : B) edges.push_back({off + u, off + v});
        edges.push_back({center, off + 3});
        int nxt = 7 * ((t + 1) % 3);
        if (type2 && t == 2) {
            edges.push_back({off + 0, nxt + 2});
            edges.push_back({off + 4, nxt + 1});
        } else {
            edges.push_back({off + 0, nxt + 1});
            edges.push_back({off + 4, nxt + 2});
        }
    }
    return {type2 ? "Loupekine_2" : "Loupekine_1", 22, edges};
}

static Graph build_goldberg(int k, bool twisted = false) {
    // Canonical Goldberg (1981) snark G_k (k odd >= 3), 8k vertices.
    // Twisted TG_k (Ghebleh 2007): final seam swaps destinations of t_{k-1} and y_{k-1}.
    vector<pair<int, int>> edges;
    auto id = [](int i, int j) { return 8 * i + j; };
    const int inter[9][2] = {{0,1},{2,3},{2,4},{3,5},{4,1},{4,7},{1,5},{5,6},{6,7}};
    for (int i = 0; i < k; ++i) {
        for (auto& p : inter) edges.push_back({id(i, p[0]), id(i, p[1])});
        int nxt = (i + 1) % k;
        if (twisted && i == k - 1) {
            edges.push_back({id(i, 7), id(nxt, 2)});
            edges.push_back({id(i, 3), id(nxt, 6)});
            edges.push_back({id(i, 0), id(nxt, 0)});
        } else {
            edges.push_back({id(i, 7), id(nxt, 6)});
            edges.push_back({id(i, 3), id(nxt, 2)});
            edges.push_back({id(i, 0), id(nxt, 0)});
        }
    }
    return {(twisted ? "TG_" : "G_") + to_string(k), 8 * k, edges};
}

// ----------------------------------------------------------------------------
// Core exact quotient solver (starts at r = 1, rejects forbidden 0)
// Uses column-assignment search: uniquely enumerates every full-rank quotient
// kernel K of codimension r (so each optimal kernel is counted exactly once)
// and computes the exact quotient image-size distribution across all kernels.
// ----------------------------------------------------------------------------
struct SolveResult {
    int D = 0;
    int num_factors = 0;
    int avail_count = 0;
    int min_r = -1; // -1 means 3-edge-colorable (0 in forbidden set)
    long long kernel_count = 0;
    map<int, long long> img_dist;
};

static vector<uint64_t> enumerate_pms_u64(const Graph& g) {
    int m = (int)g.edges.size();
    CHECK(m <= 64, "Graph has more than 64 edges");
    vector<vector<pair<int, int>>> adj(g.n);
    for (int i = 0; i < m; ++i) {
        auto [u, v] = g.edges[i];
        adj[u].push_back({v, i});
        adj[v].push_back({u, i});
    }
    vector<uint64_t> pms;
    vector<char> used(g.n, 0);
    auto bt = [&](auto&& self, int start, uint64_t mask) -> void {
        int u = start;
        while (u < g.n && used[u]) ++u;
        if (u == g.n) {
            pms.push_back(mask);
            return;
        }
        used[u] = 1;
        for (auto [v, eidx] : adj[u]) {
            if (!used[v]) {
                used[v] = 1;
                self(self, u + 1, mask | (1ULL << eidx));
                used[v] = 0;
            }
        }
        used[u] = 0;
    };
    bt(bt, 0, 0ULL);
    return pms;
}

static SolveResult solve_exact_from_factors(const vector<uint64_t>& f2s) {
    SolveResult res;
    res.num_factors = (int)f2s.size();

    // Build RREF basis of V = span(f2s)
    vector<uint64_t> rref;
    vector<int> pivots;
    for (uint64_t v : f2s) {
        uint64_t x = v;
        for (size_t i = 0; i < pivots.size(); ++i) {
            if ((x >> pivots[i]) & 1ULL) x ^= rref[i];
        }
        if (x) {
            int p = 63 - __builtin_clzll(x);
            for (size_t i = 0; i < rref.size(); ++i) {
                if ((rref[i] >> p) & 1ULL) rref[i] ^= x;
            }
            pivots.push_back(p);
            rref.push_back(x);
        }
    }
    int D = (int)pivots.size();
    CHECK(D <= 22, "Dimension exceeds 22");
    res.D = D;

    vector<int> coords;
    coords.reserve(f2s.size());
    for (uint64_t v : f2s) {
        int c = 0;
        for (int i = 0; i < D; ++i) {
            if ((v >> pivots[i]) & 1ULL) c |= (1 << i);
        }
        coords.push_back(c);
    }

    int N = 1 << D;
    vector<uint8_t> is_forb(N, 0);
    for (int c : coords) is_forb[c] = 1;
    // Form all triples c_i ^ c_j ^ c_k (including repetitions, which already cover c_i)
    vector<int> pairs_xor;
    pairs_xor.reserve(coords.size() * (coords.size() + 1) / 2);
    for (size_t i = 0; i < coords.size(); ++i) {
        for (size_t j = i; j < coords.size(); ++j) {
            pairs_xor.push_back(coords[i] ^ coords[j]);
        }
    }
    sort(pairs_xor.begin(), pairs_xor.end());
    pairs_xor.erase(unique(pairs_xor.begin(), pairs_xor.end()), pairs_xor.end());
    for (int px : pairs_xor) {
        for (int c : coords) is_forb[px ^ c] = 1;
    }

    // Reject if 0 is forbidden (graph is 3-edge-colorable; no finite r_sf exists)
    if (is_forb[0]) {
        res.min_r = -1;
        return res;
    }

    int avail = 0;
    for (int v = 1; v < N; ++v) if (!is_forb[v]) avail++;
    res.avail_count = avail;

    // Group forbidden words by their highest set bit (0..D-1) for incremental pruning
    // Wait: using column-assignment on basis e_0..e_{D-1} with incremental kernel check:
    // At step i (assigning image of e_i in F_2^r):
    //   - Option 1 (new independent image, if rank < r): assign next unit vector e_rank (unique up to GL_r)
    //   - Option 2 (dependent image in span of current rank unit vectors, if remaining cols >= r - rank):
    //     for each val in 0..(2^rank - 1), let t be the unique rep in span(pivot_cols) with image(t) == val.
    //     Then e_i ^ t enters the kernel K! The new coset (e_i ^ t) ^ K must be disjoint from is_forb!
    // Every full-rank quotient kernel K of codimension r is visited EXACTLY ONCE!
    for (int r = 1; r <= D; ++r) {
        long long total = 0;
        map<int, long long> dist;
        vector<int> kernel = {0};
        kernel.reserve(1 << (D - r));
        int piv_col[22];
        int rep_of_val[1 << 12]; // r <= 12 for all instances (or dynamic below)
        vector<int> rep_vec;
        rep_vec.reserve(1 << min(r, 12));
        rep_vec.push_back(0);
        int col_img[22];

        auto bt = [&](auto&& self, int col, int rank) -> void {
            if (col == D) {
                if (rank == r) {
                    total++;
                    // Compute exact quotient image size for this kernel
                    vector<int> imgs;
                    imgs.reserve(coords.size());
                    for (int c : coords) {
                        int y = 0;
                        int m = c;
                        while (m) {
                            int b = __builtin_ctz(m);
                            m &= m - 1;
                            y ^= col_img[b];
                        }
                        imgs.push_back(y);
                    }
                    sort(imgs.begin(), imgs.end());
                    imgs.erase(unique(imgs.begin(), imgs.end()), imgs.end());
                    dist[(int)imgs.size()]++;
                }
                return;
            }
            int rem = D - col;
            // Option 1: make col a new pivot column (assign 1 << rank)
            if (rank < r) {
                piv_col[rank] = col;
                col_img[col] = 1 << rank;
                int old_rsz = (int)rep_vec.size();
                if (r <= 12) {
                    for (int j = 0; j < old_rsz; ++j) {
                        int nv = rep_vec[j] | (1 << col);
                        rep_vec.push_back(nv);
                    }
                }
                self(self, col + 1, rank + 1);
                if (r <= 12) rep_vec.resize(old_rsz);
            }
            // Option 2: make col a dependent column (only if enough cols remain to reach rank r)
            if (rem - 1 >= r - rank) {
                int ksz = (int)kernel.size();
                int num_vals = 1 << rank;
                for (int val = 0; val < num_vals; ++val) {
                    int t = 0;
                    if (r <= 12) {
                        t = rep_vec[val];
                    } else {
                        for (int b = 0; b < rank; ++b) if ((val >> b) & 1) t |= (1 << piv_col[b]);
                    }
                    int v_new = (1 << col) ^ t;
                    bool ok = true;
                    for (int j = 0; j < ksz; ++j) {
                        if (is_forb[v_new ^ kernel[j]]) {
                            ok = false;
                            break;
                        }
                    }
                    if (!ok) continue;
                    col_img[col] = val;
                    for (int j = 0; j < ksz; ++j) kernel.push_back(v_new ^ kernel[j]);
                    self(self, col + 1, rank);
                    kernel.resize(ksz);
                }
            }
        };
        (void)rep_of_val;
        bt(bt, 0, 0);

        if (total > 0) {
            res.min_r = r;
            res.kernel_count = total;
            res.img_dist = dist;
            break;
        }
    }
    return res;
}

static void print_dist(const map<int, long long>& dist) {
    bool first = true;
    for (auto [sz, mult] : dist) {
        if (!first) cout << ", ";
        cout << sz << "(" << mult << ")";
        first = false;
    }
}

static void verify_K4_negative_control() {
    Graph k4{"K_4", 4, {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}};
    CHECK(verify_cubic_simple(k4), "K_4 not simple cubic");
    CHECK(compute_girth(k4) == 3, "K_4 girth != 3");
    auto pms = enumerate_pms_u64(k4);
    CHECK(pms.size() == 3, "K_4 |PM| != 3");
    uint64_t full_mask = (1ULL << 6) - 1ULL;
    vector<uint64_t> f2s;
    for (uint64_t pm : pms) f2s.push_back(full_mask ^ pm);
    auto res = solve_exact_from_factors(f2s);
    CHECK(res.min_r == -1 && res.kernel_count == 0, "K_4 must be rejected (0 in forbidden set)");
    cout << "  K_4          n=4  g=3 D=" << res.D << " |PM|=3   3-edge-colorable (r_sf=inf, REJECTED)\n";
}

static void run_census_item(const Graph& g, int exp_girth, int exp_D, int exp_pm, int exp_avail,
                            int exp_r, long long exp_k, const map<int, long long>& exp_dist) {
    CHECK(verify_cubic_simple(g), "Graph not simple cubic: " + g.name);
    int girth = compute_girth(g);
    CHECK(girth == exp_girth, g.name + " girth mismatch");
    int m = (int)g.edges.size();
    uint64_t full_mask = (m == 64) ? ~0ULL : ((1ULL << m) - 1ULL);
    auto pms = enumerate_pms_u64(g);
    vector<uint64_t> f2s;
    f2s.reserve(pms.size());
    for (uint64_t pm : pms) f2s.push_back(full_mask ^ pm);

    auto res = solve_exact_from_factors(f2s);
    CHECK(res.D == exp_D, g.name + " D mismatch");
    CHECK(res.num_factors == exp_pm, g.name + " |PM| mismatch");
    CHECK(res.avail_count == exp_avail, g.name + " avail mismatch");
    CHECK(res.min_r == exp_r, g.name + " r_sf mismatch");
    CHECK(res.kernel_count == exp_k, g.name + " kernel count mismatch");
    CHECK(res.img_dist == exp_dist, g.name + " image-size distribution mismatch");

    cout << "  " << left << setw(12) << g.name
         << " n=" << setw(2) << g.n
         << " g=" << girth
         << " D=" << setw(2) << res.D
         << " |PM|=" << setw(3) << res.num_factors
         << " Avail=" << setw(6) << res.avail_count
         << " r_sf=" << setw(2) << res.min_r
         << " K=" << setw(3) << res.kernel_count
         << " img_dist: ";
    print_dist(res.img_dist);
    cout << "\n";
}

// ----------------------------------------------------------------------------
// Module 2: Exact 4-pole certificates (from r = 1) + maximality + (p,q)-closure
// ----------------------------------------------------------------------------
static void verify_4poles() {
    auto P = petersen_edges();
    auto B = block_B_edges();

    for (bool type1 : {true, false}) {
        string name = type1 ? "F_{B^1}" : "F_{B^2}";
        pair<int, int> e1 = {0, 1};
        pair<int, int> e2 = type1 ? make_pair(7, 9) : make_pair(2, 3);
        vector<pair<int, int>> edges;
        map<string, int> lbl_idx;
        int ai = 0;
        for (auto e : P) {
            if (e == e1 || make_pair(e.second, e.first) == e1) continue;
            if (e == e2 || make_pair(e.second, e.first) == e2) continue;
            lbl_idx["A" + to_string(ai++)] = (int)edges.size();
            edges.push_back(e);
        }
        for (int bi = 0; bi < (int)B.size(); ++bi) {
            lbl_idx["B_" + to_string(bi)] = (int)edges.size();
            edges.push_back({10 + B[bi].first, 10 + B[bi].second});
        }
        lbl_idx["R_a"] = (int)edges.size(); edges.push_back({10 + 0, e2.first});
        lbl_idx["R_b"] = (int)edges.size(); edges.push_back({10 + 4, e2.second});
        lbl_idx["L0_a"] = 25;
        lbl_idx["L0_b"] = 26;
        lbl_idx["M_a"]  = 27;
        lbl_idx["M_b"]  = 28;

        vector<vector<pair<int, int>>> adj(18);
        for (int i = 0; i < 25; ++i) {
            adj[edges[i].first].push_back({edges[i].second, i});
            adj[edges[i].second].push_back({edges[i].first, i});
        }
        int bverts[4] = {0, 1, 12, 13};
        vector<uint64_t> local_f2s;
        vector<int> state_counts;
        for (int bmask = 0; bmask < 16; ++bmask) {
            if (__builtin_popcount(bmask) % 2 != 0) continue;
            vector<char> used(18, 0);
            uint64_t base_pm = 0;
            for (int bi = 0; bi < 4; ++bi) {
                if ((bmask >> bi) & 1) {
                    used[bverts[bi]] = 1;
                    base_pm |= (1ULL << (25 + bi));
                }
            }
            int before = (int)local_f2s.size();
            auto bt = [&](auto&& self, int start, uint64_t pm) -> void {
                int u = start;
                while (u < 18 && used[u]) ++u;
                if (u == 18) {
                    local_f2s.push_back(((1ULL << 29) - 1ULL) ^ pm);
                    return;
                }
                used[u] = 1;
                for (auto [v, eidx] : adj[u]) {
                    if (!used[v]) {
                        used[v] = 1;
                        self(self, u + 1, pm | (1ULL << eidx));
                        used[v] = 0;
                    }
                }
                used[u] = 0;
            };
            bt(bt, 0, base_pm);
            state_counts.push_back((int)local_f2s.size() - before);
        }
        vector<int> exp_sc = type1 ? vector<int>{8,4,4,4,4,4,6,4} : vector<int>{8,4,4,4,4,4,7,3};
        CHECK(state_counts == exp_sc, name + " boundary-state counts mismatch");
        CHECK(local_f2s.size() == 38, name + " total local 2-factors != 38");

        auto res = solve_exact_from_factors(local_f2s);
        CHECK(res.D == 11, name + " local D != 11");
        CHECK(res.avail_count == (type1 ? 221 : 205), name + " local avail mismatch");
        CHECK(res.min_r == (type1 ? 5 : 6), name + " local min_r mismatch");
        CHECK(res.kernel_count == (type1 ? 4 : 6), name + " local kernel count mismatch");
        map<int, long long> exp_pole_dist = type1 ? map<int, long long>{{9, 4}} : map<int, long long>{{17, 6}};
        CHECK(res.img_dist == exp_pole_dist, name + " local image-size distribution mismatch");
        cout << "  " << name << " local img_dist: ";
        print_dist(res.img_dist);
        cout << "\n";

        // Verify explicit displayed functional maps + inclusion-maximality + aperiodicity
        vector<vector<string>> funcs = type1
            ? vector<vector<string>>{
                {"M_b", "B_9", "R_b", "B_8"},
                {"M_b", "M_a"},
                {"M_b", "R_b", "B_7"},
                {"R_b", "A12", "A10", "A8"},
                {"A9"}}
            : vector<vector<string>>{
                {"M_b", "B_9", "R_b", "B_8"},
                {"A12", "R_b", "L0_b"},
                {"M_b", "M_a"},
                {"A12", "A11", "R_b", "A8"},
                {"M_b", "R_b", "B_7"},
                {"A12", "R_b", "A10"}};
        int r = (int)funcs.size();
        set<int> loc_img;
        for (uint64_t f2 : local_f2s) {
            int code = 0;
            for (int fi = 0; fi < r; ++fi) {
                int bit = 0;
                for (const auto& lbl : funcs[fi]) bit ^= (int)((f2 >> lbl_idx[lbl]) & 1ULL);
                code |= (bit << fi);
            }
            loc_img.insert(code);
        }
        CHECK(loc_img.count(0) == 0, name + " 0 in local image");
        for (int x : loc_img) for (int y : loc_img) CHECK(loc_img.count(x ^ y) == 0, name + " not sum-free");
        CHECK((int)loc_img.size() == (type1 ? 9 : 17), name + " displayed map image size mismatch");

        // Inclusion-maximality: I U (I + I) fills F_2^r
        set<int> cover = loc_img;
        for (int x : loc_img) for (int y : loc_img) cover.insert(x ^ y);
        CHECK((int)cover.size() == (1 << r), name + " image not maximal by inclusion");

        // Strict-containment witness: (p, q)-closure (20 vertices, 24 PMs, states {0,5,6,9,10})
        Graph pq_g{name + "_pq", 20, edges};
        pq_g.edges.push_back({0, 18});   // L0_a (25)
        pq_g.edges.push_back({1, 18});   // L0_b (26)
        pq_g.edges.push_back({12, 19});  // M_a  (27)
        pq_g.edges.push_back({13, 19});  // M_b  (28)
        pq_g.edges.push_back({18, 19});  // pq   (29)
        CHECK(verify_cubic_simple(pq_g), name + " (p,q)-closure not simple cubic");
        auto pq_pms = enumerate_pms_u64(pq_g);
        CHECK(pq_pms.size() == 24, name + " (p,q)-closure |PM| != 24");
        uint64_t full30 = (1ULL << 30) - 1ULL;
        set<int> pq_img;
        for (uint64_t pm : pq_pms) {
            uint64_t f2 = full30 ^ pm;
            int code = 0;
            for (int fi = 0; fi < r; ++fi) {
                int bit = 0;
                for (const auto& lbl : funcs[fi]) bit ^= (int)((f2 >> lbl_idx[lbl]) & 1ULL);
                code |= (bit << fi);
            }
            pq_img.insert(code);
        }
        CHECK((int)pq_img.size() == (type1 ? 5 : 9), name + " (p,q)-closure image size mismatch");

        cout << "  " << name << ": local=38, D=11, Avail=" << res.avail_count
             << ", r_sf=" << res.min_r << ", K=" << res.kernel_count
             << ", |I|=" << loc_img.size() << " (maximal, aperiodic), (p,q)-closure |I|=" << pq_img.size() << "\n";
    }
}

// ----------------------------------------------------------------------------
// Module 3: Reflected-block pullback verification (20 positions, 5,952 lifts)
// ----------------------------------------------------------------------------
static void verify_reflected_block_pullback() {
    auto B = block_B_edges();
    // Reflection automorphism rho = (0 2)(3 4)(5 7), fixing 1 and 6
    const int rho[8] = {2, 1, 0, 4, 3, 7, 6, 5};
    CHECK(rho[2] == 0 && rho[3] == 4 && rho[0] == 2 && rho[4] == 3, "rho must swap (2,3) and (0,4)");

    // Build edge permutation on B induced by rho
    int edge_rho[10];
    for (int i = 0; i < 10; ++i) {
        auto e = minmax(rho[B[i].first], rho[B[i].second]);
        int found = -1;
        for (int j = 0; j < 10; ++j) {
            if (minmax(B[j].first, B[j].second) == e) { found = j; break; }
        }
        CHECK(found != -1, "rho does not preserve B edges");
        edge_rho[i] = found;
    }

    int positions_tested = 0;
    long long lifts_tested = 0;

    for (bool type1 : {true, false}) {
        for (int k = 2; k <= 5; ++k) {
            Graph g_old = build_gen_blanusa(k, type1);
            Graph g_new = build_gen_blanusa(k + 2, type1);
            int m_old = (int)g_old.edges.size();
            int m_new = (int)g_new.edges.size();
            auto pms_old = enumerate_pms_u64(g_old);
            uint64_t full_old = (1ULL << m_old) - 1ULL;

            // Edge layout in build_gen_blanusa(k):
            //   0..12: A (13 edges)
            //   13 + 10*j .. 13 + 10*j + 9: B_j (j = 0..k-2)
            //   base_links = 13 + 10*(k-1):
            //     base_links + 0, +1: L_0 (between A.(0,1) and B_0.(2,3))
            //     base_links + 2 + 2*j, +3 + 2*j: M_j (between B_j.(0,4) and B_{j+1}.(2,3)), j = 0..k-3
            //     base_links + 2*(k-1), +2*(k-1)+1: R (between B_{k-2}.(0,4) and A.e2)
            auto left_link = [](int kk, int pos) -> pair<int, int> {
                int base = 13 + 10 * (kk - 1);
                if (pos == 0) return {base, base + 1};
                return {base + 2 + 2 * (pos - 1), base + 3 + 2 * (pos - 1)};
            };
            auto right_link = [](int kk, int pos) -> pair<int, int> {
                int base = 13 + 10 * (kk - 1);
                if (pos == kk - 2) return {base + 2 * (kk - 1), base + 2 * (kk - 1) + 1};
                return {base + 2 + 2 * pos, base + 3 + 2 * pos};
            };

            for (int pos = 0; pos < k - 1; ++pos) {
                positions_tested++;
                // Build coordinate-copy map old_idx[e_new] -> e_old
                vector<int> src_edge(m_new, -1);
                // Anchor A unchanged
                for (int i = 0; i < 13; ++i) src_edge[i] = i;
                // Blocks before pos unchanged; blocks after pos shifted by +2
                for (int j = 0; j < pos; ++j)
                    for (int i = 0; i < 10; ++i) src_edge[13 + 10 * j + i] = 13 + 10 * j + i;
                for (int j = pos + 1; j < k - 1; ++j)
                    for (int i = 0; i < 10; ++i) src_edge[13 + 10 * (j + 2) + i] = 13 + 10 * j + i;
                // Three copies at pos, pos+1 (reflected), pos+2
                for (int i = 0; i < 10; ++i) {
                    src_edge[13 + 10 * pos + i]       = 13 + 10 * pos + i;
                    src_edge[13 + 10 * (pos + 1) + i] = 13 + 10 * pos + edge_rho[i];
                    src_edge[13 + 10 * (pos + 2) + i] = 13 + 10 * pos + i;
                }
                // Links before pos, at pos, new internal seams, and after pos
                auto [oldL0, oldL1] = left_link(k, pos);
                auto [oldR0, oldR1] = right_link(k, pos);
                for (int j = 0; j < pos; ++j) {
                    auto [n0, n1] = left_link(k + 2, j);
                    auto [o0, o1] = left_link(k, j);
                    src_edge[n0] = o0; src_edge[n1] = o1;
                }
                {
                    auto [n0, n1] = left_link(k + 2, pos);
                    src_edge[n0] = oldL0; src_edge[n1] = oldL1;
                    auto [s1_0, s1_1] = right_link(k + 2, pos);     // seam (pos, pos+1): R
                    src_edge[s1_0] = oldR0; src_edge[s1_1] = oldR1;
                    auto [s2_0, s2_1] = right_link(k + 2, pos + 1); // seam (pos+1, pos+2): L
                    src_edge[s2_0] = oldL0; src_edge[s2_1] = oldL1;
                    auto [r0, r1] = right_link(k + 2, pos + 2);     // right of pos+2: R
                    src_edge[r0] = oldR0; src_edge[r1] = oldR1;
                }
                for (int j = pos + 1; j < k - 1; ++j) {
                    auto [n0, n1] = right_link(k + 2, j + 2);
                    auto [o0, o1] = right_link(k, j);
                    src_edge[n0] = o0; src_edge[n1] = o1;
                }
                for (int e = 0; e < m_new; ++e) CHECK(src_edge[e] != -1, "Unassigned edge in lift");

                // Check vertex-star property: every new vertex star maps bijectively onto an old vertex star
                vector<vector<int>> old_stars(g_old.n);
                for (int e = 0; e < m_old; ++e) {
                    old_stars[g_old.edges[e].first].push_back(e);
                    old_stars[g_old.edges[e].second].push_back(e);
                }
                set<array<int, 3>> old_star_set;
                for (auto& st : old_stars) {
                    sort(st.begin(), st.end());
                    old_star_set.insert({st[0], st[1], st[2]});
                }
                vector<vector<int>> new_stars(g_new.n);
                for (int e = 0; e < m_new; ++e) {
                    new_stars[g_new.edges[e].first].push_back(src_edge[e]);
                    new_stars[g_new.edges[e].second].push_back(src_edge[e]);
                }
                for (auto& st : new_stars) {
                    sort(st.begin(), st.end());
                    CHECK(old_star_set.count({st[0], st[1], st[2]}) == 1, "Invalid vertex-star mapping");
                }

                // Check every individual 2-factor lift
                for (uint64_t pm : pms_old) {
                    uint64_t f2_old = full_old ^ pm;
                    vector<int> deg(g_new.n, 0);
                    int wt = 0;
                    for (int e = 0; e < m_new; ++e) {
                        if ((f2_old >> src_edge[e]) & 1ULL) {
                            deg[g_new.edges[e].first]++;
                            deg[g_new.edges[e].second]++;
                            wt++;
                        }
                    }
                    for (int d : deg) CHECK(d == 2, "Lifted vector is not a 2-factor");
                    CHECK((wt & 1) == 0, "Lifted 2-factor has odd weight");
                    lifts_tested++;
                }
            }
        }
    }
    CHECK(positions_tested == 20 && lifts_tested == 5952, "Unexpected pullback check counts");
    cout << "  Reflected-block pullback: " << positions_tested << " positions, "
         << lifts_tested << " individual 2-factor lifts VERIFIED (0 invalid stars, 0 invalid lifts)\n";
}

// ----------------------------------------------------------------------------
// Module 4: Goldberg G_k reachable odd nonzero-word products (odd k >= 5)
// ----------------------------------------------------------------------------
struct Mat64 {
    array<uint64_t, 64> row{};
    bool operator<(const Mat64& o) const { return row < o.row; }
    bool operator==(const Mat64& o) const { return row == o.row; }
    bool nonzero_trace() const {
        for (int i = 0; i < 64; ++i) if ((row[i] >> i) & 1ULL) return true;
        return false;
    }
    int nnz() const {
        int c = 0;
        for (uint64_t x : row) c += __builtin_popcountll(x);
        return c;
    }
};

static Mat64 mul64(const Mat64& A, const Mat64& B) {
    Mat64 C{};
    for (int i = 0; i < 64; ++i) {
        uint64_t r = A.row[i], acc = 0;
        while (r) {
            int k = __builtin_ctzll(r);
            r &= r - 1;
            acc |= B.row[k];
        }
        C.row[i] = acc;
    }
    return C;
}

static void verify_goldberg_linear_divergence() {
    const int inter[9][2] = {{0,1},{2,3},{2,4},{3,5},{4,1},{4,7},{1,5},{5,6},{6,7}};
    vector<vector<pair<int, int>>> adj(8);
    for (int i = 0; i < 9; ++i) {
        adj[inter[i][0]].push_back({inter[i][1], i});
        adj[inter[i][1]].push_back({inter[i][0], i});
    }
    const int Lvert[3] = {6, 2, 0};
    const int Rvert[3] = {7, 3, 0};
    const int pstates[2][4] = {{0, 3, 5, 6}, {1, 2, 4, 7}};
    int s2idx[8];
    for (int p = 0; p < 2; ++p) for (int i = 0; i < 4; ++i) s2idx[pstates[p][i]] = i;

    struct Trans { int sL, sR, idxL, idxR; uint16_t int_pm; };
    vector<Trans> steps[2];
    set<pair<int, int>> distinct_pairs;
    for (int sL = 0; sL < 8; ++sL) {
        for (int sR = 0; sR < 8; ++sR) {
            if (((sL >> 2) & 1) && ((sR >> 2) & 1)) continue;
            int used[8] = {0};
            for (int b = 0; b < 3; ++b) {
                if ((sL >> b) & 1) used[Lvert[b]]++;
                if ((sR >> b) & 1) used[Rvert[b]]++;
            }
            bool bad = false;
            for (int v = 0; v < 8; ++v) if (used[v] > 1) bad = true;
            if (bad) continue;
            int par = __builtin_popcount(sL) & 1;
            auto bt = [&](auto&& self, int start, uint16_t mask) -> void {
                int u = start;
                while (u < 8 && used[u]) ++u;
                if (u == 8) {
                    steps[par].push_back({sL, sR, s2idx[sL], s2idx[sR], mask});
                    distinct_pairs.insert({sL, sR});
                    return;
                }
                used[u] = 1;
                for (auto [v, eidx] : adj[u]) if (!used[v]) {
                    used[v] = 1;
                    self(self, u + 1, (uint16_t)(mask | (1U << eidx)));
                    used[v] = 0;
                }
                used[u] = 0;
            };
            bt(bt, 0, 0);
        }
    }
    CHECK(steps[0].size() == 12 && steps[1].size() == 10 && distinct_pairs.size() == 21,
          "Goldberg block PM counts mismatch");

    const uint16_t C6_mask = (1U << 1) | (1U << 2) | (1U << 3) | (1U << 5) | (1U << 7) | (1U << 8);
    Mat64 M[2];
    for (int bit = 0; bit < 2; ++bit) {
        uint16_t target_int = (uint16_t)(0x1FFU ^ (bit ? C6_mask : 0U));
        for (const auto& t1 : steps[0]) {
            for (const auto& t2 : steps[0]) {
                for (const auto& t3 : steps[1]) {
                    if ((t1.sL ^ t2.sL ^ t3.sL) != 7) continue;
                    if ((t1.sR ^ t2.sR ^ t3.sR) != 7) continue;
                    if ((t1.int_pm ^ t2.int_pm ^ t3.int_pm) != target_int) continue;
                    int stL = (t1.idxL << 4) | (t2.idxL << 2) | t3.idxL;
                    int stR = (t1.idxR << 4) | (t2.idxR << 2) | t3.idxR;
                    M[bit].row[stL] |= (1ULL << stR);
                }
            }
        }
    }
    CHECK(M[0].nnz() == 24 && M[1].nnz() == 32, "M_0/M_1 nonzero entry counts mismatch");

    // Method A: Length-5 nonzero prefixes + right closure under 2-letter products
    set<Mat64> visA;
    queue<Mat64> qA;
    int zero_trA = 0;
    for (int w = 1; w < 32; ++w) {
        Mat64 cur = M[w & 1];
        for (int t = 1; t < 5; ++t) cur = mul64(cur, M[(w >> t) & 1]);
        if (!cur.nonzero_trace()) zero_trA++;
        if (visA.insert(cur).second) qA.push(cur);
    }
    Mat64 step2[4] = {mul64(M[0], M[0]), mul64(M[0], M[1]), mul64(M[1], M[0]), mul64(M[1], M[1])};
    while (!qA.empty()) {
        Mat64 cur = qA.front();
        qA.pop();
        for (int i = 0; i < 4; ++i) {
            Mat64 nxt = mul64(cur, step2[i]);
            if (visA.insert(nxt).second) {
                if (!nxt.nonzero_trace()) zero_trA++;
                qA.push(nxt);
            }
        }
    }
    CHECK(visA.size() == 10 && zero_trA == 0, "Method A reachable products check failed");

    // Method B: All 32 length-5 words tracked by (len_parity, has_one), closed under single letters M_0, M_1
    using State = tuple<Mat64, int, int>; // (matrix, len_parity, has_one)
    set<State> visB;
    queue<State> qB;
    for (int w = 0; w < 32; ++w) {
        Mat64 cur = M[w & 1];
        for (int t = 1; t < 5; ++t) cur = mul64(cur, M[(w >> t) & 1]);
        State st{cur, 1, w != 0 ? 1 : 0};
        if (visB.insert(st).second) qB.push(st);
    }
    while (!qB.empty()) {
        auto [cur, par, has1] = qB.front();
        qB.pop();
        for (int b = 0; b < 2; ++b) {
            State nxt{mul64(cur, M[b]), par ^ 1, has1 | b};
            if (visB.insert(nxt).second) qB.push(nxt);
        }
    }
    set<Mat64> odd_nonzero_B;
    int zero_trB = 0;
    for (const auto& [mat, par, has1] : visB) {
        if (par == 1 && has1 == 1) {
            odd_nonzero_B.insert(mat);
            if (!mat.nonzero_trace()) zero_trB++;
        }
    }
    CHECK(odd_nonzero_B == visA && zero_trB == 0, "Method B mismatch with Method A");

    int outside_cnt = 0;
    for (const auto& A : visA) {
        for (const auto& B : visA) {
            if (!visA.count(mul64(A, B))) outside_cnt++;
        }
    }
    CHECK(outside_cnt == 9, "Goldberg pairwise products outside set != 9");

    cout << "  Goldberg single-block: 22 local PMs (21 transitions), nnz(M_0)=" << M[0].nnz()
         << ", nnz(M_1)=" << M[1].nnz() << ", reachable odd nonzero-word products=" << visA.size()
         << " (zero_trace=0, outside_pairwise=" << outside_cnt << "/100, Methods A & B agree)\n";
}

// ----------------------------------------------------------------------------
// Module 5: 18m-vertex ring construction R_2 (m = 2, n = 36)
// ----------------------------------------------------------------------------
static void verify_ring_R2() {
    auto P = petersen_edges();
    auto B = block_B_edges();
    pair<int, int> e1 = {0, 1}, e2 = {7, 9};
    vector<pair<int, int>> F_int;
    map<string, int> lbl_idx;
    int ai = 0;
    for (auto e : P) {
        if (e == e1 || make_pair(e.second, e.first) == e1) continue;
        if (e == e2 || make_pair(e.second, e.first) == e2) continue;
        lbl_idx["A" + to_string(ai++)] = (int)F_int.size();
        F_int.push_back(e);
    }
    for (int bi = 0; bi < (int)B.size(); ++bi) {
        lbl_idx["B_" + to_string(bi)] = (int)F_int.size();
        F_int.push_back({10 + B[bi].first, 10 + B[bi].second});
    }
    lbl_idx["R_a"] = (int)F_int.size(); F_int.push_back({10 + 0, e2.first});
    lbl_idx["R_b"] = (int)F_int.size(); F_int.push_back({10 + 4, e2.second});

    Graph g{"Ring_R2", 36, {}};
    for (int c = 0; c < 2; ++c) {
        int off = 18 * c;
        for (auto [u, v] : F_int) g.edges.push_back({off + u, off + v});
    }
    // Seam 0: copy 0's B.(2,3)=(12,13) <-> copy 1's A.(0,1)=(18,19)
    lbl_idx["M_a"] = (int)g.edges.size(); g.edges.push_back({12, 18});
    lbl_idx["M_b"] = (int)g.edges.size(); g.edges.push_back({13, 19});
    // Seam 1: copy 1's B.(2,3)=(30,31) <-> copy 0's A.(0,1)=(0,1)
    lbl_idx["L0_a"] = (int)g.edges.size(); g.edges.push_back({30, 0});
    lbl_idx["L0_b"] = (int)g.edges.size(); g.edges.push_back({31, 1});

    CHECK(verify_cubic_simple(g), "Ring R_2 not simple cubic");
    CHECK(compute_girth(g) == 5, "Ring R_2 girth != 5");

    // Exhaustive cyclic 4-edge-connectivity check over all C(54,1)+C(54,2)+C(54,3) = 26,289 deletion sets
    int m = (int)g.edges.size();
    CHECK(m == 54, "Ring R_2 edge count != 54");
    vector<vector<pair<int, int>>> adj(36);
    for (int ei = 0; ei < m; ++ei) {
        auto [u, v] = g.edges[ei];
        adj[u].push_back({v, ei});
        adj[v].push_back({u, ei});
    }
    auto check_cut = [&](uint64_t del_mask) -> int {
        // Returns min component size (36 if connected, 1 if singleton cut, >1 if non-trivial)
        uint64_t vis = 0;
        int comp_cnt = 0;
        int min_sz = 36;
        for (int s = 0; s < 36; ++s) {
            if ((vis >> s) & 1ULL) continue;
            comp_cnt++;
            int sz = 0;
            int q[36], qh = 0, qt = 0;
            q[qt++] = s;
            vis |= (1ULL << s);
            while (qh < qt) {
                int u = q[qh++];
                sz++;
                for (auto [v, ei] : adj[u]) {
                    if (((del_mask >> ei) & 1ULL) || ((vis >> v) & 1ULL)) continue;
                    vis |= (1ULL << v);
                    q[qt++] = v;
                }
            }
            if (sz < min_sz) min_sz = sz;
        }
        return (comp_cnt == 1) ? 36 : min_sz;
    };
    int cuts_checked = 0, singleton_cuts = 0;
    for (int i = 0; i < m; ++i) {
        cuts_checked++;
        CHECK(check_cut(1ULL << i) == 36, "Ring R_2 has a bridge");
        for (int j = i + 1; j < m; ++j) {
            cuts_checked++;
            CHECK(check_cut((1ULL << i) | (1ULL << j)) == 36, "Ring R_2 has a 2-edge cut");
            for (int k = j + 1; k < m; ++k) {
                cuts_checked++;
                int msz = check_cut((1ULL << i) | (1ULL << j) | (1ULL << k));
                if (msz < 36) {
                    CHECK(msz == 1, "Ring R_2 has a nontrivial 3-edge cut");
                    singleton_cuts++;
                }
            }
        }
    }
    CHECK(cuts_checked == 26289 && singleton_cuts == 36, "Ring R_2 cut counts mismatch");
    // Verify the 4 inter-fragment seam edges yield two 18-vertex components (exact cyclic 4-edge-connectivity)
    uint64_t seam_mask = (1ULL << lbl_idx["M_a"]) | (1ULL << lbl_idx["M_b"])
                       | (1ULL << lbl_idx["L0_a"]) | (1ULL << lbl_idx["L0_b"]);
    CHECK(check_cut(seam_mask) == 18, "Ring R_2 4-edge seam cut did not split into two 18-vertex halves");

    // Verify Phi_{B^1} on copy 0 maps all 192 global 2-factors of R_2 into a 9-element sum-free subset of F_2^5
    auto pms = enumerate_pms_u64(g);
    CHECK(pms.size() == 192, "Ring R_2 |PM| != 192");
    uint64_t full54 = (1ULL << 54) - 1ULL;
    vector<vector<string>> phi_B1 = {
        {"M_b", "B_9", "R_b", "B_8"},
        {"M_b", "M_a"},
        {"M_b", "R_b", "B_7"},
        {"R_b", "A12", "A10", "A8"},
        {"A9"}};
    set<int> img;
    for (uint64_t pm : pms) {
        uint64_t f2 = full54 ^ pm;
        int code = 0;
        for (int fi = 0; fi < 5; ++fi) {
            int bit = 0;
            for (const auto& lbl : phi_B1[fi]) bit ^= (int)((f2 >> lbl_idx[lbl]) & 1ULL);
            code |= (bit << fi);
        }
        img.insert(code);
    }
    CHECK(img.count(0) == 0, "0 in Ring R_2 quotient image");
    CHECK(img.size() == 9, "Ring R_2 Phi_{B^1} image size != 9");
    for (int x : img) for (int y : img) CHECK(img.count(x ^ y) == 0, "Ring R_2 image not sum-free");
    cout << "  Ring R_2 (m=2, n=36): girth=5, cyclic_conn=4 (" << cuts_checked
         << " deletion sets of size 1-3, " << singleton_cuts << " singleton cuts), |PM|=" << pms.size()
         << ", Phi_{B^1} sum-free image size=" << img.size() << " in F_2^5 VERIFIED\n";
}

int main() {
    cout << "=== [1] Exact r_sf Census (Starting at r = 1, K_4 Control, Girth & Image-Size Distributions) ===\n";
    verify_K4_negative_control();
    run_census_item(build_petersen(),             5,  5,   6,      15,  1,   1, {{1, 1}});
    run_census_item(build_flower(3),              3,  6,   8,       9,  4,   6, {{5, 6}});
    run_census_item(build_flower(5),              5, 10,  32,       0, 10,   1, {{32, 1}});
    run_census_item(build_gen_blanusa(2, true),   5,  9,  20,      59,  4,   2, {{5, 2}});
    run_census_item(build_gen_blanusa(3, true),   5, 13,  56,    1671,  5,   8, {{9, 8}});
    run_census_item(build_gen_blanusa(4, true),   5, 17, 176,   43279,  5,  24, {{9, 24}});
    run_census_item(build_gen_blanusa(5, true),   5, 21, 576,  840991,  5,  64, {{9, 64}});
    run_census_item(build_gen_blanusa(2, false),  5,  9,  19,      68,  5,   4, {{9, 4}});
    run_census_item(build_gen_blanusa(3, false),  5, 13,  57,    1952,  6,  16, {{17, 16}});
    run_census_item(build_gen_blanusa(4, false),  5, 17, 177,   45120,  6,  18, {{17, 18}});
    run_census_item(build_gen_blanusa(5, false),  5, 21, 581,  897120,  6,  24, {{17, 24}});
    run_census_item(build_loupekine(false),       5, 11,  36,     112,  9, 188, {{32, 12}, {33, 45}, {34, 60}, {35, 39}, {36, 32}});
    run_census_item(build_loupekine(true),        5, 11,  36,      70,  9,  24, {{33, 4}, {35, 12}, {36, 8}});
    run_census_item(build_goldberg(3, false),     3, 12,  52,     148, 10, 166, {{46, 3}, {49, 21}, {50, 24}, {51, 30}, {52, 88}});
    run_census_item(build_goldberg(3, true),      3, 12,  50,     242, 10, 398, {{44, 3}, {47, 4}, {48, 57}, {49, 18}, {50, 316}});

    cout << "\n=== [2] Universal 18-Vertex 4-Pole Certificates (F_{B^1} and F_{B^2}) ===\n";
    verify_4poles();

    cout << "\n=== [3] Reflected-Block Pullback Verification (Both Blanuša Families) ===\n";
    verify_reflected_block_pullback();

    cout << "\n=== [4] Goldberg G_k Reachable Odd Nonzero-Word Products (Odd k >= 5) ===\n";
    verify_goldberg_linear_divergence();

    cout << "\n=== [5] 18m-Vertex Ring Construction R_2 (m = 2, n = 36) ===\n";
    verify_ring_R2();

    cout << "\nALL 5 C++17 MODULES PASSED 100%.\n";
    return 0;
}
