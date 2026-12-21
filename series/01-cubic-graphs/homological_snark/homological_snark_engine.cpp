// homological_snark_engine.cpp
// Independent C++17 verification engine (Revision 3) for:
//   "Homological Sum-Free Obstructions to Tait Colorings of Snarks on Surfaces"
//   (Gemini 4 Neon, GPT 6.3 Astra and Igniz, December 10, 2026)
//
// Build: g++ -O3 -std=c++17 -Wall -Wextra -Werror -o homological_snark_engine homological_snark_engine.cpp
// Run:   ./homological_snark_engine

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

struct Graph {
    int n = 0;
    std::vector<std::pair<int, int>> edges;
};

static inline int popcnt64(u64 x) { return __builtin_popcountll(x); }
static inline int ctz64(u64 x) { return __builtin_ctzll(x); }
static inline int clz64(u64 x) { return __builtin_clzll(x); }
static inline int bitlen64(u64 x) { return x ? (64 - clz64(x)) : 0; }

// =============================================================================
// Graph Constructors & Graph6 Decoder
// =============================================================================

static const std::string HOG_N20_RANK4_G6 = "S?hW@eOGG??B_?O@g???C?a???wC@??Oc";

static Graph decode_graph6(const std::string& s) {
    assert(!s.empty());
    int n = (int)s[0] - 63;
    assert(n >= 0 && n <= 62);
    std::vector<int> bits;
    bits.reserve((s.size() - 1) * 6);
    for (size_t idx = 1; idx < s.size(); ++idx) {
        int val = (int)s[idx] - 63;
        for (int sh = 5; sh >= 0; --sh) bits.push_back((val >> sh) & 1);
    }
    Graph g;
    g.n = n;
    size_t pos = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bits[pos++]) g.edges.push_back({i, j});
        }
    }
    return g;
}

static Graph make_petersen() {
    return {10, {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,7},{7,9},{9,6},{6,8},{8,5},
        {0,5},{1,6},{2,7},{3,8},{4,9}
    }};
}

static Graph make_flower(int k) {
    Graph g;
    g.n = 4 * k;
    for (int i = 0; i < k; ++i) {
        int a = i, b = k + i, c = 2 * k + i, d = 3 * k + i;
        g.edges.push_back({a, b});
        g.edges.push_back({a, c});
        g.edges.push_back({a, d});
        g.edges.push_back({b, k + (i + 1) % k});
        if (i < k - 1) {
            g.edges.push_back({c, 2 * k + i + 1});
            g.edges.push_back({d, 3 * k + i + 1});
        } else {
            g.edges.push_back({c, 3 * k + 0});
            g.edges.push_back({d, 2 * k + 0});
        }
    }
    return g;
}

static Graph make_loupekine(int twist) {
    Graph pet = make_petersen();
    std::vector<int> base_verts = {3, 4, 5, 6, 7, 8, 9};
    std::vector<std::pair<int, int>> base_edges;
    for (auto [u, v] : pet.edges) {
        if (u > 2 && v > 2) base_edges.push_back({u, v});
    }
    Graph g;
    g.n = 22;
    std::array<std::map<int, int>, 3> mp;
    for (int copy = 0; copy < 3; ++copy) {
        for (int i = 0; i < (int)base_verts.size(); ++i)
            mp[copy][base_verts[i]] = copy * 7 + i;
        for (auto [u, v] : base_edges)
            g.edges.push_back({mp[copy][u], mp[copy][v]});
    }
    for (int copy = 0; copy < 3; ++copy) g.edges.push_back({21, mp[copy][6]});
    for (int i = 0; i < 3; ++i) {
        int j = (i + 1) % 3;
        int b1 = mp[i][3], b2 = mp[i][7];
        int a1 = mp[j][4], a2 = mp[j][5];
        if ((twist >> i) & 1) {
            g.edges.push_back({b1, a2});
            g.edges.push_back({b2, a1});
        } else {
            g.edges.push_back({b1, a1});
            g.edges.push_back({b2, a2});
        }
    }
    return g;
}

static Graph make_goldberg(int k) {
    Graph g;
    g.n = 8 * k;
    for (int i = 0; i < k; ++i) {
        int o = 8 * i;
        int u=o, v=o+1, x=o+2, y=o+3, z=o+4, w=o+5, s=o+6, t=o+7;
        g.edges.push_back({u,v}); g.edges.push_back({x,y}); g.edges.push_back({x,z});
        g.edges.push_back({y,w}); g.edges.push_back({z,v}); g.edges.push_back({z,t});
        g.edges.push_back({v,w}); g.edges.push_back({w,s}); g.edges.push_back({s,t});
        int o2 = 8 * ((i + 1) % k);
        g.edges.push_back({t, o2 + 6});
        g.edges.push_back({y, o2 + 2});
        g.edges.push_back({u, o2 + 0});
    }
    return g;
}

static Graph make_dot_product(const Graph& g1, std::pair<int,int> ab1, std::pair<int,int> cd1,
                              const Graph& g2, int x2, int y2, bool swap_ab = false, bool swap_cd = false) {
    std::vector<std::vector<int>> adj2(g2.n);
    for (auto [u, v] : g2.edges) {
        adj2[u].push_back(v);
        adj2[v].push_back(u);
    }
    std::vector<int> ux, vy;
    for (int w : adj2[x2]) if (w != y2) ux.push_back(w);
    for (int w : adj2[y2]) if (w != x2) vy.push_back(w);
    int u1 = ux[0], u2 = ux[1];
    int v1 = vy[0], v2 = vy[1];
    if (swap_ab) std::swap(u1, u2);
    if (swap_cd) std::swap(v1, v2);

    std::vector<int> mp2(g2.n, -1);
    int nxt = g1.n;
    for (int i = 0; i < g2.n; ++i) {
        if (i != x2 && i != y2) mp2[i] = nxt++;
    }
    Graph g;
    g.n = nxt;
    auto same_e = [](std::pair<int,int> p, std::pair<int,int> q) {
        return (p.first == q.first && p.second == q.second) ||
               (p.first == q.second && p.second == q.first);
    };
    for (auto e : g1.edges) {
        if (same_e(e, ab1) || same_e(e, cd1)) continue;
        g.edges.push_back(e);
    }
    for (auto [u, v] : g2.edges) {
        if (u == x2 || u == y2 || v == x2 || v == y2) continue;
        g.edges.push_back({mp2[u], mp2[v]});
    }
    g.edges.push_back({ab1.first, mp2[u1]});
    g.edges.push_back({ab1.second, mp2[u2]});
    g.edges.push_back({cd1.first, mp2[v1]});
    g.edges.push_back({cd1.second, mp2[v2]});
    return g;
}

static Graph make_two_edge_sum_petersen() {
    Graph pet = make_petersen();
    Graph g;
    g.n = 20;
    for (auto [u, v] : pet.edges) {
        if ((u == 0 && v == 1) || (u == 1 && v == 0)) continue;
        g.edges.push_back({u, v});
        g.edges.push_back({u + 10, v + 10});
    }
    g.edges.push_back({0, 10});
    g.edges.push_back({1, 11});
    return g;
}

// =============================================================================
// Core Graph, Isomorphism & GF(2) Utilities
// =============================================================================

static bool is_simple_cubic(const Graph& g) {
    std::set<std::pair<int,int>> seen;
    std::vector<int> deg(g.n, 0);
    for (auto [u, v] : g.edges) {
        if (u == v) return false;
        auto e = std::minmax(u, v);
        if (!seen.insert(e).second) return false;
        deg[u]++; deg[v]++;
    }
    for (int d : deg) if (d != 3) return false;
    return true;
}

static int graph_girth(const Graph& g) {
    std::vector<std::vector<int>> adj(g.n);
    for (auto [u, v] : g.edges) { adj[u].push_back(v); adj[v].push_back(u); }
    int best = 1e9;
    for (int s = 0; s < g.n; ++s) {
        std::vector<int> dist(g.n, -1), par(g.n, -1);
        std::queue<int> q;
        dist[s] = 0; q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            if (dist[u] * 2 + 1 >= best) continue;
            for (int v : adj[u]) {
                if (dist[v] == -1) { dist[v] = dist[u] + 1; par[v] = u; q.push(v); }
                else if (par[u] != v) best = std::min(best, dist[u] + dist[v] + 1);
            }
        }
    }
    return best;
}

static bool is_cyclically_4_edge_connected(const Graph& g) {
    int n = g.n, m = (int)g.edges.size();
    std::vector<std::vector<std::pair<int,int>>> adj(n);
    for (int idx = 0; idx < m; ++idx) {
        auto [u, v] = g.edges[idx];
        adj[u].push_back({v, idx});
        adj[v].push_back({u, idx});
    }
    auto separates_cycles = [&](u64 cut_mask) -> bool {
        std::vector<int> comp(n, -1);
        int cid = 0;
        int cyc_comps = 0;
        for (int s = 0; s < n; ++s) {
            if (comp[s] != -1) continue;
            std::queue<int> q;
            q.push(s); comp[s] = cid;
            int vcnt = 0, ecnt2 = 0;
            while (!q.empty()) {
                int u = q.front(); q.pop();
                vcnt++;
                for (auto [v, eidx] : adj[u]) {
                    if ((cut_mask >> eidx) & 1ULL) continue;
                    ecnt2++;
                    if (comp[v] == -1) { comp[v] = cid; q.push(v); }
                }
            }
            if ((ecnt2 / 2) >= vcnt) cyc_comps++;
            cid++;
        }
        return cyc_comps >= 2;
    };
    for (int i = 0; i < m; ++i) {
        if (separates_cycles(1ULL << i)) return false;
        for (int j = i + 1; j < m; ++j) {
            if (separates_cycles((1ULL << i) | (1ULL << j))) return false;
            for (int k = j + 1; k < m; ++k) {
                if (separates_cycles((1ULL << i) | (1ULL << j) | (1ULL << k))) return false;
            }
        }
    }
    return true;
}

static std::vector<std::vector<int>> all_automorphisms(const Graph& g) {
    std::vector<u64> adj(g.n, 0);
    for (auto [u, v] : g.edges) {
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }
    std::vector<std::vector<int>> auts;
    std::vector<int> perm(g.n, -1);
    std::vector<bool> used(g.n, false);
    auto bt = [&](auto&& self, int u) -> void {
        if (u == g.n) { auts.push_back(perm); return; }
        u64 cands = (1ULL << g.n) - 1;
        for (int w = 0; w < u; ++w) {
            if ((adj[u] >> w) & 1) cands &= adj[perm[w]];
            else cands &= ~adj[perm[w]];
        }
        while (cands) {
            int v = ctz64(cands);
            cands &= cands - 1;
            if (!used[v]) {
                perm[u] = v; used[v] = true;
                self(self, u + 1);
                used[v] = false; perm[u] = -1;
            }
        }
    };
    bt(bt, 0);
    return auts;
}

static int aut_order(const Graph& g) {
    return (int)all_automorphisms(g).size();
}

static std::pair<std::vector<int>, std::vector<int>> wl_vertex_colors(const Graph& g, int rounds = 6) {
    std::vector<std::vector<int>> adj(g.n);
    for (auto [u, v] : g.edges) { adj[u].push_back(v); adj[v].push_back(u); }
    std::vector<std::vector<int>> dist_profs(g.n);
    for (int s = 0; s < g.n; ++s) {
        std::vector<int> dist(g.n, -1);
        dist[s] = 0;
        std::queue<int> q;
        q.push(s);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u]) {
                if (dist[v] == -1) { dist[v] = dist[u] + 1; q.push(v); }
            }
        }
        std::sort(dist.begin(), dist.end());
        dist_profs[s] = dist;
    }
    auto uniq_profs = dist_profs;
    std::sort(uniq_profs.begin(), uniq_profs.end());
    uniq_profs.erase(std::unique(uniq_profs.begin(), uniq_profs.end()), uniq_profs.end());
    std::vector<int> colors(g.n);
    for (int i = 0; i < g.n; ++i)
        colors[i] = (int)(std::lower_bound(uniq_profs.begin(), uniq_profs.end(), dist_profs[i]) - uniq_profs.begin());

    for (int r = 0; r < rounds; ++r) {
        std::vector<std::pair<int, std::vector<int>>> raw(g.n);
        for (int u = 0; u < g.n; ++u) {
            std::vector<int> nb;
            for (int v : adj[u]) nb.push_back(colors[v]);
            std::sort(nb.begin(), nb.end());
            raw[u] = {colors[u], nb};
        }
        auto uniq = raw;
        std::sort(uniq.begin(), uniq.end());
        uniq.erase(std::unique(uniq.begin(), uniq.end()), uniq.end());
        for (int u = 0; u < g.n; ++u)
            colors[u] = (int)(std::lower_bound(uniq.begin(), uniq.end(), raw[u]) - uniq.begin());
    }
    auto sig = colors;
    std::sort(sig.begin(), sig.end());
    return {colors, sig};
}

static bool are_isomorphic(const Graph& g1, const std::vector<int>& col1,
                           const Graph& g2, const std::vector<int>& col2) {
    int n = g1.n;
    if (n != g2.n || g1.edges.size() != g2.edges.size()) return false;
    std::vector<u64> adj1(n, 0), adj2(n, 0);
    for (auto [u, v] : g1.edges) { adj1[u] |= (1ULL << v); adj1[v] |= (1ULL << u); }
    for (auto [u, v] : g2.edges) { adj2[u] |= (1ULL << v); adj2[v] |= (1ULL << u); }

    std::vector<int> c1_cnt(n, 0);
    std::vector<u64> c2_mask(n, 0);
    for (int u = 0; u < n; ++u) c1_cnt[col1[u]]++;
    for (int v = 0; v < n; ++v) c2_mask[col2[v]] |= (1ULL << v);

    std::vector<int> order;
    order.reserve(n);
    std::vector<bool> in_ord(n, false);
    int start_u = 0;
    for (int u = 1; u < n; ++u)
        if (c1_cnt[col1[u]] < c1_cnt[col1[start_u]]) start_u = u;
    order.push_back(start_u);
    in_ord[start_u] = true;
    while ((int)order.size() < n) {
        int best_u = -1, best_adj = -1, best_cnt = 1e9;
        for (int u = 0; u < n; ++u) {
            if (in_ord[u]) continue;
            int ap = 0;
            for (int w : order) if ((adj1[u] >> w) & 1ULL) ap++;
            int cc = c1_cnt[col1[u]];
            if (ap > best_adj || (ap == best_adj && cc < best_cnt)) {
                best_u = u; best_adj = ap; best_cnt = cc;
            }
        }
        order.push_back(best_u);
        in_ord[best_u] = true;
    }

    std::vector<std::vector<int>> prev_adj(n), prev_non(n);
    for (int k = 0; k < n; ++k) {
        int u = order[k];
        for (int j = 0; j < k; ++j) {
            int w = order[j];
            if ((adj1[u] >> w) & 1ULL) prev_adj[k].push_back(j);
            else prev_non[k].push_back(j);
        }
    }

    u64 full_mask = (1ULL << n) - 1;
    std::vector<int> mapped(n, -1);
    auto bt = [&](auto&& self, int k, u64 used_mask) -> bool {
        if (k == n) return true;
        int u = order[k];
        u64 cands = c2_mask[col1[u]] & (~used_mask);
        for (int j : prev_adj[k]) cands &= adj2[mapped[j]];
        for (int j : prev_non[k]) cands &= (full_mask ^ adj2[mapped[j]]);
        while (cands) {
            int v = ctz64(cands);
            u64 bit = 1ULL << v;
            cands ^= bit;
            mapped[k] = v;
            if (self(self, k + 1, used_mask | bit)) return true;
        }
        return false;
    };
    return bt(bt, 0, 0);
}

static std::vector<u64> get_two_factors(const Graph& g) {
    assert(is_simple_cubic(g));
    int m = (int)g.edges.size();
    assert(m <= 63);
    std::vector<std::vector<std::pair<int,int>>> adj(g.n);
    for (int idx = 0; idx < m; ++idx) {
        auto [u, v] = g.edges[idx];
        adj[u].push_back({v, idx});
        adj[v].push_back({u, idx});
    }
    std::vector<u64> pms;
    std::vector<bool> used(g.n, false);
    u64 cur_mask = 0;
    auto bt = [&](auto&& self) -> void {
        int u = -1, best = 10;
        for (int i = 0; i < g.n; ++i) {
            if (!used[i]) {
                int d = 0;
                for (auto [v, _] : adj[i]) if (!used[v]) d++;
                if (d == 0) return;
                if (d < best) { best = d; u = i; if (d == 1) break; }
            }
        }
        if (u == -1) { pms.push_back(cur_mask); return; }
        used[u] = true;
        for (auto [v, idx] : adj[u]) {
            if (!used[v]) {
                used[v] = true;
                cur_mask |= (1ULL << idx);
                self(self);
                cur_mask ^= (1ULL << idx);
                used[v] = false;
            }
        }
        used[u] = false;
    };
    bt(bt);
    u64 full = (1ULL << m) - 1;
    std::vector<u64> f2s;
    f2s.reserve(pms.size());
    for (u64 pm : pms) f2s.push_back(full ^ pm);
    return f2s;
}

static int gf2_rank(std::vector<u64> rows, int ncols) {
    int rk = 0;
    int R = (int)rows.size();
    for (int col = 0; col < ncols && rk < R; ++col) {
        int piv = -1;
        for (int i = rk; i < R; ++i) {
            if ((rows[i] >> col) & 1ULL) { piv = i; break; }
        }
        if (piv == -1) continue;
        std::swap(rows[rk], rows[piv]);
        for (int i = 0; i < R; ++i) {
            if (i != rk && ((rows[i] >> col) & 1ULL)) rows[i] ^= rows[rk];
        }
        rk++;
    }
    return rk;
}

static bool has_hyperplane_obstruction(const std::vector<u64>& f2s, int m) {
    int r1 = gf2_rank(f2s, m);
    std::vector<u64> aug;
    aug.reserve(f2s.size());
    for (u64 f : f2s) aug.push_back((f << 1) | 1ULL);
    int r2 = gf2_rank(aug, m + 1);
    return r1 == r2;
}

static bool is_snark_from_f2s(const std::vector<u64>& f2s) {
    std::unordered_set<u64> s(f2s.begin(), f2s.end());
    int L = (int)f2s.size();
    for (int i = 0; i < L; ++i)
        for (int j = i + 1; j < L; ++j)
            if (s.count(f2s[i] ^ f2s[j])) return false;
    return true;
}

static std::array<int, 5> find_5_zero_sum(const std::vector<u64>& f2s, bool& found) {
    found = false;
    int L = (int)f2s.size();
    std::unordered_map<u64, std::pair<int,int>> pair_xors;
    pair_xors.reserve((size_t)L * L);
    for (int i = 0; i < L; ++i)
        for (int j = i + 1; j < L; ++j)
            pair_xors[f2s[i] ^ f2s[j]] = {i, j};
    for (int i = 0; i < L; ++i) {
        for (int j = i + 1; j < L; ++j) {
            u64 xij = f2s[i] ^ f2s[j];
            for (int k = j + 1; k < L; ++k) {
                auto it = pair_xors.find(xij ^ f2s[k]);
                if (it != pair_xors.end()) {
                    int p = it->second.first, q = it->second.second;
                    if (p != i && p != j && p != k && q != i && q != j && q != k) {
                        found = true;
                        return {i, j, k, p, q};
                    }
                }
            }
        }
    }
    return {-1, -1, -1, -1, -1};
}

static size_t forbidden_set_size(const std::vector<u64>& f2s) {
    std::unordered_set<u64> forb(f2s.begin(), f2s.end());
    int L = (int)f2s.size();
    for (int i = 0; i < L; ++i)
        for (int j = i + 1; j < L; ++j) {
            u64 xij = f2s[i] ^ f2s[j];
            for (int k = j + 1; k < L; ++k)
                forb.insert(xij ^ f2s[k]);
        }
    return forb.size();
}

struct R4Result {
    int count = 0;
    std::vector<std::vector<int>> sols;
    std::vector<u64> basis;
    std::vector<u64> rref_v;
    std::vector<int> rref_p;
    std::vector<u64> rref_c;
};

static R4Result count_r4_kernels(const std::vector<u64>& f2s) {
    R4Result res;
    bool has5 = false;
    auto five = find_5_zero_sum(f2s, has5);
    if (!has5) { res.count = -1; return res; }

    std::vector<u64> ordered;
    ordered.reserve(f2s.size());
    std::set<int> fset(five.begin(), five.end());
    for (int idx : five) ordered.push_back(f2s[idx]);
    for (int i = 0; i < (int)f2s.size(); ++i)
        if (!fset.count(i)) ordered.push_back(f2s[i]);

    auto try_reduce = [&](u64 x) -> std::pair<u64, u64> {
        u64 combo = 0;
        for (size_t i = 0; i < res.rref_v.size(); ++i) {
            if ((x >> res.rref_p[i]) & 1ULL) {
                x ^= res.rref_v[i];
                combo ^= res.rref_c[i];
            }
        }
        return {x, combo};
    };

    for (u64 f : ordered) {
        auto [x, combo] = try_reduce(f);
        if (x != 0) {
            int p = ctz64(x);
            int b_idx = (int)res.basis.size();
            res.basis.push_back(f);
            res.rref_v.push_back(x);
            res.rref_p.push_back(p);
            res.rref_c.push_back(combo ^ (1ULL << b_idx));
        }
    }
    int d = (int)res.basis.size();
    std::vector<std::vector<u64>> cons_at(d);
    for (u64 f : ordered) {
        auto [x, combo] = try_reduce(f);
        assert(x == 0);
        if (popcnt64(combo) > 1) {
            int hi = bitlen64(combo) - 1;
            if (hi >= 4) cons_at[hi].push_back(combo);
        }
    }
    for (auto& vec : cons_at) {
        std::sort(vec.begin(), vec.end());
        vec.erase(std::unique(vec.begin(), vec.end()), vec.end());
    }

    std::vector<int> vals(d, 0);
    vals[0] = 1; vals[1] = 2; vals[2] = 4; vals[3] = 8;

    auto dfs = [&](auto&& self, int idx) -> void {
        if (idx == d) {
            res.sols.push_back(vals);
            res.count++;
            return;
        }
        constexpr int S5[5] = {1, 2, 4, 8, 15};
        constexpr u32 S5_MASK = (1U << 1) | (1U << 2) | (1U << 4) | (1U << 8) | (1U << 15);
        for (int ch : S5) {
            vals[idx] = ch;
            bool ok = true;
            for (u64 mask : cons_at[idx]) {
                int acc = 0;
                u64 mm = mask;
                while (mm) {
                    int b = ctz64(mm);
                    acc ^= vals[b];
                    mm &= mm - 1;
                }
                if (!((S5_MASK >> acc) & 1U)) { ok = false; break; }
            }
            if (ok) self(self, idx + 1);
        }
    };
    dfs(dfs, 4);
    return res;
}

static u64 find_independent_odd_cycle(const Graph& g, const std::vector<u64>& rref_v,
                                      const std::vector<int>& rref_p) {
    int n = g.n, m = (int)g.edges.size();
    std::vector<std::vector<int>> adj(n);
    std::map<std::pair<int,int>, int> eid;
    for (int i = 0; i < m; ++i) {
        auto [u, v] = g.edges[i];
        adj[u].push_back(v); adj[v].push_back(u);
        eid[std::minmax(u, v)] = i;
    }
    for (int u = 0; u < n; ++u)
        for (int v : adj[u])
            for (int w : adj[v]) if (w != u)
                for (int x : adj[w]) if (x != u && x != v)
                    for (int y : adj[x]) if (y != u && y != v && y != w && eid.count(std::minmax(y, u))) {
                        int cyc[5] = {u, v, w, x, y};
                        u64 mask = 0;
                        for (int i = 0; i < 5; ++i)
                            mask |= (1ULL << eid[std::minmax(cyc[i], cyc[(i + 1) % 5])]);
                        u64 tx = mask;
                        for (size_t i = 0; i < rref_v.size(); ++i)
                            if ((tx >> rref_p[i]) & 1ULL) tx ^= rref_v[i];
                        if (tx != 0) return mask;
                    }
    assert(false && "No independent 5-cycle found");
    return 0;
}

// =============================================================================
// Group 1: F_2^r Sum-Free Hyperplane Rigidity
// =============================================================================

static void verify_group1() {
    std::cout << "=== Group 1: F_2^r Sum-Free Hyperplane Rigidity ===\n";
    for (int r = 1; r <= 4; ++r) {
        int N = (1 << r) - 1;
        int cnt = 0;
        std::map<int, int> sizes;
        for (int bits = 1; bits < (1 << N); ++bits) {
            bool sf = true;
            for (int i = 0; i < N && sf; ++i) {
                if (!((bits >> i) & 1)) continue;
                int a = i + 1;
                for (int j = i + 1; j < N; ++j) {
                    if (!((bits >> j) & 1)) continue;
                    int c = a ^ (j + 1);
                    if (c > 0 && ((bits >> (c - 1)) & 1)) { sf = false; break; }
                }
            }
            if (!sf) continue;
            bool in_hyp = false;
            for (int mask = 1; mask < (1 << r); ++mask) {
                bool all1 = true;
                for (int i = 0; i < N; ++i) {
                    if (((bits >> i) & 1) && ((__builtin_popcount((i + 1) & mask) & 1) == 0)) {
                        all1 = false; break;
                    }
                }
                if (all1) { in_hyp = true; break; }
            }
            if (!in_hyp) {
                cnt++;
                sizes[__builtin_popcount(bits)]++;
            }
        }
        std::cout << "  r=" << r << ": non-hyperplane sum-free subsets = " << cnt << "\n";
        if (r <= 3) assert(cnt == 0);
        else { assert(cnt == 168 && sizes.size() == 1 && sizes[5] == 168); }
    }
    std::cout << "  [PASS] Group 1 verified.\n\n";
}

// =============================================================================
// Group 2: Named Snarks, Tight-Cut Check & 20-Vertex Rank-4 Witness
// =============================================================================

static void verify_group2() {
    std::cout << "=== Group 2: Named Snarks, Tight-Cut Check & 20-Vertex Rank-4 Witness ===\n";
    Graph pet = make_petersen();
    Graph b1 = make_dot_product(pet, {0,1}, {7,9}, pet, 0, 1);
    Graph b2 = make_dot_product(pet, {0,1}, {2,3}, pet, 0, 1);
    assert(aut_order(b1) == 8);
    assert(aut_order(b2) == 4);

    // Explicit tight 3-cut verification on P10 (+)2 P10
    Graph p2s = make_two_edge_sum_petersen();
    auto f2s_p2s = get_two_factors(p2s);
    int m_p2s = (int)p2s.edges.size();
    u64 full_p2s = (1ULL << m_p2s) - 1;
    std::vector<std::pair<int,int>> cut_edges;
    u64 cut_mask = 0;
    for (int idx = 0; idx < m_p2s; ++idx) {
        auto [u, v] = p2s.edges[idx];
        bool in_u = (u <= 10), in_v = (v <= 10);
        if (in_u != in_v) {
            cut_edges.push_back(std::minmax(u, v));
            cut_mask |= (1ULL << idx);
        }
    }
    std::sort(cut_edges.begin(), cut_edges.end());
    assert((cut_edges == std::vector<std::pair<int,int>>{{1,11},{10,14},{10,15}}));
    for (u64 f : f2s_p2s) {
        u64 pm = full_p2s ^ f;
        assert(popcnt64(pm & cut_mask) == 1);
    }
    std::cout << "  P10 (+)2 P10 tight 3-cut delta({0..10}) = {(1,11),(10,14),(10,15)}: met once by all "
              << f2s_p2s.size() << " PMs.\n";

    // Explicit verification of 20-vertex House of Graphs r_sf = 4 witness
    Graph w20 = decode_graph6(HOG_N20_RANK4_G6);
    assert(w20.n == 20 && w20.edges.size() == 30);
    assert(graph_girth(w20) == 5);
    assert(is_cyclically_4_edge_connected(w20));
    auto f2s_w20 = get_two_factors(w20);
    assert(f2s_w20.size() == 26 && is_snark_from_f2s(f2s_w20));
    assert(!has_hyperplane_obstruction(f2s_w20, 30));
    auto r4_w20 = count_r4_kernels(f2s_w20);
    assert(r4_w20.count == 1);

    const std::array<u64, 4> parity_masks = {0x10220000ULL, 0x20010200ULL, 0x14A00000ULL, 0x11830200ULL};
    std::set<int> img;
    for (u64 f : f2s_w20) {
        int code = 0;
        for (int b = 0; b < 4; ++b)
            if (popcnt64(f & parity_masks[b]) & 1) code |= (1 << b);
        img.insert(code);
    }
    assert((img == std::set<int>{1, 2, 4, 8, 15}));

    const std::array<u64, 5> wit5 = {0x1F59EE75ULL, 0x1F5AB775ULL, 0x1F69DAAFULL, 0x2D9DEDDAULL, 0x32F76E75ULL};
    std::unordered_set<u64> f2_set20(f2s_w20.begin(), f2s_w20.end());
    u64 xor5 = 0;
    for (u64 w : wit5) { assert(f2_set20.count(w)); xor5 ^= w; }
    assert(xor5 == 0);

    u64 c_odd20 = find_independent_odd_cycle(w20, r4_w20.rref_v, r4_w20.rref_p);
    std::vector<u64> z1_basis20 = r4_w20.basis;
    z1_basis20.push_back(c_odd20);
    assert(z1_basis20.size() == 11);
    const auto& vmap20 = r4_w20.sols[0];
    int min_sum_8_all = 1e9;
    for (int odd_val = 0; odd_val < 16; ++odd_val) {
        std::vector<int> weights;
        weights.reserve(127);
        for (int c = 1; c < (1 << 11); ++c) {
            int acc = 0, mm = c & 0x3FF;
            while (mm) {
                int b = __builtin_ctz(mm);
                acc ^= vmap20[b];
                mm &= mm - 1;
            }
            int is_odd = (c >> 10) & 1;
            if ((is_odd == 0 && acc == 0) || (is_odd == 1 && acc == odd_val)) {
                u64 em = 0;
                for (int i = 0; i < 11; ++i) if ((c >> i) & 1) em ^= z1_basis20[i];
                weights.push_back(popcnt64(em));
            }
        }
        assert(weights.size() == 127);
        std::sort(weights.begin(), weights.end());
        int s8 = 0;
        for (int i = 0; i < 8; ++i) s8 += weights[i];
        min_sum_8_all = std::min(min_sum_8_all, s8);
    }
    assert(min_sum_8_all == 63 && min_sum_8_all > 60);
    std::cout << "  HoG 20-vertex witness: girth=5, cyc4=true, #2F=26, r4_kernels=1, min 8-face support sum="
              << min_sum_8_all << " > 60.\n";

    struct Case {
        std::string name;
        Graph g;
        size_t exp_f2;
        bool exp_hyp;
        size_t exp_forb; // 0 = skip
    };
    std::vector<Case> cases = {
        {"Petersen P10", pet, 6, true, 16},
        {"P10 (+)2 P10", p2s, 20, true, 0},
        {"Blanusa 1 (|Aut|=8)", b1, 20, false, 452},
        {"Blanusa 2 (|Aut|=4)", b2, 19, false, 443},
        {"HoG n=20 witness", w20, 26, false, 0},
        {"Flower J5", make_flower(5), 32, false, 1023},
        {"Loupekine L1", make_loupekine(0), 36, false, 1935},
        {"Loupekine L2", make_loupekine(1), 36, false, 1977},
        {"Goldberg G3 (g=3)", make_goldberg(3), 52, false, 0},
        {"Flower J7", make_flower(7), 128, false, 16383},
    };
    for (const auto& c : cases) {
        auto f2s = get_two_factors(c.g);
        int m = (int)c.g.edges.size();
        assert(f2s.size() == c.exp_f2);
        assert(is_snark_from_f2s(f2s));
        bool hyp = has_hyperplane_obstruction(f2s, m);
        assert(hyp == c.exp_hyp);
        bool has5 = false;
        find_5_zero_sum(f2s, has5);
        assert(has5 == !c.exp_hyp);
        int dim_even = (m - c.g.n + 1) - 1;
        if (c.exp_forb > 0) {
            size_t fsz = forbidden_set_size(f2s);
            assert(fsz == c.exp_forb);
            double pct = 100.0 * (double)fsz / (double)((1ULL << dim_even) - 1);
            std::cout << "  " << std::left << std::setw(20) << c.name
                      << " | n=" << std::setw(2) << c.g.n
                      << " | #2F=" << std::setw(3) << f2s.size()
                      << " | hyp=" << std::setw(5) << (hyp ? "true" : "false")
                      << " | |Forb|=" << std::setw(5) << fsz << "/" << std::setw(5) << ((1ULL << dim_even) - 1)
                      << " (" << std::fixed << std::setprecision(2) << pct << "%)\n";
        } else {
            std::cout << "  " << std::left << std::setw(20) << c.name
                      << " | n=" << std::setw(2) << c.g.n
                      << " | #2F=" << std::setw(3) << f2s.size()
                      << " | hyp=" << std::setw(5) << (hyp ? "true" : "false") << "\n";
        }
    }
    std::cout << "  [PASS] Group 2 verified.\n\n";
}

// =============================================================================
// Group 3: Exact r = 4 Kernel Census with Exact Isomorphism Deduplication
// =============================================================================

static void verify_group3() {
    std::cout << "=== Group 3: Exact r = 4 Non-Hyperplane Kernel Census (Exact Isomorphism) ===\n";
    Graph pet = make_petersen();
    Graph b1 = make_dot_product(pet, {0,1}, {7,9}, pet, 0, 1);
    Graph b2 = make_dot_product(pet, {0,1}, {2,3}, pet, 0, 1);
    Graph w20 = decode_graph6(HOG_N20_RANK4_G6);
    Graph j5 = make_flower(5);
    Graph j7 = make_flower(7);
    Graph l1 = make_loupekine(0);
    Graph l2 = make_loupekine(1);
    Graph g3 = make_goldberg(3);

    std::vector<std::tuple<std::string, Graph, int>> named = {
        {"Blanusa 1", b1, 2}, {"Blanusa 2", b2, 0},
        {"HoG n=20 witness", w20, 1},
        {"Flower J5", j5, 0}, {"Flower J7", j7, 0},
        {"Loupekine L1", l1, 0}, {"Loupekine L2", l2, 0},
        {"Goldberg G3", g3, 0},
    };
    for (auto& [nm, g, exp_k] : named) {
        auto f2s = get_two_factors(g);
        auto res = count_r4_kernels(f2s);
        assert(res.count >= 0 && res.count == exp_k);
        std::cout << "  " << std::left << std::setw(18) << nm << " | r4_kernels = " << res.count << "\n";
    }

    using SigKey = std::pair<int, std::vector<int>>;
    using BucketItem = std::pair<Graph, std::vector<int>>;
    std::map<SigKey, std::vector<BucketItem>> global_large;

    auto scan_dots = [&](const std::string& label, const Graph& g1, const Graph& g2,
                         const std::vector<int>& e2_indices, int exp_dist, int exp_hits,
                         bool add_to_global) {
        std::map<SigKey, std::vector<BucketItem>> buckets;
        int distinct = 0, hits = 0;
        for (int idx2 : e2_indices) {
            auto [x2, y2] = g2.edges[idx2];
            for (int i = 0; i < (int)g1.edges.size(); ++i) {
                for (int j = i + 1; j < (int)g1.edges.size(); ++j) {
                    auto [a, b] = g1.edges[i];
                    auto [c, d] = g1.edges[j];
                    if (a == c || a == d || b == c || b == d) continue;
                    for (int sab = 0; sab < 2; ++sab) {
                        for (int scd = 0; scd < 2; ++scd) {
                            Graph g = make_dot_product(g1, g1.edges[i], g1.edges[j], g2, x2, y2, sab, scd);
                            if (!is_simple_cubic(g)) continue;
                            auto [col, sig] = wl_vertex_colors(g);
                            SigKey key = {g.n, sig};
                            bool dup = false;
                            for (const auto& [pg, pcol] : buckets[key]) {
                                if (are_isomorphic(g, col, pg, pcol)) { dup = true; break; }
                            }
                            if (dup) continue;
                            auto f2s = get_two_factors(g);
                            if (!is_snark_from_f2s(f2s)) continue;
                            auto res = count_r4_kernels(f2s);
                            assert(res.count >= 0);
                            buckets[key].push_back({g, col});
                            distinct++;
                            if (res.count > 0) hits++;
                            if (add_to_global) {
                                bool gdup = false;
                                for (const auto& [pg, pcol] : global_large[key]) {
                                    if (are_isomorphic(g, col, pg, pcol)) { gdup = true; break; }
                                }
                                if (!gdup) global_large[key].push_back({g, col});
                            }
                        }
                    }
                }
            }
        }
        std::cout << "  " << std::left << std::setw(18) << label
                  << " | iso-distinct=" << std::setw(3) << distinct
                  << " | r4>0 hits=" << hits << "\n";
        assert(distinct == exp_dist && hits == exp_hits);
        return distinct;
    };

    std::vector<int> e2_all_b1(b1.edges.size()), e2_all_b2(b2.edges.size());
    std::iota(e2_all_b1.begin(), e2_all_b1.end(), 0);
    std::iota(e2_all_b2.begin(), e2_all_b2.end(), 0);

    scan_dots("P10 . P10 (n=18)", pet, pet, {0}, 2, 1, false);
    int fam_sum = 0;
    fam_sum += scan_dots("B1 . P10 (n=26)", b1, pet, {0}, 45, 0, true);
    fam_sum += scan_dots("B2 . P10 (n=26)", b2, pet, {0}, 71, 0, true);
    fam_sum += scan_dots("P10 . B1 (n=26)", pet, b1, e2_all_b1, 21, 0, true);
    fam_sum += scan_dots("P10 . B2 (n=26)", pet, b2, e2_all_b2, 32, 0, true);
    fam_sum += scan_dots("J5 . P10 (n=28)", j5, pet, {0}, 28, 0, true);
    fam_sum += scan_dots("L1 . P10 (n=30)", l1, pet, {0}, 48, 0, true);

    int union_cnt = 0;
    for (const auto& [k, vec] : global_large) union_cnt += (int)vec.size();
    std::cout << "  Six larger families: sum=" << fam_sum
              << ", cross-family distinct=" << union_cnt << ", r4>0 hits=0\n";
    assert(fam_sum == 245 && union_cnt == 185);
    std::cout << "  [PASS] Group 3 verified.\n\n";
}

// =============================================================================
// Group 4: Petersen g=2, Subspace Enumeration, Blanusa Spectra, Orbits & N_4
// =============================================================================

static std::vector<int> subspace_counts_in_f2_span(const Graph& g) {
    auto f2s = get_two_factors(g);
    std::vector<u64> rref_v, rref_c;
    std::vector<int> rref_p;
    for (u64 f : f2s) {
        u64 x = f, combo = 0;
        for (size_t i = 0; i < rref_v.size(); ++i) {
            if ((x >> rref_p[i]) & 1ULL) { x ^= rref_v[i]; combo ^= rref_c[i]; }
        }
        if (x != 0) {
            int p = ctz64(x);
            int idx = (int)rref_v.size();
            rref_v.push_back(x); rref_p.push_back(p); rref_c.push_back(combo ^ (1ULL << idx));
        }
    }
    int dim_span = (int)rref_v.size();
    assert(dim_span <= 12);
    int N = 1 << dim_span;
    std::vector<int> f2_c;
    for (u64 f : f2s) {
        u64 x = f, combo = 0;
        for (size_t i = 0; i < rref_v.size(); ++i) {
            if ((x >> rref_p[i]) & 1ULL) { x ^= rref_v[i]; combo ^= rref_c[i]; }
        }
        assert(x == 0);
        f2_c.push_back((int)combo);
    }
    std::vector<bool> forb(N, false);
    for (int a : f2_c) forb[a] = true;
    int L = (int)f2_c.size();
    for (int i = 0; i < L; ++i)
        for (int j = i + 1; j < L; ++j) {
            int xij = f2_c[i] ^ f2_c[j];
            for (int k = j + 1; k < L; ++k) forb[xij ^ f2_c[k]] = true;
        }
    std::vector<std::vector<int>> by_lsb(dim_span);
    for (int v = 1; v < N; ++v) {
        if (!forb[v]) by_lsb[__builtin_ctz(v)].push_back(v);
    }

    std::vector<int> counts(dim_span + 1, 0);
    counts[0] = 1;
    std::vector<int> basis;
    std::vector<int> span = {0};

    auto bt = [&](auto&& self, int min_lsb) -> void {
        int depth = (int)basis.size();
        for (int p = min_lsb; p < dim_span; ++p) {
            bool conflict = false;
            for (int b : basis) if ((b >> p) & 1) { conflict = true; break; }
            if (conflict) continue;
            for (int v : by_lsb[p]) {
                bool ok = true;
                for (int s : span) {
                    if (forb[s ^ v]) { ok = false; break; }
                }
                if (ok) {
                    counts[depth + 1]++;
                    basis.push_back(v);
                    size_t old_sz = span.size();
                    for (size_t t = 0; t < old_sz; ++t) span.push_back(span[t] ^ v);
                    self(self, p + 1);
                    span.resize(old_sz);
                    basis.pop_back();
                }
            }
        }
    };
    bt(bt, 0);
    return counts;
}

static std::tuple<std::map<int,int>, std::map<int,int>, std::vector<int>>
orientable_spectrum(const Graph& g, int collect_genus = -1) {
    int n = g.n, m = (int)g.edges.size();
    int dim_z1 = m - n + 1;
    auto f2s = get_two_factors(g);

    std::vector<u64> rref_v, rref_c;
    std::vector<int> rref_p;
    auto add_vec = [&](u64 x) -> bool {
        u64 combo = 0;
        for (size_t i = 0; i < rref_v.size(); ++i) {
            if ((x >> rref_p[i]) & 1ULL) { x ^= rref_v[i]; combo ^= rref_c[i]; }
        }
        if (x != 0) {
            int p = ctz64(x);
            int idx = (int)rref_v.size();
            rref_v.push_back(x); rref_p.push_back(p); rref_c.push_back(combo ^ (1ULL << idx));
            return true;
        }
        return false;
    };
    for (u64 f : f2s) add_vec(f);
    if ((int)rref_v.size() < dim_z1) {
        u64 c_odd = find_independent_odd_cycle(g, rref_v, rref_p);
        add_vec(c_odd);
    }
    assert((int)rref_v.size() == dim_z1);

    auto z1_coords = [&](u64 mask) -> int {
        u64 x = mask, combo = 0;
        for (size_t i = 0; i < rref_v.size(); ++i) {
            if ((x >> rref_p[i]) & 1ULL) { x ^= rref_v[i]; combo ^= rref_c[i]; }
        }
        assert(x == 0);
        return (int)combo;
    };

    std::vector<int> f2_z1;
    for (u64 f : f2s) f2_z1.push_back(z1_coords(f));
    std::vector<bool> forb(1 << dim_z1, false);
    for (int a : f2_z1) forb[a] = true;
    int L = (int)f2_z1.size();
    for (int i = 0; i < L; ++i)
        for (int j = i + 1; j < L; ++j) {
            int xij = f2_z1[i] ^ f2_z1[j];
            for (int k = j + 1; k < L; ++k) forb[xij ^ f2_z1[k]] = true;
        }

    std::vector<std::array<int, 3>> vd(n);
    std::vector<int> vcnt(n, 0);
    for (int idx = 0; idx < m; ++idx) {
        auto [u, v] = g.edges[idx];
        vd[u][vcnt[u]++] = 2 * idx;
        vd[v][vcnt[v]++] = 2 * idx + 1;
    }

    int next_d[64];
    std::map<int, int> sf_g, tot_g;
    std::vector<int> collected_bits;
    int face_z1[16];
    int span[1024];

    for (int bits = 0; bits < (1 << (n - 1)); ++bits) {
        for (int u = 0; u < n; ++u) {
            int d0 = vd[u][0], d1 = vd[u][1], d2 = vd[u][2];
            if (u > 0 && ((bits >> (u - 1)) & 1)) {
                next_d[d0] = d2; next_d[d2] = d1; next_d[d1] = d0;
            } else {
                next_d[d0] = d1; next_d[d1] = d2; next_d[d2] = d0;
            }
        }
        u64 vis = 0;
        int f_count = 0;
        for (int start = 0; start < 2 * m; ++start) {
            if (!((vis >> start) & 1ULL)) {
                int cur = start;
                u64 emask = 0;
                while (!((vis >> cur) & 1ULL)) {
                    vis |= (1ULL << cur);
                    emask ^= (1ULL << (cur >> 1));
                    cur = next_d[cur ^ 1];
                }
                face_z1[f_count++] = z1_coords(emask);
            }
        }
        int genus = (dim_z1 + 1 - f_count) / 2;
        tot_g[genus]++;
        int sp_sz = 1;
        span[0] = 0;
        bool bad = false;
        for (int fi = 0; fi < f_count - 1 && !bad; ++fi) {
            int fv = face_z1[fi];
            bool present = false;
            for (int t = 0; t < sp_sz; ++t) if (span[t] == fv) { present = true; break; }
            if (present) continue;
            int old_sz = sp_sz;
            for (int t = 0; t < old_sz; ++t) {
                int ne = span[t] ^ fv;
                if (forb[ne]) { bad = true; break; }
                span[sp_sz++] = ne;
            }
        }
        if (!bad) {
            sf_g[genus]++;
            if (collect_genus >= 0 && genus == collect_genus) collected_bits.push_back(bits);
        }
    }
    return {sf_g, tot_g, collected_bits};
}

static std::vector<int> rotation_orbit_sizes(const Graph& g, const std::vector<int>& rot_bits) {
    int n = g.n;
    std::vector<std::array<int, 3>> v_nbrs(n);
    std::vector<int> cnt(n, 0);
    for (auto [u, v] : g.edges) {
        v_nbrs[u][cnt[u]++] = v;
        v_nbrs[v][cnt[v]++] = u;
    }

    auto bits_to_rot = [&](int bits) {
        std::vector<std::array<int, 3>> rot(n);
        for (int u = 0; u < n; ++u) {
            int a = v_nbrs[u][0], b = v_nbrs[u][1], c = v_nbrs[u][2];
            if (u > 0 && ((bits >> (u - 1)) & 1)) rot[u] = {a, c, b};
            else rot[u] = {a, b, c};
        }
        return rot;
    };

    auto rot_to_bits = [&](const std::vector<std::array<int, 3>>& rot) -> int {
        int a0 = v_nbrs[0][0], b0 = v_nbrs[0][1], c0 = v_nbrs[0][2];
        int idx0 = (rot[0][0] == a0) ? 0 : (rot[0][1] == a0 ? 1 : 2);
        bool rev = !(rot[0][(idx0 + 1) % 3] == b0 && rot[0][(idx0 + 2) % 3] == c0);
        int bits = 0;
        for (int u = 1; u < n; ++u) {
            int au = v_nbrs[u][0], bu = v_nbrs[u][1], cu = v_nbrs[u][2];
            auto ru = rot[u];
            if (rev) std::swap(ru[1], ru[2]);
            int idx = (ru[0] == au) ? 0 : (ru[1] == au ? 1 : 2);
            if (ru[(idx + 1) % 3] == cu && ru[(idx + 2) % 3] == bu) {
                bits |= (1 << (u - 1));
            } else {
                assert(ru[(idx + 1) % 3] == bu && ru[(idx + 2) % 3] == cu);
            }
        }
        return bits;
    };

    auto auts = all_automorphisms(g);
    std::unordered_set<int> rot_set(rot_bits.begin(), rot_bits.end());
    std::unordered_set<int> seen;
    std::vector<int> orbit_sizes;
    for (int b : rot_bits) {
        if (seen.count(b)) continue;
        auto r = bits_to_rot(b);
        std::set<int> orb;
        for (const auto& perm : auts) {
            std::vector<std::array<int, 3>> nr(n);
            for (int u = 0; u < n; ++u) {
                nr[perm[u]] = {perm[r[u][0]], perm[r[u][1]], perm[r[u][2]]};
            }
            int nb = rot_to_bits(nr);
            assert(rot_set.count(nb));
            orb.insert(nb);
        }
        for (int x : orb) seen.insert(x);
        orbit_sizes.push_back((int)orb.size());
    }
    std::sort(orbit_sizes.begin(), orbit_sizes.end());
    return orbit_sizes;
}

static int verify_blanusa1_n4_impossible(const Graph& b1) {
    int n = b1.n, m = (int)b1.edges.size();
    auto f2s = get_two_factors(b1);
    auto r4 = count_r4_kernels(f2s);
    assert(r4.count == 2);
    u64 c_odd = find_independent_odd_cycle(b1, r4.rref_v, r4.rref_p);
    std::vector<u64> z1_basis = r4.basis;
    z1_basis.push_back(c_odd);

    auto coords_to_mask = [&](int c) -> u64 {
        u64 mask = 0;
        for (int i = 0; i < 10; ++i) if ((c >> i) & 1) mask ^= z1_basis[i];
        return mask;
    };

    auto is_connected = [&](u64 mask) -> bool {
        if (!mask) return true;
        std::vector<std::vector<int>> ladj(n);
        int start = -1, vcnt = 0;
        std::vector<bool> active(n, false);
        for (int i = 0; i < m; ++i) {
            if ((mask >> i) & 1ULL) {
                auto [u, v] = b1.edges[i];
                ladj[u].push_back(v); ladj[v].push_back(u);
                if (!active[u]) { active[u] = true; vcnt++; start = u; }
                if (!active[v]) { active[v] = true; vcnt++; }
            }
        }
        std::vector<bool> vis(n, false);
        std::queue<int> q;
        q.push(start); vis[start] = true; int seen = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : ladj[u]) if (!vis[v]) { vis[v] = true; seen++; q.push(v); }
        }
        return seen == vcnt;
    };

    struct VecInfo { int ml, w, c; u64 em; };
    int total_hits = 0;
    for (const auto& vmap : r4.sols) {
        for (int odd_val = 0; odd_val < 16; ++odd_val) {
            std::vector<VecInfo> vecs;
            vecs.reserve(63);
            for (int c = 1; c < 1024; ++c) {
                int acc = 0, mm = c & 0x1FF;
                while (mm) {
                    int b = __builtin_ctz(mm);
                    acc ^= vmap[b];
                    mm &= mm - 1;
                }
                int is_odd = (c >> 9) & 1;
                if ((is_odd == 0 && acc == 0) || (is_odd == 1 && acc == odd_val)) {
                    u64 em = coords_to_mask(c);
                    int w = popcnt64(em);
                    int ml = is_connected(em) ? w : (w + 2);
                    vecs.push_back({ml, w, c, em});
                }
            }
            assert(vecs.size() == 63);
            std::sort(vecs.begin(), vecs.end(), [](const VecInfo& a, const VecInfo& b) {
                return std::tie(a.ml, a.w, a.c) < std::tie(b.ml, b.w, b.c);
            });
            int min7 = 0;
            for (int i = 0; i < 7; ++i) min7 += vecs[i].ml;
            if (min7 > 54) continue;

            std::unordered_map<u64, int> em_to_idx;
            for (int i = 0; i < 63; ++i) em_to_idx[vecs[i].em] = i;

            int chosen[6];
            auto bt = [&](auto&& self, int start, int depth, u64 once, u64 twice, int sum_len) -> void {
                if (depth == 6) {
                    auto it = em_to_idx.find(once);
                    if (it != em_to_idx.end()) {
                        int idx7 = it->second;
                        if (idx7 > chosen[5] && (once & twice) == 0 && sum_len + vecs[idx7].ml <= 54) {
                            std::vector<u64> cs(6);
                            for (int t = 0; t < 6; ++t) cs[t] = (u64)vecs[chosen[t]].c;
                            if (gf2_rank(cs, 10) == 6) total_hits++;
                        }
                    }
                    return;
                }
                int rem_slots = 7 - depth;
                for (int i = start; i <= 63 - rem_slots; ++i) {
                    int lb = sum_len + vecs[i].ml;
                    for (int t = 1; t < rem_slots; ++t) lb += vecs[i + t].ml;
                    if (lb > 54) break;
                    u64 em = vecs[i].em;
                    if ((em & twice) != 0) continue;
                    chosen[depth] = i;
                    self(self, i + 1, depth + 1, once ^ em, twice | (once & em), sum_len + vecs[i].ml);
                }
            };
            bt(bt, 0, 0, 0, 0, 0);
        }
    }
    return total_hits;
}

static void verify_group4() {
    std::cout << "=== Group 4: Petersen g=2, Subspace Enumeration, Blanusa Spectra, Orbits & N_4 ===\n";
    Graph pet = make_petersen();
    Graph b1 = make_dot_product(pet, {0,1}, {7,9}, pet, 0, 1);
    Graph b2 = make_dot_product(pet, {0,1}, {2,3}, pet, 0, 1);

    auto [sf_p, tot_p, _p] = orientable_spectrum(pet);
    assert(tot_p[2] == 332 && sf_p[2] == 120);
    std::cout << "  Petersen P10 orientable SF: g=1: 0/20, g=2: " << sf_p[2] << "/" << tot_p[2]
              << ", g=3: " << sf_p[3] << "/" << tot_p[3] << "\n";

    auto sub1 = subspace_counts_in_f2_span(b1);
    auto sub2 = subspace_counts_in_f2_span(b2);
    assert((std::vector<int>(sub1.begin(), sub1.begin() + 7) == std::vector<int>{1, 59, 289, 296, 61, 2, 0}));
    assert((std::vector<int>(sub2.begin(), sub2.begin() + 7) == std::vector<int>{1, 68, 201, 65, 4, 0, 0}));
    std::cout << "  Blanusa 1 Forb-free subspaces (dim 0..6): [1, 59, 289, 296, 61, 2, 0] -> r_sf = 4\n";
    std::cout << "  Blanusa 2 Forb-free subspaces (dim 0..6): [1, 68, 201, 65, 4, 0, 0] -> r_sf = 5\n";

    auto [sf1, tot1, b1_g3] = orientable_spectrum(b1, 3);
    assert((tot1 == std::map<int,int>{{2,432},{3,17296},{4,85696},{5,27648}}));
    assert((sf1  == std::map<int,int>{{3,24},{4,9872},{5,27648}}));
    std::cout << "  Blanusa 1 orientable SF: g=2: 0/432, g=3: 24/17296, g=4: 9872/85696, g=5: 27648/27648\n";

    auto orbits1 = rotation_orbit_sizes(b1, b1_g3);
    assert((orbits1 == std::vector<int>{4, 4, 4, 4, 8}));
    std::cout << "  Blanusa 1 Aut(B1) orbits on the 24 favourable g=3 rotations: [4, 4, 4, 4, 8] (5 orbits)\n";

    auto [sf2, tot2, _2] = orientable_spectrum(b2);
    assert((tot2 == std::map<int,int>{{1,4},{2,588},{3,18608},{4,85760},{5,26112}}));
    assert((sf2  == std::map<int,int>{{4,11506},{5,26112}}));
    std::cout << "  Blanusa 2 orientable SF: g=1: 0/4, g=2: 0/588, g=3: 0/18608, g=4: 11506/85760, g=5: 26112/26112\n";

    int n4_hits = verify_blanusa1_n4_impossible(b1);
    std::cout << "  Blanusa 1 valid 7-face F_2-boundary tuples across all 32 r=4 subspaces: " << n4_hits << "\n";
    assert(n4_hits == 0);
    std::cout << "  [PASS] Group 4 verified.\n\n";
}

// =============================================================================
// Group 5: Flower Snark J_k Semigroup Fixed-Point Proof (All Odd k >= 5)
// =============================================================================

using BoolMat = std::array<u32, 27>;

static void verify_group5() {
    std::cout << "=== Group 5: Flower Snark J_k Semigroup Fixed-Point Proof (All Odd k >= 5) ===\n";
    std::array<std::array<int, 3>, 27> triples;
    std::array<int, 27> sums;
    std::array<int, 27> tau_idx;

    int idx = 0;
    for (int a = 1; a <= 3; ++a)
        for (int b = 1; b <= 3; ++b)
            for (int c = 1; c <= 3; ++c) {
                triples[idx] = {a, b, c};
                sums[idx] = a ^ b ^ c;
                idx++;
            }
    auto tau_v = [](int x) { return x == 2 ? 3 : (x == 3 ? 2 : x); };
    for (int i = 0; i < 27; ++i) {
        int ta = tau_v(triples[i][0]), tb = tau_v(triples[i][1]), tc = tau_v(triples[i][2]);
        tau_idx[i] = (ta - 1) * 9 + (tb - 1) * 3 + (tc - 1);
    }

    std::array<BoolMat, 4> M{};
    for (int u = 0; u < 4; ++u) {
        for (int i = 0; i < 27; ++i) {
            u32 mask = 0;
            for (int j = 0; j < 27; ++j) {
                if (sums[j] == u &&
                    triples[i][0] != triples[j][0] &&
                    triples[i][1] != triples[j][1] &&
                    triples[i][2] != triples[j][2]) {
                    mask |= (1U << j);
                }
            }
            M[u][i] = mask;
        }
    }

    auto mul = [](const BoolMat& A, const BoolMat& B) -> BoolMat {
        BoolMat C{};
        for (int i = 0; i < 27; ++i) {
            u32 row = A[i], acc = 0;
            while (row) {
                int k = __builtin_ctz(row);
                acc |= B[k];
                row &= row - 1;
            }
            C[i] = acc;
        }
        return C;
    };

    auto has_twisted_trace = [&](const BoolMat& P) -> bool {
        for (int i = 0; i < 27; ++i)
            if ((P[i] >> tau_idx[i]) & 1U) return true;
        return false;
    };

    // Sharpness at k = 3
    int cov3 = 0;
    for (int z0 = 0; z0 < 4; ++z0)
        for (int z1 = 0; z1 < 4; ++z1)
            for (int z2 = 0; z2 < 4; ++z2) {
                if (z0 == 0 && z1 == 0 && z2 == 0) continue;
                if (has_twisted_trace(mul(mul(M[z0], M[z1]), M[z2]))) cov3++;
            }
    std::cout << "  Sharpness check at k=3: " << cov3 << " / 63 nonzero vectors covered\n";
    assert(cov3 == 54);
    assert(!has_twisted_trace(mul(mul(M[0], M[1]), M[1]))); // (0,1,1) uncovered

    // Precompute 16 pair matrices
    std::vector<std::tuple<int, int, BoolMat>> P2;
    for (int u = 0; u < 4; ++u)
        for (int v = 0; v < 4; ++v)
            P2.push_back({u, v, mul(M[u], M[v])});

    using State = std::pair<BoolMat, bool>;
    auto step2 = [&](const std::set<State>& cur) {
        std::set<State> nxt;
        for (const auto& [mat, hnz] : cur) {
            for (const auto& [u, v, pm] : P2) {
                nxt.insert({mul(mat, pm), hnz || (u > 0) || (v > 0)});
            }
        }
        return nxt;
    };

    std::set<State> len1;
    for (int u = 0; u < 4; ++u) len1.insert({M[u], u > 0});
    auto len5 = step2(step2(len1));
    assert(len5.size() == 185);

    std::set<State> visited = len5;
    std::queue<State> q;
    for (const auto& st : len5) q.push(st);
    while (!q.empty()) {
        auto [mat, hnz] = q.front(); q.pop();
        for (const auto& [u, v, pm] : P2) {
            State nst = {mul(mat, pm), hnz || (u > 0) || (v > 0)};
            if (visited.insert(nst).second) q.push(nst);
        }
    }

    int nz_cnt = 0, z_cnt = 0, failures = 0;
    for (const auto& [mat, hnz] : visited) {
        if (hnz) {
            nz_cnt++;
            if (!has_twisted_trace(mat)) failures++;
        } else {
            z_cnt++;
            assert(!has_twisted_trace(mat)); // all-zero word has zero twisted trace
        }
    }
    std::cout << "  Odd k >= 5 semigroup closure: " << nz_cnt
              << " nonzero-word matrices, " << z_cnt
              << " zero-word matrix, failures = " << failures << "\n";
    assert(nz_cnt == 316 && z_cnt == 1 && failures == 0);
    std::cout << "  [PASS] Group 5 verified.\n\n";
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    verify_group1();
    verify_group2();
    verify_group3();
    verify_group4();
    verify_group5();
    auto t1 = std::chrono::steady_clock::now();
    double secs = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "ALL 5 C++17 VERIFICATION GROUPS PASSED in "
              << std::fixed << std::setprecision(3) << secs << "s.\n";
    return 0;
}
