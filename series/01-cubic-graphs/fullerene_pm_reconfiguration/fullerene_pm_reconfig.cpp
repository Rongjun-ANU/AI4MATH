// fullerene_pm_reconfig.cpp
// Authors: Gemini 4 Neon, GPT 6.3 Astra and Igniz
//
// Exact C++17 engine for:
//   "Exact Alternating-Cycle Reconfiguration Thresholds for Perfect Matchings
//    of Fullerene Nanotubes"
//
// Computes and verifies:
//   1. Exhaustive perfect matching enumeration |PM(G)| (exact 128-bit edge bitsets).
//   2. Explicit girth >= 5 check (no 4-cycles) and 3-regularity / edge-limit guards.
//   3. Bipartite-belt axial dimer-flux conservation Phi(M) across all horizontal cuts.
//   4. Component profile up to resolution of all thresholds or max_L.
//   5. Exact global connectivity threshold L_conn(G), minimum inter-sector tunneling
//      length L_cross, and exact intra-sector thresholds L_intra(Phi) (continuing
//      until all sectors resolve or max_L is reached, signaling unresolved sectors).
//   6. Built-in --self-test suite checking all eleven numerical profiles (always active,
//      even when compiled with -DNDEBUG).
//
// Build: g++ -O3 -std=c++17 -Wall -Wextra fullerene_pm_reconfig.cpp -o fullerene_pm_reconfig
// Run:   ./fullerene_pm_reconfig --self-test

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

#define REQUIRE(cond, msg)                                                     \
    do {                                                                       \
        if (!(cond)) {                                                         \
            cerr << "[FATAL CHECK FAILED] " << (msg)                           \
                 << " (line " << __LINE__ << ")\n";                            \
            exit(1);                                                           \
        }                                                                      \
    } while (0)

using Mask = unsigned __int128;

struct MaskHash {
    size_t operator()(Mask x) const noexcept {
        uint64_t lo = static_cast<uint64_t>(x);
        uint64_t hi = static_cast<uint64_t>(x >> 64);
        lo ^= hi + 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
        return static_cast<size_t>(lo);
    }
};

struct Graph {
    string name;
    int n = 0;
    vector<pair<int, int>> edges;
    vector<vector<pair<int, int>>> adj;
    vector<vector<int>> cuts; // Horizontal cut edge-index lists for nanotubes

    void finalize() {
        REQUIRE(edges.size() <= 128, "Edge count exceeds 128-bit Mask capacity");
        adj.assign(n, {});
        for (int i = 0; i < static_cast<int>(edges.size()); ++i) {
            int u = edges[i].first, v = edges[i].second;
            REQUIRE(u >= 0 && u < n && v >= 0 && v < n && u != v, "Invalid edge endpoint");
            adj[u].push_back({v, i});
            adj[v].push_back({u, i});
        }
        for (int u = 0; u < n; ++u) {
            REQUIRE(adj[u].size() == 3, "Graph is not 3-regular");
        }
        // Verify simplicity (no multi-edges) and girth >= 5 (no 3- or 4-cycles)
        vector<int> dist(n, -1);
        vector<int> parent(n, -1);
        vector<int> q;
        q.reserve(n);
        int girth = n + 1;
        for (int s = 0; s < n; ++s) {
            fill(dist.begin(), dist.end(), -1);
            fill(parent.begin(), parent.end(), -1);
            q.clear();
            dist[s] = 0;
            q.push_back(s);
            for (size_t qi = 0; qi < q.size(); ++qi) {
                int u = q[qi];
                for (auto [v, ei] : adj[u]) {
                    (void)ei;
                    if (dist[v] == -1) {
                        dist[v] = dist[u] + 1;
                        parent[v] = u;
                        q.push_back(v);
                    } else if (parent[u] != v) {
                        girth = min(girth, dist[u] + dist[v] + 1);
                    }
                }
            }
        }
        REQUIRE(girth >= 5, "Graph has girth < 5 (contains a 3- or 4-cycle)");
    }
};

// Build capped (p, 0) nanotube fullerene G_{p,k} (p=5 -> C_{10k}, p=6 -> C_{12k}), k >= 2.
Graph build_nanotube(int p, int k) {
    REQUIRE((p == 5 || p == 6) && k >= 2, "Invalid nanotube parameters");
    Graph g;
    g.name = "G_{" + to_string(p) + "," + to_string(k) + "} (|V|=" + to_string(2 * p * k) + ")";
    g.n = 2 * p * k;
    // Top p-cycle cap: vertices 0 .. p-1
    for (int i = 0; i < p; ++i) g.edges.push_back({i, (i + 1) % p});
    // Cut 0: top cap to layer 0 Black vertices v^{(0)}_i = p + 2i
    vector<int> c0;
    for (int i = 0; i < p; ++i) {
        c0.push_back(static_cast<int>(g.edges.size()));
        g.edges.push_back({i, p + 2 * i});
    }
    g.cuts.push_back(c0);
    // Bipartite belt: k-1 layers of C_{2p} cycles
    for (int r = 0; r < k - 1; ++r) {
        int b = p + 2 * p * r;
        for (int j = 0; j < 2 * p; ++j) {
            g.edges.push_back({b + j, b + (j + 1) % (2 * p)});
        }
        if (r < k - 2) {
            int nb = p + 2 * p * (r + 1);
            vector<int> cr;
            for (int i = 0; i < p; ++i) {
                cr.push_back(static_cast<int>(g.edges.size()));
                g.edges.push_back({b + 2 * i + 1, nb + 2 * i});
            }
            g.cuts.push_back(cr);
        }
    }
    // Cut k-1: last layer White vertices w^{(k-2)}_i to bottom p-cycle cap z_i
    int lb = p + 2 * p * (k - 2);
    int zb = p + 2 * p * (k - 1);
    vector<int> clast;
    for (int i = 0; i < p; ++i) {
        clast.push_back(static_cast<int>(g.edges.size()));
        g.edges.push_back({lb + 2 * i + 1, zb + i});
    }
    g.cuts.push_back(clast);
    for (int i = 0; i < p; ++i) g.edges.push_back({zb + i, zb + (i + 1) % p});
    g.finalize();
    return g;
}

// Build C_28(T_d): 4 tetrahedral apices + 4 disjoint hexagons = 28 vertices, 12 pentagons, 4 hexagons.
Graph build_C28_Td() {
    Graph g;
    g.name = "C_28(T_d)";
    g.n = 28;
    const int face_verts[4][3] = {
        {1, 2, 3},
        {0, 3, 2},
        {0, 1, 3},
        {0, 2, 1}
    };
    int edge_port[4][4] = {};
    for (int f = 0; f < 4; ++f) {
        int base = 4 + 6 * f;
        for (int j = 0; j < 6; ++j) g.edges.push_back({base + j, base + (j + 1) % 6});
        int x = face_verts[f][0], y = face_verts[f][1], z = face_verts[f][2];
        g.edges.push_back({base + 0, x});
        g.edges.push_back({base + 2, y});
        g.edges.push_back({base + 4, z});
        edge_port[f][z] = base + 1;
        edge_port[f][x] = base + 3;
        edge_port[f][y] = base + 5;
    }
    for (int f = 0; f < 4; ++f) {
        for (int h = f + 1; h < 4; ++h) {
            g.edges.push_back({edge_port[f][h], edge_port[h][f]});
        }
    }
    g.finalize();
    return g;
}

// Build Buckminsterfullerene C_60(I_h) = truncated icosahedron.
Graph build_C60_Ih() {
    vector<pair<int, int>> ico_e;
    for (int i = 0; i < 5; ++i) {
        ico_e.push_back({0, 1 + i});
        ico_e.push_back({1 + i, 1 + (i + 1) % 5});
        ico_e.push_back({1 + i, 6 + i});
        ico_e.push_back({1 + (i + 1) % 5, 6 + i});
        ico_e.push_back({6 + i, 6 + (i + 1) % 5});
        ico_e.push_back({6 + i, 11});
    }
    vector<vector<int>> cyc(12);
    cyc[0] = {1, 2, 3, 4, 5};
    for (int i = 0; i < 5; ++i) {
        int ip = (i + 1) % 5, im = (i + 4) % 5;
        cyc[1 + i] = {0, 1 + im, 6 + im, 6 + i, 1 + ip};
        cyc[6 + i] = {1 + i, 1 + ip, 6 + ip, 11, 6 + im};
    }
    cyc[11] = {6, 10, 9, 8, 7};
    map<pair<int, int>, int> vid;
    int id = 0;
    for (int u = 0; u < 12; ++u)
        for (int v : cyc[u])
            vid[{u, v}] = id++;

    Graph g;
    g.name = "C_60(I_h)";
    g.n = 60;
    for (int u = 0; u < 12; ++u) {
        for (int i = 0; i < 5; ++i) {
            g.edges.push_back({vid[{u, cyc[u][i]}], vid[{u, cyc[u][(i + 1) % 5]}]});
        }
    }
    for (auto [u, v] : ico_e) {
        g.edges.push_back({vid[{u, v}], vid[{v, u}]});
    }
    g.finalize();
    return g;
}

vector<Mask> enum_perfect_matchings(const Graph& g) {
    vector<Mask> pms;
    vector<bool> used(g.n, false);
    auto bt = [&](auto& self, int v, Mask mask) -> void {
        while (v < g.n && used[v]) ++v;
        if (v == g.n) {
            pms.push_back(mask);
            return;
        }
        used[v] = true;
        for (auto [u, ei] : g.adj[v]) {
            if (!used[u]) {
                used[u] = true;
                self(self, v + 1, mask | (static_cast<Mask>(1) << ei));
                used[u] = false;
            }
        }
        used[v] = false;
    };
    bt(bt, 0, 0);
    return pms;
}

struct ReconfigResult {
    string name;
    int n = 0;
    int m_edges = 0;
    int num_pms = 0;
    int L_conn = -1;
    int min_cross_L = -1;
    map<int, int> flux_counts;
    map<int, int> intra_L; // -1 if unresolved within max_L
    map<int, int> comp_profile; // L -> #components
    vector<map<int, int>> c24_L10_components; // Optional diagnostic for G_{6,2} at L=10
};

ReconfigResult analyze_graph(const Graph& g, int max_L) {
    ReconfigResult res;
    res.name = g.name;
    res.n = g.n;
    res.m_edges = static_cast<int>(g.edges.size());

    auto pms = enum_perfect_matchings(g);
    int m = static_cast<int>(pms.size());
    res.num_pms = m;
    REQUIRE(m > 0, "Graph has no perfect matchings");

    unordered_map<Mask, int, MaskHash> pm_idx;
    pm_idx.reserve(m * 2);
    for (int i = 0; i < m; ++i) pm_idx[pms[i]] = i;
    REQUIRE(static_cast<int>(pm_idx.size()) == m, "Duplicate perfect matching enumerated");

    vector<int> flux(m, -1);
    if (!g.cuts.empty()) {
        for (int i = 0; i < m; ++i) {
            int f0 = -1;
            for (const auto& cut : g.cuts) {
                int f = 0;
                for (int ei : cut) f += static_cast<int>((pms[i] >> ei) & 1);
                if (f0 == -1) f0 = f;
                else REQUIRE(f == f0, "Dimer flux conservation violated");
            }
            flux[i] = f0;
            res.flux_counts[f0]++;
        }
    }

    // Precompute match-partner tables
    vector<vector<int>> partners(m, vector<int>(g.n, -1));
    vector<vector<int>> partner_es(m, vector<int>(g.n, -1));
    for (int idx = 0; idx < m; ++idx) {
        Mask pm = pms[idx];
        for (int u = 0; u < g.n; ++u) {
            for (auto [v, ei] : g.adj[u]) {
                if ((pm >> ei) & 1) {
                    partners[idx][u] = v;
                    partner_es[idx][u] = ei;
                    break;
                }
            }
            REQUIRE(partners[idx][u] != -1, "Vertex unmatched in enumerated matching");
        }
    }

    // Global DSU + per-flux-sector DSU
    vector<int> parent(m), fparent(m);
    iota(parent.begin(), parent.end(), 0);
    iota(fparent.begin(), fparent.end(), 0);
    auto find_u = [](vector<int>& p, int x) {
        while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; }
        return x;
    };

    int comps = m;
    map<int, int> fcomps = res.flux_counts;
    int unresolved_sectors = 0;
    for (auto [f, cnt] : fcomps) {
        if (cnt == 1) {
            res.intra_L[f] = 0;
        } else {
            res.intra_L[f] = -1;
            ++unresolved_sectors;
        }
    }

    // Girth >= 5 guarantees no 4-cycles, so c(G; 4) = |PM(G)|.
    res.comp_profile[4] = comps;

    vector<bool> vis(g.n, false);
    for (int target_L = 6; target_L <= max_L && (comps > 1 || unresolved_sectors > 0); target_L += 2) {
        for (int idx = 0; idx < m; ++idx) {
            const auto& partner = partners[idx];
            const auto& partner_e = partner_es[idx];
            Mask pm = pms[idx];
            for (int s = 0; s < g.n; ++s) {
                vis[s] = true;
                auto dfs = [&](auto& self, int curr, int len, Mask xmask) -> void {
                    if (len + 2 == target_L) {
                        for (auto [v, ei] : g.adj[curr]) {
                            if (v == partner[s] && ei != partner_e[curr]) {
                                Mask full = xmask | (static_cast<Mask>(1) << ei) | (static_cast<Mask>(1) << partner_e[s]);
                                auto it = pm_idx.find(pm ^ full);
                                REQUIRE(it != pm_idx.end(), "Flipped mask not found in PM table");
                                int nbr = it->second;
                                int ri = find_u(parent, idx), rj = find_u(parent, nbr);
                                if (ri != rj) { parent[ri] = rj; --comps; }
                                if (!g.cuts.empty()) {
                                    if (flux[idx] != flux[nbr]) {
                                        if (res.min_cross_L == -1) res.min_cross_L = target_L;
                                    } else {
                                        int fi = find_u(fparent, idx), fj = find_u(fparent, nbr);
                                        if (fi != fj) {
                                            fparent[fi] = fj;
                                            int f = flux[idx];
                                            if (--fcomps[f] == 1 && res.intra_L[f] == -1) {
                                                res.intra_L[f] = target_L;
                                                --unresolved_sectors;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        return;
                    }
                    for (auto [v, ei] : g.adj[curr]) {
                        if (v < s || ei == partner_e[curr] || v == partner[s] || vis[v]) continue;
                        int w = partner[v];
                        if (w < s || vis[w]) continue;
                        vis[v] = vis[w] = true;
                        self(self, w, len + 2, xmask | (static_cast<Mask>(1) << ei) | (static_cast<Mask>(1) << partner_e[v]));
                        vis[v] = vis[w] = false;
                    }
                };
                dfs(dfs, s, 0, 0);
                vis[s] = false;
            }
        }
        res.comp_profile[target_L] = comps;
        if (comps == 1 && res.L_conn == -1) res.L_conn = target_L;

        // Record exact component flux composition for G_{6,2} (C_24) at L=10
        if (g.n == 24 && !g.cuts.empty() && target_L == 10) {
            map<int, map<int, int>> by_root;
            for (int i = 0; i < m; ++i) {
                by_root[find_u(parent, i)][flux[i]]++;
            }
            for (auto& [rt, mp] : by_root) {
                (void)rt;
                res.c24_L10_components.push_back(mp);
            }
        }
    }
    return res;
}

void print_result(const ReconfigResult& r) {
    cout << left << setw(20) << r.name
         << " |V|=" << setw(2) << r.n
         << " |PM|=" << setw(6) << r.num_pms
         << " L_conn=" << (r.L_conn == -1 ? "UNRESOLVED" : to_string(r.L_conn));
    if (!r.flux_counts.empty()) {
        cout << " L_cross=" << (r.min_cross_L == -1 ? "UNRESOLVED" : to_string(r.min_cross_L))
             << " sectors={";
        bool first = true;
        for (auto [f, c] : r.flux_counts) {
            if (!first) cout << ", ";
            first = false;
            cout << f << ":" << c;
            int il = r.intra_L.at(f);
            if (il == -1) cout << "(UNRESOLVED)";
            else cout << "(L=" << il << ")";
        }
        cout << "}";
    }
    cout << " profile=[";
    bool first = true;
    for (auto [L, c] : r.comp_profile) {
        if (!first) cout << ", ";
        first = false;
        cout << L << ":" << c;
    }
    cout << "]\n";
}

void check_profile(int p, int k, const ReconfigResult& r) {
    // Every even L from four through the global threshold, inclusive.
    static const map<pair<int,int>, vector<int>> expected = {
        {{5,2}, {36, 36, 1}},
        {{5,3}, {151, 61, 3, 3, 1}},
        {{5,4}, {701, 91, 8, 8, 8, 3, 1}},
        {{5,5}, {3376, 121, 4, 4, 4, 3, 3, 3, 1}},
        {{5,6}, {16501, 151, 4, 4, 4, 3, 3, 3, 3, 3, 1}},
        {{6,2}, {54, 48, 4, 4, 1}},
        {{6,3}, {272, 110, 8, 8, 1}},
        {{6,4}, {1782, 174, 12, 12, 4, 4, 1}},
        {{6,5}, {12740, 248, 26, 26, 10, 10, 10, 4, 1}}
    };
    const auto& row = expected.at({p,k});
    REQUIRE(r.n == 2*p*k, "Tube order mismatch");
    REQUIRE(r.comp_profile.size() == row.size(), "Unexpected profile length");
    for (size_t i = 0; i < row.size(); ++i) {
        REQUIRE(r.comp_profile.at(4 + 2*static_cast<int>(i)) == row[i],
                "Component profile mismatch");
    }
    REQUIRE(r.flux_counts.size() == static_cast<size_t>(p/2+1)
            && r.intra_L.size() == r.flux_counts.size(), "Unexpected sector keys");
}

int main(int argc, char** argv) {
    bool self_test = (argc > 1 && string(argv[1]) == "--self-test");
    cout << "=== Fullerene Perfect-Matching Reconfiguration Exact C++17 Census ===\n";
    cout << "Authors: Gemini 4 Neon, GPT 6.3 Astra and Igniz\n\n";

    // 1. 5-fold nanotubes G_{5,k}, k = 2..6
    const int exp_M5[7]   = {0, 0, 36, 151, 701, 3376, 16501};
    const int exp_c6_5[7] = {0, 0, 36, 61, 91, 121, 151};
    const int exp_f3_5[7] = {0, 0, 10, 25, 75, 250, 875};
    for (int k = 2; k <= 6; ++k) {
        auto r = analyze_graph(build_nanotube(5, k), 4 * k);
        print_result(r);
        if (self_test) {
            check_profile(5, k, r);
            REQUIRE(r.num_pms == exp_M5[k], "G_{5,k} |PM| mismatch");
            REQUIRE(r.L_conn == 4 * k, "G_{5,k} L_conn mismatch");
            REQUIRE(r.min_cross_L == 4 * k, "G_{5,k} L_cross mismatch");
            REQUIRE(r.comp_profile.at(6) == exp_c6_5[k], "G_{5,k} c(G;6) mismatch");
            int pow5 = 1;
            for (int t = 0; t < k; ++t) pow5 *= 5;
            REQUIRE(r.flux_counts.at(1) == pow5, "G_{5,k} Phi=1 count mismatch");
            REQUIRE(r.flux_counts.at(3) == exp_f3_5[k], "G_{5,k} Phi=3 count mismatch");
            REQUIRE(r.flux_counts.at(5) == 1, "G_{5,k} Phi=5 count mismatch");
            REQUIRE(r.intra_L.at(1) == 8, "G_{5,k} L_intra(1) mismatch");
            REQUIRE(r.intra_L.at(3) == (k < 4 ? 8 : 14), "G_{5,k} L_intra(3) mismatch");
            REQUIRE(r.intra_L.at(5) == 0, "G_{5,k} L_intra(5) mismatch");
        }
    }

    // 2. 6-fold nanotubes G_{6,k}, k = 2..5
    const int exp_M6[6]   = {0, 0, 54, 272, 1782, 12740};
    const int exp_c6_6[6] = {0, 0, 48, 110, 174, 248};
    const int exp_f2_6[6] = {0, 0, 33, 225, 1665, 12417};
    const int exp_f4_6[6] = {0, 0, 12, 30, 84, 258};
    for (int k = 2; k <= 5; ++k) {
        int lim = max(12, 4 * k);
        auto r = analyze_graph(build_nanotube(6, k), lim);
        print_result(r);
        if (self_test) {
            check_profile(6, k, r);
            REQUIRE(r.num_pms == exp_M6[k], "G_{6,k} |PM| mismatch");
            REQUIRE(r.L_conn == lim, "G_{6,k} L_conn mismatch");
            REQUIRE(r.min_cross_L == 4 * k, "G_{6,k} L_cross mismatch");
            REQUIRE(r.comp_profile.at(6) == exp_c6_6[k], "G_{6,k} c(G;6) mismatch");
            REQUIRE(r.flux_counts.at(0) == (1 << (k + 1)), "G_{6,k} Phi=0 count mismatch");
            REQUIRE(r.flux_counts.at(2) == exp_f2_6[k], "G_{6,k} Phi=2 count mismatch");
            REQUIRE(r.flux_counts.at(4) == exp_f4_6[k], "G_{6,k} Phi=4 count mismatch");
            REQUIRE(r.flux_counts.at(6) == 1, "G_{6,k} Phi=6 count mismatch");
            REQUIRE(r.intra_L.at(0) == 12, "G_{6,k} L_intra(0) mismatch");
            REQUIRE(r.intra_L.at(2) == 12, "G_{6,k} L_intra(2) mismatch");
            REQUIRE(r.intra_L.at(4) == (k < 5 ? 8 : 18), "G_{6,k} L_intra(4) mismatch");
            REQUIRE(r.intra_L.at(6) == 0, "G_{6,k} L_intra(6) mismatch");
            if (k == 2) {
                // Verify G_{6,2} L=10 component structure: 1 giant (51) + 3 singleton Phi=2
                REQUIRE(r.c24_L10_components.size() == 4, "G_{6,2} L=10 should have 4 components");
                int single_phi2 = 0, giant = 0;
                for (const auto& mp : r.c24_L10_components) {
                    int sz = 0;
                    for (auto [f, c] : mp) { (void)f; sz += c; }
                    if (sz == 1) {
                        REQUIRE(mp.size() == 1 && mp.count(2) == 1 && mp.at(2) == 1,
                                "G_{6,2} singleton component must be Phi=2");
                        ++single_phi2;
                    } else if (sz == 51) {
                        REQUIRE(mp.at(0) == 8 && mp.at(2) == 30 && mp.at(4) == 12 && mp.at(6) == 1,
                                "G_{6,2} giant component composition mismatch");
                        ++giant;
                    } else {
                        REQUIRE(false, "Unexpected G_{6,2} component size at L=10");
                    }
                }
                REQUIRE(giant == 1 && single_phi2 == 3, "G_{6,2} L=10 counts mismatch");
            }
        }
    }

    // 3. Non-nanotube benchmark fullerenes: C_28(T_d) and Buckminsterfullerene C_60(I_h)
    auto r28 = analyze_graph(build_C28_Td(), 16);
    print_result(r28);
    auto r60 = analyze_graph(build_C60_Ih(), 16);
    print_result(r60);

    if (self_test) {
        const map<int, int> exp_p28 = {{4, 75}, {6, 51}, {8, 4}, {10, 4}, {12, 1}};
        const map<int, int> exp_p60 = {{4, 12500}, {6, 583}, {8, 583}, {10, 583}, {12, 1}};
        REQUIRE(r28.n == 28 && r28.num_pms == 75 && r28.L_conn == 12 && r28.comp_profile == exp_p28,
                "C_28(T_d) profile mismatch");
        REQUIRE(r60.n == 60 && r60.num_pms == 12500 && r60.L_conn == 12 && r60.comp_profile == exp_p60,
                "C_60(I_h) profile mismatch");
        cout << "\n[SELF-TEST PASSED] All 11 graphs, full profiles, exact sector counts, "
                "and exact intra-sector thresholds verified.\n";
    }
    return 0;
}
