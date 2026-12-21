// snark_5cdc_reconfig.cpp
// Authors: Gemini 4 Neon, GPT 6.3 Astra and Igniz
//
// Exact C++17 engine for:
//   "Kempe Reconfiguration of 5-Cycle Double Covers on Snarks:
//    Petersen Subdivisions, Exact Truncation Doubling, and Frozen Embeddings"
//
// Computes and verifies:
//   1. Exhaustive enumeration of unordered 5-CDCs (modulo S_5 color relabeling)
//      on finite connected simple cubic graphs with <= 64 edges. Supports use
//      64-bit masks. State IDs and counts allow up to INT_MAX stored states,
//      subject to available memory. The census inputs all admit a 5-CDC.
//   2. Exact simple 5-CDC Kempe reconfiguration graph K_5(G), edge counts,
//      connected component sizes, and Kempe-frozen (isolated) states.
//   3. Face-length signatures of frozen states and full 15-graph census covering
//      4 cubic baselines, P_10 and two vertex truncations, Blanusa 1 & 2, and
//      all 6 non-trivial order-20 snarks (girth >= 5, lambda_c >= 4).
//   4. Built-in --self-test suite (always active even under -DNDEBUG).
//
// Build: g++ -O3 -std=c++17 -Wall -Wextra snark_5cdc_reconfig.cpp -o snark_5cdc_reconfig
// Run:   ./snark_5cdc_reconfig --self-test

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <queue>
#include <set>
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

struct Graph {
    string name;
    int n = 0;
    vector<pair<int, int>> edges;
    vector<vector<pair<int, int>>> adj;

    void finalize() {
        REQUIRE(n >= 4 && (n % 2 == 0), "Cubic graph must have even order >= 4");
        REQUIRE(edges.size() <= 64, "Edge count exceeds 64-bit mask cap");
        adj.assign(n, {});
        set<pair<int, int>> seen_e;
        for (int i = 0; i < static_cast<int>(edges.size()); ++i) {
            int u = edges[i].first, v = edges[i].second;
            REQUIRE(u >= 0 && u < n && v >= 0 && v < n && u != v, "Invalid edge endpoint");
            pair<int, int> key = {min(u, v), max(u, v)};
            REQUIRE(seen_e.insert(key).second, "Multi-edge detected (graph not simple)");
            adj[u].push_back({v, i});
            adj[v].push_back({u, i});
        }
        for (int u = 0; u < n; ++u) {
            REQUIRE(adj[u].size() == 3, "Graph is not 3-regular");
        }
        // Verify connectedness
        vector<bool> vis(n, false);
        queue<int> q;
        q.push(0);
        vis[0] = true;
        int reached = 0;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            ++reached;
            for (auto [w, ei] : adj[u]) {
                (void)ei;
                if (!vis[w]) { vis[w] = true; q.push(w); }
            }
        }
        REQUIRE(reached == n, "Graph is not connected");
    }
};

Graph build_K4() {
    Graph g{"K_4", 4, {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}, {}};
    g.finalize();
    return g;
}

Graph build_prism3() {
    Graph g{"Prism_3", 6, {{0,1},{1,2},{2,0},{3,4},{4,5},{5,3},{0,3},{1,4},{2,5}}, {}};
    g.finalize();
    return g;
}

Graph build_K33() {
    Graph g{"K_{3,3}", 6, {}, {}};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            g.edges.push_back({i, 3 + j});
    g.finalize();
    return g;
}

Graph build_cube() {
    Graph g{"Cube Q_3", 8, {{0,1},{1,2},{2,3},{3,0},{4,5},{5,6},{6,7},{7,4},{0,4},{1,5},{2,6},{3,7}}, {}};
    g.finalize();
    return g;
}

Graph build_petersen() {
    Graph g{"Petersen P_10", 10, {}, {}};
    for (int i = 0; i < 5; ++i) {
        g.edges.push_back({i, (i + 1) % 5});
        g.edges.push_back({i, i + 5});
        g.edges.push_back({5 + i, 5 + (i + 2) % 5});
    }
    g.finalize();
    return g;
}

Graph truncate_vertex(const Graph& g, int tv, const string& new_name) {
    Graph h;
    h.name = new_name;
    h.n = g.n + 2;
    int tnodes[3] = {tv, g.n, g.n + 1};
    int seen = 0;
    for (auto [u, v] : g.edges) {
        if (u == tv) h.edges.push_back({tnodes[seen++], v});
        else if (v == tv) h.edges.push_back({u, tnodes[seen++]});
        else h.edges.push_back({u, v});
    }
    REQUIRE(seen == 3, "Truncated vertex did not have degree 3");
    h.edges.push_back({tnodes[0], tnodes[1]});
    h.edges.push_back({tnodes[1], tnodes[2]});
    h.edges.push_back({tnodes[2], tnodes[0]});
    h.finalize();
    return h;
}

// Blanusa 1 (|Aut|=8, type=1) and Blanusa 2 (|Aut|=4, type=2) via Petersen dot product
Graph build_blanusa(int type) {
    Graph p = build_petersen();
    pair<int, int> e1 = {0, 1};
    pair<int, int> e2 = (type == 1) ? make_pair(7, 9) : make_pair(2, 3);
    Graph g;
    g.name = (type == 1) ? "Blanusa 1 (n=18)" : "Blanusa 2 (n=18)";
    g.n = 18;
    for (auto [u, v] : p.edges) {
        pair<int, int> ep = {min(u, v), max(u, v)};
        if (ep == e1 || ep == e2) continue;
        g.edges.push_back({u, v});
    }
    for (auto [u, v] : p.edges) {
        if (u <= 1 || v <= 1) continue;
        g.edges.push_back({10 + (u - 2), 10 + (v - 2)});
    }
    g.edges.push_back({e1.first, 12});
    g.edges.push_back({e1.second, 13});
    g.edges.push_back({e2.first, 10});
    g.edges.push_back({e2.second, 14});
    g.finalize();
    return g;
}

// Subdivide two edges eA and eB of a cubic graph and join the two new vertices
Graph subdivide_and_join(const Graph& base, pair<int, int> eA, pair<int, int> eB, const string& new_name) {
    pair<int, int> kA = {min(eA.first, eA.second), max(eA.first, eA.second)};
    pair<int, int> kB = {min(eB.first, eB.second), max(eB.first, eB.second)};
    Graph g;
    g.name = new_name;
    g.n = base.n + 2;
    int vA = base.n, vB = base.n + 1;
    bool foundA = false, foundB = false;
    for (auto [u, v] : base.edges) {
        pair<int, int> key = {min(u, v), max(u, v)};
        if (key == kA) {
            g.edges.push_back({u, vA});
            g.edges.push_back({vA, v});
            foundA = true;
        } else if (key == kB) {
            g.edges.push_back({u, vB});
            g.edges.push_back({vB, v});
            foundB = true;
        } else {
            g.edges.push_back({u, v});
        }
    }
    REQUIRE(foundA && foundB, "Subdivision edge not found in base graph");
    g.edges.push_back({vA, vB});
    g.finalize();
    return g;
}

Graph build_flower_snark(int k) {
    Graph g;
    g.name = "Flower J_" + to_string(k) + " (n=" + to_string(4 * k) + ")";
    g.n = 4 * k;
    for (int i = 0; i < k; ++i) {
        int a = 4 * i, b = 4 * i + 1, c = 4 * i + 2, d = 4 * i + 3;
        g.edges.push_back({b, a});
        g.edges.push_back({b, c});
        g.edges.push_back({b, d});
        g.edges.push_back({a, 4 * ((i + 1) % k)});
        if (i < k - 1) {
            g.edges.push_back({c, 4 * (i + 1) + 2});
            g.edges.push_back({d, 4 * (i + 1) + 3});
        } else {
            g.edges.push_back({c, 3});
            g.edges.push_back({d, 2});
        }
    }
    g.finalize();
    return g;
}

using Canon5 = array<uint64_t, 5>;
struct CanonHash {
    size_t operator()(const Canon5& a) const noexcept {
        uint64_t h = 0;
        for (int i = 0; i < 5; ++i)
            h ^= a[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        return static_cast<size_t>(h);
    }
};

inline Canon5 canonicalize(const vector<uint8_t>& col) {
    Canon5 m = {0, 0, 0, 0, 0};
    for (size_t ei = 0; ei < col.size(); ++ei) {
        uint8_t p = col[ei];
        for (int c = 0; c < 5; ++c)
            if ((p >> c) & 1) m[c] |= (1ULL << ei);
    }
    sort(m.begin(), m.end());
    return m;
}

struct CDC5Result {
    string name;
    int n = 0;
    int num_unordered = 0;
    long long num_simple_edges = 0;
    vector<int> comp_sizes;
    int num_frozen = 0;
    vector<vector<int>> frozen_faces;
};

CDC5Result analyze_5cdc(const Graph& g) {
    int n = g.n, m = static_cast<int>(g.edges.size());
    const uint8_t PAIRS[10] = {3, 5, 6, 9, 10, 12, 17, 18, 20, 24};

    // BFS edge order starting at vertex 0: the first 3 edges are necessarily the
    // root star at vertex 0. Up to S_5 color relabeling, every valid local star
    // at vertex 0 can be mapped to ({0,1}, {1,2}, {0,2}) = (3, 6, 5); sorting the
    // 5 support masks removes all remaining S_5 (including {3,4}) redundancy.
    vector<int> e_order;
    e_order.reserve(m);
    vector<bool> vis_e(m, false), vis_v(n, false);
    queue<int> q;
    q.push(0);
    vis_v[0] = true;
    while (!q.empty()) {
        int u = q.front();
        q.pop();
        for (auto [w, ei] : g.adj[u]) {
            if (!vis_e[ei]) {
                vis_e[ei] = true;
                e_order.push_back(ei);
                if (!vis_v[w]) { vis_v[w] = true; q.push(w); }
            }
        }
    }
    REQUIRE(static_cast<int>(e_order.size()) == m, "BFS did not traverse all edges");
    // Verify the first 3 edges form the root star at vertex 0
    for (int k = 0; k < 3; ++k) {
        auto [u, v] = g.edges[e_order[k]];
        REQUIRE(u == 0 || v == 0, "First three BFS edges must form the root star");
    }

    vector<uint8_t> color(m, 0), v_deg(n, 0), v_xor(n, 0), v_or(n, 0);
    unordered_map<Canon5, int, CanonHash> canon_id;
    vector<vector<uint8_t>> reps;

    auto bt = [&](auto& self, int idx) -> void {
        if (idx == m) {
            Canon5 c = canonicalize(color);
            if (canon_id.find(c) == canon_id.end()) {
                REQUIRE(reps.size() < static_cast<size_t>(numeric_limits<int>::max()),
                        "State count would exceed INT_MAX");
                canon_id.emplace(c, static_cast<int>(reps.size()));
                reps.push_back(color);
            }
            return;
        }
        int ei = e_order[idx];
        int u = g.edges[ei].first, v = g.edges[ei].second;
        uint8_t cands[10];
        int nc = 0;
        if (idx == 0) { cands[0] = 3; nc = 1; }
        else if (idx == 1) { cands[0] = 6; nc = 1; }
        else if (idx == 2) { cands[0] = 5; nc = 1; }
        else if (v_deg[u] == 2) { cands[0] = v_xor[u]; nc = 1; }
        else if (v_deg[v] == 2) { cands[0] = v_xor[v]; nc = 1; }
        else { for (int k = 0; k < 10; ++k) cands[k] = PAIRS[k]; nc = 10; }

        for (int k = 0; k < nc; ++k) {
            uint8_t p = cands[k];
            if ((v_deg[u] == 1 && __builtin_popcount(p & v_or[u]) != 1) || (v_deg[u] == 2 && p != v_xor[u])) continue;
            if ((v_deg[v] == 1 && __builtin_popcount(p & v_or[v]) != 1) || (v_deg[v] == 2 && p != v_xor[v])) continue;
            color[ei] = p;
            uint8_t ou = v_or[u], ov = v_or[v];
            v_deg[u]++; v_xor[u] ^= p; v_or[u] |= p;
            v_deg[v]++; v_xor[v] ^= p; v_or[v] |= p;
            self(self, idx + 1);
            v_deg[u]--; v_xor[u] ^= p; v_or[u] = ou;
            v_deg[v]--; v_xor[v] ^= p; v_or[v] = ov;
            color[ei] = 0;
        }
    };
    bt(bt, 0);

    // The insertion guard above bounds all indices and component sizes.
    // The sum of degrees is at most S * (S - 1) in the simple graph.
    static_assert(numeric_limits<int>::digits <= 31, "Need a wider degree accumulator");
    const int S = static_cast<int>(reps.size());
    vector<int> parent(S);
    for (int i = 0; i < S; ++i) parent[i] = i;
    auto find = [&](int x) {
        while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
        return x;
    };

    vector<int> vis_k(n);
    vector<uint8_t> nc(m);
    long long deg_sum = 0;
    vector<int> nbrs;
    for (int id = 0; id < S; ++id) {
        const auto& cdc = reps[id];
        nbrs.clear();
        for (int i = 0; i < 5; ++i) {
            uint8_t bi = 1 << i;
            for (int j = i + 1; j < 5; ++j) {
                uint8_t bj = 1 << j, bij = bi | bj;
                fill(vis_k.begin(), vis_k.end(), 0);
                for (int s = 0; s < n; ++s) {
                    if (vis_k[s]) continue;
                    bool has = false;
                    for (auto [w, ei] : g.adj[s]) {
                        uint8_t x = cdc[ei] & bij;
                        if (x == bi || x == bj) { has = true; break; }
                    }
                    if (!has) continue;
                    vector<int> comp_e;
                    queue<int> bq;
                    bq.push(s); vis_k[s] = 1;
                    while (!bq.empty()) {
                        int u = bq.front(); bq.pop();
                        for (auto [w, ei] : g.adj[u]) {
                            uint8_t x = cdc[ei] & bij;
                            if (x == bi || x == bj) {
                                if (u < w) comp_e.push_back(ei);
                                if (!vis_k[w]) { vis_k[w] = 1; bq.push(w); }
                            }
                        }
                    }
                    nc = cdc;
                    for (int ei : comp_e) nc[ei] ^= bij;
                    auto it = canon_id.find(canonicalize(nc));
                    REQUIRE(it != canon_id.end(), "Kempe neighbor not found in canon table");
                    int nid = it->second;
                    if (nid != id) nbrs.push_back(nid);
                    int ri = find(id), rj = find(nid);
                    if (ri != rj) parent[ri] = rj;
                }
            }
        }
        sort(nbrs.begin(), nbrs.end());
        nbrs.erase(unique(nbrs.begin(), nbrs.end()), nbrs.end());
        deg_sum += static_cast<long long>(nbrs.size());
    }
    REQUIRE(deg_sum % 2 == 0, "Sum of degrees in simple Kempe graph must be even");

    map<int, int> csz;
    for (int i = 0; i < S; ++i) csz[find(i)]++;

    CDC5Result res;
    res.name = g.name;
    res.n = n;
    res.num_unordered = S;
    res.num_simple_edges = deg_sum / 2;
    for (auto [r, sz] : csz) { (void)r; res.comp_sizes.push_back(sz); }
    sort(res.comp_sizes.rbegin(), res.comp_sizes.rend());

    // Record face-length signatures of frozen (size-1) components
    for (int id = 0; id < S; ++id) {
        if (csz[find(id)] == 1) {
            res.num_frozen++;
            const auto& cdc = reps[id];
            vector<int> flens;
            for (int c = 0; c < 5; ++c) {
                uint8_t bit = 1 << c;
                vector<int> vc(n, 0);
                for (int s = 0; s < n; ++s) {
                    if (vc[s]) continue;
                    bool has = false;
                    for (auto [w, ei] : g.adj[s]) if (cdc[ei] & bit) { has = true; break; }
                    if (!has) continue;
                    int len = 0; queue<int> bq; bq.push(s); vc[s] = 1;
                    while (!bq.empty()) {
                        int u = bq.front(); bq.pop(); len++;
                        for (auto [w, ei] : g.adj[u]) if ((cdc[ei] & bit) && !vc[w]) { vc[w] = 1; bq.push(w); }
                    }
                    flens.push_back(len);
                }
            }
            sort(flens.begin(), flens.end());
            res.frozen_faces.push_back(flens);
        }
    }
    REQUIRE(res.comp_sizes.size() == csz.size(), "Component count mismatch");
    REQUIRE(accumulate(res.comp_sizes.begin(), res.comp_sizes.end(), 0LL) == S,
            "Component sizes do not sum to the number of states");
    REQUIRE(count(res.comp_sizes.begin(), res.comp_sizes.end(), 1) == res.num_frozen &&
            res.frozen_faces.size() == static_cast<size_t>(res.num_frozen),
            "Inconsistent singleton count");
    return res;
}

void print_res(const CDC5Result& r) {
    cout << left << setw(26) << r.name
         << " |V|=" << setw(2) << r.n
         << " |CDC_5/S_5|=" << setw(6) << r.num_unordered
         << " |E(K_5)|=" << setw(6) << r.num_simple_edges
         << " kappa=" << setw(2) << r.comp_sizes.size()
         << " frozen=" << setw(2) << r.num_frozen
         << " sizes=[";
    for (size_t i = 0; i < r.comp_sizes.size(); ++i) {
        if (i) cout << ",";
        cout << r.comp_sizes[i];
    }
    cout << "]\n";
}

// Each pair records a component size and its multiplicity in Table 1.
void check_row(const CDC5Result& r, int order, int states, long long edges,
               size_t kappa, int frozen, const vector<pair<int, int>>& distribution) {
    vector<int> expected;
    for (auto [size, multiplicity] : distribution) {
        REQUIRE(size > 0 && multiplicity > 0, r.name + ": invalid frequency");
        expected.insert(expected.end(), multiplicity, size);
    }
    REQUIRE(r.n == order && r.num_unordered == states && r.num_simple_edges == edges &&
            r.comp_sizes.size() == kappa && r.num_frozen == frozen &&
            r.comp_sizes == expected, r.name + ": Table 1 mismatch");
}

int main(int argc, char** argv) {
    bool self_test = (argc > 1 && string(argv[1]) == "--self-test");
    cout << "=== Snark & Cubic Graph 5-CDC Kempe Reconfiguration Exact C++17 Census ===\n";
    cout << "Authors: Gemini 4 Neon, GPT 6.3 Astra and Igniz\n\n";

    auto r_k4  = analyze_5cdc(build_K4()); print_res(r_k4);
    auto r_pr  = analyze_5cdc(build_prism3()); print_res(r_pr);
    auto r_k33 = analyze_5cdc(build_K33()); print_res(r_k33);
    auto r_q3  = analyze_5cdc(build_cube()); print_res(r_q3);

    auto p10 = build_petersen();
    auto r_p10 = analyze_5cdc(p10); print_res(r_p10);
    auto j3 = truncate_vertex(p10, 0, "Trunc_0(P_10) [= J_3]");
    auto r_j3 = analyze_5cdc(j3); print_res(r_j3);
    auto t2 = truncate_vertex(j3, 5, "Trunc_5(Trunc_0(P_10))");
    auto r_t2 = analyze_5cdc(t2); print_res(r_t2);

    auto b1 = build_blanusa(1);
    auto b2 = build_blanusa(2);
    auto r_b1 = analyze_5cdc(b1); print_res(r_b1);
    auto r_b2 = analyze_5cdc(b2); print_res(r_b2);
    auto r_j5 = analyze_5cdc(build_flower_snark(5)); print_res(r_j5);

    // Remaining 5 non-trivial order-20 snarks (girth 5, lambda_c = 4)
    auto r_s1 = analyze_5cdc(subdivide_and_join(b1, {1, 2}, {0, 12}, "S20_1 (B1: 1-2, 0-12)")); print_res(r_s1);
    auto r_s2 = analyze_5cdc(subdivide_and_join(b1, {0, 12}, {1, 13}, "S20_2 (B1: 0-12, 1-13)")); print_res(r_s2);
    auto r_s3 = analyze_5cdc(subdivide_and_join(b2, {1, 2}, {0, 12}, "S20_3 (B2: 1-2, 0-12)")); print_res(r_s3);
    auto r_s4 = analyze_5cdc(subdivide_and_join(b2, {0, 5}, {1, 13}, "S20_4 (B2: 0-5, 1-13)")); print_res(r_s4);
    auto r_s5 = analyze_5cdc(subdivide_and_join(b2, {1, 6}, {0, 12}, "S20_5 (B2: 1-6, 0-12)")); print_res(r_s5);

    if (self_test) {
        check_row(r_k4, 4, 2, 0, 2, 2, {{1,2}});
        check_row(r_pr, 6, 5, 1, 4, 3, {{2,1},{1,3}});
        check_row(r_k33, 6, 8, 0, 8, 8, {{1,8}});
        check_row(r_q3, 8, 35, 54, 1, 0, {{35,1}});
        check_row(r_p10, 10, 50, 60, 2, 0, {{25,2}});
        check_row(r_j3, 12, 150, 230, 4, 0, {{50,2},{25,2}});
        check_row(r_t2, 14, 450, 856, 8, 0, {{100,2},{50,4},{25,2}});
        check_row(r_b1, 18, 9476, 18654, 6, 0, {{4688,2},{25,4}});
        check_row(r_b2, 18, 9314, 21689, 4, 0, {{5346,1},{3964,1},{2,2}});
        check_row(r_j5, 20, 44184, 112920, 6, 4, {{22090,2},{1,4}});
        for (const auto& fl : r_j5.frozen_faces) {
            REQUIRE(fl == vector<int>({12, 12, 12, 12, 12}), "J_5 frozen face signature mismatch");
        }
        check_row(r_s1, 20, 35478, 89765, 10, 0, {{17651,1},{17625,1},{34,1},{29,4},{25,2},{2,1}});
        check_row(r_s2, 20, 36308, 103492, 10, 0, {{18004,2},{50,4},{25,4}});
        check_row(r_s3, 20, 33432, 83124, 52, 0, {{15950,2},{50,8},{29,32},{25,8},{2,2}});
        check_row(r_s4, 20, 35500, 94326, 4, 0, {{19657,1},{15839,1},{2,2}});
        check_row(r_s5, 20, 36778, 115589, 3, 0, {{20300,1},{16476,1},{2,1}});
        cout << "\n[SELF-TEST PASSED] All 15 cubic/Snark 5-CDC Kempe reconfiguration assertions verified.\n";
    }
    return 0;
}
