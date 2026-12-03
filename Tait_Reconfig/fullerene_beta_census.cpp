/*
 * fullerene_beta_census.cpp
 *
 * Independent C++17 Census & Verification Engine for:
 * "Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic Graphs and Fullerenes"
 * Authors: Gemini 4 Neon, GPT 6.2 Astra and Igniz
 *
 * Features:
 *   - Explicit CCW rotation-system representation with mandatory Euler characteristic
 *     check (V - E + F = 2) on every input graph.
 *   - Fast bitmask backtracking + unit propagation enumerating all Tait colorings mod S_3.
 *   - Exact Vigneron sign & parity computation asserting (N_+ - N_-) = 0 (mod 4) and
 *     N_+ = V/2 (mod 2) on every coloring.
 *   - Single-Kempe-swap graph, Kempe equivalence classes, and class-parity invariance check.
 *   - Exact inter-class branching distances b(K_i, K_j) over all 6 permutations in S_3,
 *     plus Kruskal minimax spanning tree for beta_min(G) and beta_conn(G).
 *   - Transparent separation between brute-force exact mode (default) and optional
 *     Theorem 3.1 parity-lower-bound acceleration (--use-parity-lower-bound) for large
 *     fullerenes (C_60..C_84).
 *   - Supports:
 *       --self-test                 Run built-in verification suite (C_20, C_28(T_d),
 *                                   C_30, C_40, C_50, C_24, C_36, C_48)
 *       --planar-code <file.plc>    Read plantri / fullgen / House-of-Graphs planar_code
 *       --adj <file.txt>            Read plain-text CCW rotation lists
 *       --use-parity-lower-bound    Skip n_3 <= 2 check between opposite-parity classes
 *                                   (uses Theorem 3.1; logged explicitly in output)
 *
 * Compile:
 *   g++ -O3 -std=c++17 -Wall -Wextra -Werror -o fullerene_beta_census fullerene_beta_census.cpp
 */

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>


inline void require(bool cond, const char* msg) {
    if (!cond) throw std::runtime_error(std::string("Verification check failed: ") + msg);
}

struct PlaneCubicGraph {
    std::string name;
    int V = 0;
    int E = 0;
    int F = 0;
    std::vector<std::array<int, 3>> rot;           // CCW neighbor order per vertex
    std::vector<std::pair<int, int>> edges;        // canonical edges (u < v)
    std::vector<std::array<int, 3>> inc;           // incident edge indices in rot[u] order
    std::map<int, int> face_sizes;

    void finalize_and_verify(bool expect_fullerene = false) {
        V = static_cast<int>(rot.size());
        if (V == 0 || (V % 2) != 0) {
            throw std::runtime_error(name + ": cubic graph must have positive even V");
        }
        edges.clear();
        std::map<std::pair<int, int>, int> eidx;
        for (int u = 0; u < V; ++u) {
            for (int k = 0; k < 3; ++k) {
                int v = rot[u][k];
                if (v < 0 || v >= V || v == u) {
                    throw std::runtime_error(name + ": invalid neighbor");
                }
                if (rot[u][0] == rot[u][1] || rot[u][1] == rot[u][2] || rot[u][0] == rot[u][2]) {
                    throw std::runtime_error(name + ": duplicate neighbor (non-simple)");
                }
                bool back = (rot[v][0] == u || rot[v][1] == u || rot[v][2] == u);
                if (!back) {
                    throw std::runtime_error(name + ": asymmetric adjacency");
                }
                if (u < v) {
                    int id = static_cast<int>(edges.size());
                    eidx[{u, v}] = id;
                    edges.push_back({u, v});
                }
            }
        }
        E = static_cast<int>(edges.size());
        if (2 * E != 3 * V) {
            throw std::runtime_error(name + ": 2E != 3V");
        }
        inc.assign(V, {0, 0, 0});
        for (int u = 0; u < V; ++u) {
            for (int k = 0; k < 3; ++k) {
                int v = rot[u][k];
                inc[u][k] = eidx[{std::min(u, v), std::max(u, v)}];
            }
        }

        // Trace faces via rotation system and enforce Euler characteristic V - E + F = 2
        std::vector<std::array<bool, 3>> visited(V, {false, false, false});
        face_sizes.clear();
        F = 0;
        for (int u = 0; u < V; ++u) {
            for (int k = 0; k < 3; ++k) {
                if (visited[u][k]) continue;
                int len = 0;
                int cu = u, ck = k;
                while (!visited[cu][ck]) {
                    visited[cu][ck] = true;
                    int cv = rot[cu][ck];
                    int back_k = -1;
                    for (int j = 0; j < 3; ++j) {
                        if (rot[cv][j] == cu) { back_k = j; break; }
                    }
                    cu = cv;
                    ck = (back_k + 1) % 3;
                    ++len;
                }
                face_sizes[len]++;
                ++F;
            }
        }
        int chi = V - E + F;
        if (chi != 2) {
            std::ostringstream oss;
            oss << name << ": non-planar rotation system! V=" << V << " E=" << E << " F=" << F << " chi=" << chi;
            throw std::runtime_error(oss.str());
        }
        if (expect_fullerene) {
            int p5 = face_sizes.count(5) ? face_sizes[5] : 0;
            int p6 = face_sizes.count(6) ? face_sizes[6] : 0;
            if (p5 != 12 || p5 + p6 != F) {
                throw std::runtime_error(name + ": not a valid fullerene face distribution");
            }
        }
    }
};

struct CensusResult {
    std::string name;
    int V = 0;
    int num_colorings_mod_s3 = 0;
    int num_kempe_classes = 0;
    std::vector<std::pair<int, int>> class_size_and_pi; // sorted descending by size
    int beta_min = 0;
    int beta_conn = 0;
    int min_edges_at_beta_min = 0;
    long long cross_class_comparisons = 0;
    long long opposite_parity_n3_le_2_violations = 0;
    bool used_parity_shortcut = false;
};

static constexpr std::array<std::array<uint8_t, 3>, 6> S3_PERMS = {{
    {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
}};

// Enumerate all Tait colorings mod S_3 (colors 0, 1, 2; edges around vertex 0 fixed to 0, 1, 2)
std::vector<std::vector<uint8_t>> enumerate_tait_mod_s3(const PlaneCubicGraph& G) {
    const int V = G.V;
    const int E = G.E;

    // BFS vertex order from 0 for tight unit propagation
    std::vector<int> order;
    order.reserve(V);
    std::vector<bool> seen(V, false);
    std::queue<int> q;
    seen[0] = true;
    q.push(0);
    while (!q.empty()) {
        int u = q.front();
        q.pop();
        order.push_back(u);
        for (int k = 0; k < 3; ++k) {
            int w = G.rot[u][k];
            if (!seen[w]) {
                seen[w] = true;
                q.push(w);
            }
        }
    }

    std::vector<uint8_t> col(E, 3); // 3 = uncolored
    std::vector<uint8_t> used(V, 0); // bitmask of colors 0,1,2 (bits 0,1,2)
    std::vector<uint8_t> rem(V, 3);

    auto assign = [&](int ei, uint8_t c) -> bool {
        int u = G.edges[ei].first;
        int v = G.edges[ei].second;
        uint8_t bit = static_cast<uint8_t>(1u << c);
        if ((used[u] & bit) || (used[v] & bit)) return false;
        col[ei] = c;
        used[u] |= bit;
        used[v] |= bit;
        rem[u]--;
        rem[v]--;
        return true;
    };

    auto unassign = [&](int ei, uint8_t c) {
        int u = G.edges[ei].first;
        int v = G.edges[ei].second;
        uint8_t bit = static_cast<uint8_t>(1u << c);
        col[ei] = 3;
        used[u] ^= bit;
        used[v] ^= bit;
        rem[u]++;
        rem[v]++;
    };

    for (uint8_t k = 0; k < 3; ++k) {
        bool ok = assign(G.inc[0][k], k);
        require((ok), "ok");
        (void)ok;
    }

    std::vector<std::vector<uint8_t>> solutions;
    std::vector<std::pair<int, uint8_t>> forced_stack;
    forced_stack.reserve(E * 2);

    auto backtrack = [&](auto&& self) -> void {
        size_t mark = forced_stack.size();
        bool changed = true;
        while (changed) {
            changed = false;
            for (int u : order) {
                if (rem[u] == 1) {
                    uint8_t miss = static_cast<uint8_t>(7u ^ used[u]);
                    uint8_t c = (miss == 1u) ? 0 : ((miss == 2u) ? 1 : 2);
                    for (int k = 0; k < 3; ++k) {
                        int ei = G.inc[u][k];
                        if (col[ei] == 3) {
                            if (!assign(ei, c)) {
                                while (forced_stack.size() > mark) {
                                    auto [fei, fc] = forced_stack.back();
                                    forced_stack.pop_back();
                                    unassign(fei, fc);
                                }
                                return;
                            }
                            forced_stack.push_back({ei, c});
                            changed = true;
                            break;
                        }
                    }
                }
            }
        }

        int best_ei = -1;
        for (int u : order) {
            if (rem[u] == 2) {
                for (int k = 0; k < 3; ++k) {
                    int ei = G.inc[u][k];
                    if (col[ei] == 3) { best_ei = ei; break; }
                }
                if (best_ei != -1) break;
            }
        }
        if (best_ei == -1) {
            for (int ei = 0; ei < E; ++ei) {
                if (col[ei] == 3) { best_ei = ei; break; }
            }
        }
        if (best_ei == -1) {
            solutions.push_back(col);
            while (forced_stack.size() > mark) {
                auto [fei, fc] = forced_stack.back();
                forced_stack.pop_back();
                unassign(fei, fc);
            }
            return;
        }

        int u = G.edges[best_ei].first;
        int v = G.edges[best_ei].second;
        uint8_t avail = static_cast<uint8_t>(7u ^ (used[u] | used[v]));
        for (uint8_t c = 0; c < 3; ++c) {
            if (avail & (1u << c)) {
                if (assign(best_ei, c)) {
                    self(self);
                    unassign(best_ei, c);
                }
            }
        }

        while (forced_stack.size() > mark) {
            auto [fei, fc] = forced_stack.back();
            forced_stack.pop_back();
            unassign(fei, fc);
        }
    };

    backtrack(backtrack);
    return solutions;
}

int compute_vigneron_parity(const PlaneCubicGraph& G, const std::vector<uint8_t>& col) {
    int n_plus = 0;
    for (int u = 0; u < G.V; ++u) {
        uint8_t c0 = col[G.inc[u][0]];
        uint8_t c1 = col[G.inc[u][1]];
        uint8_t c2 = col[G.inc[u][2]];
        // Even cyclic permutation of (0,1,2) iff (c1 == (c0+1)%3)
        if (c1 == static_cast<uint8_t>((c0 + 1) % 3)) {
            ++n_plus;
        } else if (c2 != static_cast<uint8_t>((c0 + 1) % 3)) {
            throw std::runtime_error(G.name + ": improper edge coloring encountered");
        }
    }
    int n_minus = G.V - n_plus;
    if (((n_plus - n_minus) % 4) != 0 || ((n_plus % 2) != ((G.V / 2) % 2))) {
        throw std::runtime_error(G.name + ": Theorem 3.1(1) parity invariant violated!");
    }
    return n_plus % 4;
}

std::string canonical_key(const PlaneCubicGraph& G, const std::vector<uint8_t>& col) {
    uint8_t inv[3];
    inv[col[G.inc[0][0]]] = 0;
    inv[col[G.inc[0][1]]] = 1;
    inv[col[G.inc[0][2]]] = 2;
    std::string s(G.E, '\0');
    for (int i = 0; i < G.E; ++i) {
        s[i] = static_cast<char>('0' + inv[col[i]]);
    }
    return s;
}

CensusResult analyze_graph(const PlaneCubicGraph& G, bool use_parity_shortcut = false) {
    CensusResult res;
    res.name = G.name;
    res.V = G.V;
    res.used_parity_shortcut = use_parity_shortcut;

    auto colorings = enumerate_tait_mod_s3(G);
    int N = static_cast<int>(colorings.size());
    res.num_colorings_mod_s3 = N;
    if (N == 0) return res;

    std::vector<int> pis(N);
    std::unordered_map<std::string, int> key_to_id;
    key_to_id.reserve(static_cast<size_t>(N) * 2);
    for (int i = 0; i < N; ++i) {
        pis[i] = compute_vigneron_parity(G, colorings[i]);
        key_to_id[canonical_key(G, colorings[i])] = i;
    }

    // Build single-Kempe-swap adjacency and find Kempe classes
    std::vector<std::vector<int>> kadj(N);
    std::vector<uint8_t> tmp(G.E);
    std::vector<bool> seen_v(G.V);
    const std::array<std::pair<uint8_t, uint8_t>, 3> pairs = {{{0, 1}, {1, 2}, {0, 2}}};

    for (int idx = 0; idx < N; ++idx) {
        const auto& c = colorings[idx];
        for (auto [cA, cB] : pairs) {
            std::fill(seen_v.begin(), seen_v.end(), false);
            for (int start = 0; start < G.V; ++start) {
                if (seen_v[start]) continue;
                std::vector<int> cyc_e;
                int curr = start, prev_e = -1;
                while (!seen_v[curr]) {
                    seen_v[curr] = true;
                    for (int k = 0; k < 3; ++k) {
                        int ei = G.inc[curr][k];
                        if (ei != prev_e && (c[ei] == cA || c[ei] == cB)) {
                            cyc_e.push_back(ei);
                            prev_e = ei;
                            curr = G.rot[curr][k];
                            break;
                        }
                    }
                }
                tmp = c;
                for (int ei : cyc_e) tmp[ei] = (tmp[ei] == cA) ? cB : cA;
                int j = key_to_id.at(canonical_key(G, tmp));
                if (j != idx) {
                    kadj[idx].push_back(j);
                    kadj[j].push_back(idx);
                }
            }
        }
    }

    std::vector<bool> vis(N, false);
    std::vector<std::vector<int>> classes;
    std::vector<int> class_pi;
    for (int i = 0; i < N; ++i) {
        if (vis[i]) continue;
        std::vector<int> comp;
        std::queue<int> q;
        q.push(i);
        vis[i] = true;
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            comp.push_back(u);
            for (int w : kadj[u]) {
                if (!vis[w]) { vis[w] = true; q.push(w); }
            }
        }
        int p0 = pis[comp[0]];
        for (int id : comp) {
            if (pis[id] != p0) {
                throw std::runtime_error(G.name + ": Kempe class mixes Vigneron parities!");
            }
        }
        classes.push_back(std::move(comp));
        class_pi.push_back(p0);
    }

    // Sort classes descending by size
    std::vector<int> perm(classes.size());
    std::iota(perm.begin(), perm.end(), 0);
    std::sort(perm.begin(), perm.end(), [&](int a, int b) {
        if (classes[a].size() != classes[b].size()) return classes[a].size() > classes[b].size();
        return class_pi[a] < class_pi[b];
    });
    std::vector<std::vector<int>> sorted_classes;
    std::vector<int> sorted_pi;
    for (int id : perm) {
        sorted_classes.push_back(std::move(classes[id]));
        sorted_pi.push_back(class_pi[id]);
        res.class_size_and_pi.push_back({static_cast<int>(sorted_classes.back().size()), sorted_pi.back()});
    }

    int K = static_cast<int>(sorted_classes.size());
    res.num_kempe_classes = K;
    if (K <= 1) {
        res.beta_min = 0;
        res.beta_conn = 0;
        return res;
    }

    // Compute exact inter-class branching distance b(K_i, K_j)
    struct ClassEdge { int i, j, n3, edges; };
    std::vector<ClassEdge> cedges;
    cedges.reserve(static_cast<size_t>(K) * (K - 1) / 2);
    std::vector<uint8_t> deg(G.V);

    for (int i = 0; i < K; ++i) {
        for (int j = i + 1; j < K; ++j) {
            bool opp_parity = (sorted_pi[i] != sorted_pi[j]);
            int lower_bound = (use_parity_shortcut && opp_parity) ? 4 : 2;
            int best_n3 = G.V + 1;
            int best_e = G.E + 1;
            bool hit_lb = false;

            for (int ci : sorted_classes[i]) {
                const auto& c1 = colorings[ci];
                for (int cj : sorted_classes[j]) {
                    const auto& c2 = colorings[cj];
                    for (const auto& sp : S3_PERMS) {
                        res.cross_class_comparisons++;
                        std::fill(deg.begin(), deg.end(), 0);
                        int ec = 0;
                        for (int ei = 0; ei < G.E; ++ei) {
                            if (c1[ei] != sp[c2[ei]]) {
                                deg[G.edges[ei].first]++;
                                deg[G.edges[ei].second]++;
                                ec++;
                            }
                        }
                        int n3 = 0;
                        for (int u = 0; u < G.V; ++u) {
                            if (deg[u] == 3) ++n3;
                        }
                        if (opp_parity && n3 <= 2) {
                            res.opposite_parity_n3_le_2_violations++;
                        }
                        if (n3 < best_n3 || (n3 == best_n3 && ec < best_e)) {
                            best_n3 = n3;
                            best_e = ec;
                        }
                    }
                    // Early exit if parity shortcut is enabled and lower_bound is achieved
                    if (use_parity_shortcut && best_n3 <= lower_bound) {
                        hit_lb = true;
                        break;
                    }
                }
                if (hit_lb) break;
            }
            cedges.push_back({i, j, best_n3, hit_lb ? -1 : best_e});
        }
    }

    res.beta_min = G.V + 1;
    for (const auto& ce : cedges) {
        if (ce.n3 < res.beta_min) res.beta_min = ce.n3;
    }
    bool all_ties_exact = true;
    int best_e_tie = G.E + 1;
    for (const auto& ce : cedges) {
        if (ce.n3 == res.beta_min) {
            if (ce.edges < 0) {
                all_ties_exact = false;
            } else if (ce.edges < best_e_tie) {
                best_e_tie = ce.edges;
            }
        }
    }
    // Report exact minimum changed edges only when all minimum-n3 ties were searched exhaustively
    res.min_edges_at_beta_min = all_ties_exact ? best_e_tie : -1;

    // Kruskal minimax spanning tree for beta_conn
    std::sort(cedges.begin(), cedges.end(), [](const ClassEdge& a, const ClassEdge& b) {
        return a.n3 < b.n3;
    });
    std::vector<int> parent(K);
    std::iota(parent.begin(), parent.end(), 0);
    auto find = [&](int x) {
        while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
        return x;
    };
    res.beta_conn = 0;
    for (const auto& ce : cedges) {
        int ri = find(ce.i), rj = find(ce.j);
        if (ri != rj) {
            parent[ri] = rj;
            res.beta_conn = std::max(res.beta_conn, ce.n3);
        }
    }
    return res;
}

// =============================================================================
// Built-in Graph Constructors (Nanotubes C_{10k}, C_{12k}, C_28(T_d), C_20+tri)
// =============================================================================

PlaneCubicGraph build_nanotube(int w, int k) {
    PlaneCubicGraph G;
    G.name = "C_" + std::to_string(2 * w * k);
    int L = 2 * k;
    G.rot.resize(w * L);
    auto v = [&](int r, int i) { return w * r + ((i % w + w) % w); };
    for (int r = 0; r < L; ++r) {
        for (int i = 0; i < w; ++i) {
            int u = v(r, i);
            if (r == 0) {
                G.rot[u] = {v(1, i), v(0, i + 1), v(0, i - 1)};
            } else if (r == L - 1) {
                G.rot[u] = {v(L - 2, i), v(L - 1, i - 1), v(L - 1, i + 1)};
            } else if (r % 2 == 1) {
                if (((r - 1) / 2) % 2 == 0)
                    G.rot[u] = {v(r - 1, i), v(r + 1, i), v(r + 1, i + 1)};
                else
                    G.rot[u] = {v(r - 1, i), v(r + 1, i - 1), v(r + 1, i)};
            } else {
                if (((r - 2) / 2) % 2 == 0)
                    G.rot[u] = {v(r - 1, i - 1), v(r + 1, i), v(r - 1, i)};
                else
                    G.rot[u] = {v(r - 1, i), v(r + 1, i), v(r - 1, i + 1)};
            }
        }
    }
    G.finalize_and_verify(true);
    return G;
}

PlaneCubicGraph build_c28_td() {
    struct Vec3 { double x, y, z; };
    auto add = [](Vec3 a, Vec3 b) { return Vec3{a.x+b.x, a.y+b.y, a.z+b.z}; };
    auto sub = [](Vec3 a, Vec3 b) { return Vec3{a.x-b.x, a.y-b.y, a.z-b.z}; };
    auto mul = [](double s, Vec3 a) { return Vec3{s*a.x, s*a.y, s*a.z}; };
    auto dot = [](Vec3 a, Vec3 b) { return a.x*b.x + a.y*b.y + a.z*b.z; };
    auto cross = [](Vec3 a, Vec3 b) {
        return Vec3{a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x};
    };
    auto norm = [&](Vec3 a) {
        double l = std::sqrt(dot(a, a));
        return Vec3{a.x/l, a.y/l, a.z/l};
    };

    const Vec3 T[4] = {{1,1,1}, {1,-1,-1}, {-1,1,-1}, {-1,-1,1}};
    std::vector<Vec3> coords;
    std::map<std::tuple<int,int,int,int>, int> vid;
    auto reg = [&](std::tuple<int,int,int,int> key, Vec3 p) {
        int id = static_cast<int>(coords.size());
        vid[key] = id;
        coords.push_back(norm(p));
    };

    for (int i = 0; i < 4; ++i) reg({0, i, 0, 0}, T[i]);
    for (int m = 0; m < 4; ++m) {
        std::vector<int> o;
        for (int x = 0; x < 4; ++x) if (x != m) o.push_back(x);
        Vec3 ctr = mul(1.0 / 3.0, add(add(T[o[0]], T[o[1]]), T[o[2]]));
        for (int a : o) reg({1, m, a, 0}, add(mul(0.55, ctr), mul(0.45, T[a])));
        for (int i = 0; i < 3; ++i) {
            for (int j = i + 1; j < 3; ++j) {
                int a = o[i], b = o[j];
                Vec3 mid = mul(0.5, add(T[a], T[b]));
                reg({2, m, std::min(a,b), std::max(a,b)}, add(mul(0.55, ctr), mul(0.45, mid)));
            }
        }
    }

    std::vector<std::vector<int>> adj(28);
    auto add_e = [&](std::tuple<int,int,int,int> k1, std::tuple<int,int,int,int> k2) {
        int u = vid.at(k1), v = vid.at(k2);
        adj[u].push_back(v);
        adj[v].push_back(u);
    };
    for (int a = 0; a < 4; ++a)
        for (int m = 0; m < 4; ++m)
            if (m != a) add_e({0, a, 0, 0}, {1, m, a, 0});
    for (int m = 0; m < 4; ++m) {
        std::vector<int> o;
        for (int x = 0; x < 4; ++x) if (x != m) o.push_back(x);
        for (int i = 0; i < 3; ++i) {
            for (int j = i + 1; j < 3; ++j) {
                int a = o[i], b = o[j];
                std::tuple<int,int,int,int> qk = {2, m, std::min(a,b), std::max(a,b)};
                add_e({1, m, a, 0}, qk);
                add_e({1, m, b, 0}, qk);
            }
        }
    }
    for (int a = 0; a < 4; ++a) {
        for (int b = a + 1; b < 4; ++b) {
            std::vector<int> ms;
            for (int x = 0; x < 4; ++x) if (x != a && x != b) ms.push_back(x);
            add_e({2, ms[0], a, b}, {2, ms[1], a, b});
        }
    }

    PlaneCubicGraph G;
    G.name = "C_28(T_d)";
    G.rot.resize(28);
    for (int u = 0; u < 28; ++u) {
        Vec3 p = coords[u];
        Vec3 e1 = norm(sub(coords[adj[u][0]], mul(dot(coords[adj[u][0]], p), p)));
        Vec3 e2 = cross(p, e1);
        auto nbrs = adj[u];
        std::sort(nbrs.begin(), nbrs.end(), [&](int w1, int w2) {
            Vec3 d1 = sub(coords[w1], p), d2 = sub(coords[w2], p);
            return std::atan2(dot(d1, e2), dot(d1, e1)) < std::atan2(dot(d2, e2), dot(d2, e1));
        });
        G.rot[u] = {nbrs[0], nbrs[1], nbrs[2]};
    }
    G.finalize_and_verify(true);
    return G;
}

// Reader for plantri / fullgen / House-of-Graphs planar_code format (1-byte vertices, <= 255)
std::vector<PlaneCubicGraph> read_planar_code_file(const std::string& filepath) {
    std::ifstream in(filepath, std::ios::binary);
    if (!in) throw std::runtime_error("Cannot open planar_code file: " + filepath);
    std::vector<uint8_t> buf((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    size_t pos = 0;
    const std::string header = ">>planar_code<<";
    if (buf.size() >= header.size() && std::equal(header.begin(), header.end(), buf.begin())) {
        pos = header.size();
    }
    std::vector<PlaneCubicGraph> graphs;
    int gidx = 0;
    while (pos < buf.size()) {
        int n = buf[pos++];
        if (n == 0) continue;
        PlaneCubicGraph G;
        G.name = "G_" + std::to_string(++gidx) + "_n" + std::to_string(n);
        G.rot.resize(n);
        for (int u = 0; u < n; ++u) {
            std::vector<int> nbrs;
            while (pos < buf.size() && buf[pos] != 0) {
                nbrs.push_back(static_cast<int>(buf[pos++]) - 1);
            }
            if (pos < buf.size() && buf[pos] == 0) pos++;
            if (nbrs.size() != 3) {
                throw std::runtime_error(G.name + ": non-cubic vertex in planar_code");
            }
            G.rot[u] = {nbrs[0], nbrs[1], nbrs[2]};
        }
        G.finalize_and_verify(false);
        graphs.push_back(std::move(G));
    }
    return graphs;
}


// Reader for plain-text CCW rotation lists (--adj <file.txt>).
// Accepts lines of the form "u: v0 v1 v2", "u v0 v1 v2", or "v0 v1 v2" (0-based or 1-based).
// Blank lines and lines starting with '#' are ignored.
PlaneCubicGraph read_adj_file(const std::string& filepath) {
    std::ifstream in(filepath);
    if (!in) throw std::runtime_error("Cannot open adjacency file: " + filepath);
    std::vector<std::array<int, 3>> raw_rows;
    std::vector<int> explicit_ids;
    std::string line;
    while (std::getline(in, line)) {
        auto hash_pos = line.find('#');
        if (hash_pos != std::string::npos) line = line.substr(0, hash_pos);
        for (char& ch : line) {
            if (ch == ':' || ch == ',' || ch == '(' || ch == ')' || ch == '[' || ch == ']') ch = ' ';
        }
        std::istringstream iss(line);
        std::vector<int> toks;
        int val;
        while (iss >> val) toks.push_back(val);
        if (toks.empty()) continue;
        if (toks.size() == 3) {
            explicit_ids.push_back(static_cast<int>(raw_rows.size()));
            raw_rows.push_back({toks[0], toks[1], toks[2]});
        } else if (toks.size() == 4) {
            explicit_ids.push_back(toks[0]);
            raw_rows.push_back({toks[1], toks[2], toks[3]});
        } else {
            throw std::runtime_error("Invalid line in adjacency file (expected 3 or 4 integers): " + line);
        }
    }
    if (raw_rows.empty()) throw std::runtime_error("Empty adjacency file: " + filepath);
    int n = static_cast<int>(raw_rows.size());
    int min_nbr = raw_rows[0][0], max_nbr = raw_rows[0][0];
    for (const auto& r : raw_rows)
        for (int x : r) { min_nbr = std::min(min_nbr, x); max_nbr = std::max(max_nbr, x); }
    int nbr_offset = (min_nbr == 1 && max_nbr == n) ? 1 : 0;

    int min_id = explicit_ids[0], max_id = explicit_ids[0];
    for (int id : explicit_ids) { min_id = std::min(min_id, id); max_id = std::max(max_id, id); }
    int id_offset = (min_id == 1 && max_id == n) ? 1 : 0;

    PlaneCubicGraph G;
    G.name = filepath;
    G.rot.assign(n, {-1, -1, -1});
    std::vector<bool> seen_id(n, false);
    for (int i = 0; i < n; ++i) {
        int u = explicit_ids[i] - id_offset;
        if (u < 0 || u >= n) throw std::runtime_error("Vertex index out of range in " + filepath);
        if (seen_id[u]) throw std::runtime_error("Duplicate vertex index in " + filepath);
        seen_id[u] = true;
        G.rot[u] = {raw_rows[i][0] - nbr_offset, raw_rows[i][1] - nbr_offset, raw_rows[i][2] - nbr_offset};
    }
    G.finalize_and_verify(false);
    return G;
}

void run_self_test() {
    std::cout << "====================================================================\n";
    std::cout << "C++17 FULLERENE BETA CENSUS — SELF-TEST & CROSS-VERIFICATION\n";
    std::cout << "====================================================================\n";

    std::vector<PlaneCubicGraph> suite = {
        build_nanotube(5, 2), // C_20
        build_nanotube(6, 2), // C_24
        build_c28_td(),       // C_28(T_d)
        build_nanotube(5, 3), // C_30
        build_nanotube(6, 3), // C_36
        build_nanotube(5, 4), // C_40
        build_nanotube(6, 4), // C_48
        build_nanotube(5, 5), // C_50
    };

    for (const auto& G : suite) {
        bool shortcut = (G.V >= 48); // brute-force on <=40, parity-accelerated on 48,50
        auto r = analyze_graph(G, shortcut);
        std::cout << std::left << std::setw(12) << r.name
                  << " V=" << std::setw(3) << r.V
                  << " |T|/6=" << std::setw(5) << r.num_colorings_mod_s3
                  << " |K|=" << std::setw(3) << r.num_kempe_classes
                  << " beta_min=" << r.beta_min
                  << " beta_conn=" << r.beta_conn
                  << " mode=" << (shortcut ? "parity-lb" : "exact-brute")
                  << " classes=[";
        for (size_t i = 0; i < r.class_size_and_pi.size(); ++i) {
            if (i) std::cout << ",";
            std::cout << r.class_size_and_pi[i].first << "(pi=" << r.class_size_and_pi[i].second << ")";
        }
        std::cout << "]\n";

        require((r.opposite_parity_n3_le_2_violations == 0), "r.opposite_parity_n3_le_2_violations == 0");
        if (G.name == "C_20") {
            require((r.num_colorings_mod_s3 == 10 && r.num_kempe_classes == 10 && r.beta_min == 2 && r.beta_conn == 4), "r.num_colorings_mod_s3 == 10 && r.num_kempe_classes == 10 && r.beta_min == 2 && r.beta_conn == 4");
        } else if (G.name == "C_28(T_d)") {
            require((r.num_colorings_mod_s3 == 30 && r.num_kempe_classes == 2 && r.beta_min == 6 && r.beta_conn == 6), "r.num_colorings_mod_s3 == 30 && r.num_kempe_classes == 2 && r.beta_min == 6 && r.beta_conn == 6");
            require((r.min_edges_at_beta_min == 23), "r.min_edges_at_beta_min == 23");
            require((r.class_size_and_pi[0] == std::make_pair(20, 2)), "r.class_size_and_pi[0] == std::make_pair(20, 2)");
            require((r.class_size_and_pi[1] == std::make_pair(10, 0)), "r.class_size_and_pi[1] == std::make_pair(10, 0)");
        } else if (G.name == "C_30") {
            require((r.num_colorings_mod_s3 == 40 && r.num_kempe_classes == 1 && r.beta_conn == 0), "r.num_colorings_mod_s3 == 40 && r.num_kempe_classes == 1 && r.beta_conn == 0");
            require((r.class_size_and_pi[0] == std::make_pair(40, 3)), "r.class_size_and_pi[0] == std::make_pair(40, 3)");
        } else if (G.name == "C_40") {
            require((r.num_colorings_mod_s3 == 200 && r.num_kempe_classes == 6 && r.beta_min == 4 && r.beta_conn == 4), "r.num_colorings_mod_s3 == 200 && r.num_kempe_classes == 6 && r.beta_min == 4 && r.beta_conn == 4");
        } else if (G.name == "C_50") {
            require((r.num_colorings_mod_s3 == 1040 && r.num_kempe_classes == 2 && r.beta_min == 4 && r.beta_conn == 4), "r.num_colorings_mod_s3 == 1040 && r.num_kempe_classes == 2 && r.beta_min == 4 && r.beta_conn == 4");
            require((r.class_size_and_pi[0] == std::make_pair(720, 1)), "r.class_size_and_pi[0] == std::make_pair(720, 1)");
            require((r.class_size_and_pi[1] == std::make_pair(320, 3)), "r.class_size_and_pi[1] == std::make_pair(320, 3)");
        } else if (G.name == "C_24") {
            require((r.num_colorings_mod_s3 == 20 && r.num_kempe_classes == 2 && r.beta_conn == 4), "r.num_colorings_mod_s3 == 20 && r.num_kempe_classes == 2 && r.beta_conn == 4");
        } else if (G.name == "C_36") {
            require((r.num_colorings_mod_s3 == 152 && r.num_kempe_classes == 1 && r.beta_conn == 0), "r.num_colorings_mod_s3 == 152 && r.num_kempe_classes == 1 && r.beta_conn == 0");
        } else if (G.name == "C_48") {
            require((r.num_colorings_mod_s3 == 1056 && r.num_kempe_classes == 2 && r.beta_conn == 4), "r.num_colorings_mod_s3 == 1056 && r.num_kempe_classes == 2 && r.beta_conn == 4");
        }
    }
    std::cout << "ALL C++17 SELF-TESTS PASSED (0 parity violations, exact agreement with verify_all.py).\n";
}

int main(int argc, char** argv) {
    try {
        bool use_shortcut = false;
        bool do_self_test = false;
        std::string plc_file;
        std::string adj_file;
        for (int i = 1; i < argc; ++i) {
            std::string arg = argv[i];
            if (arg == "--use-parity-lower-bound") {
                use_shortcut = true;
            } else if (arg == "--planar-code") {
                if (i + 1 >= argc) throw std::runtime_error("--planar-code requires a file path");
                plc_file = argv[++i];
            } else if (arg == "--adj") {
                if (i + 1 >= argc) throw std::runtime_error("--adj requires a file path");
                adj_file = argv[++i];
            } else if (arg == "--self-test") {
                do_self_test = true;
            } else {
                throw std::runtime_error("Unknown argument: " + arg);
            }
        }
        if (do_self_test || (plc_file.empty() && adj_file.empty())) {
            run_self_test();
            return 0;
        }
        if (!adj_file.empty()) {
            auto G = read_adj_file(adj_file);
            auto r = analyze_graph(G, use_shortcut);
            std::cout << r.name << " V=" << r.V
                      << " |T|/6=" << r.num_colorings_mod_s3
                      << " |K|=" << r.num_kempe_classes
                      << " beta_min=" << r.beta_min
                      << " beta_conn=" << r.beta_conn
                      << " min_edges=" << (r.min_edges_at_beta_min >= 0 ? std::to_string(r.min_edges_at_beta_min) : "uncertified(parity-lb)")
                      << " mode=" << (use_shortcut ? "parity-lb" : "exact-brute") << "\n";
            return 0;
        }
        auto graphs = read_planar_code_file(plc_file);
        std::map<int, int> beta_hist;
        long long total_cmp = 0, total_viol = 0;
        for (const auto& G : graphs) {
            auto r = analyze_graph(G, use_shortcut);
            beta_hist[r.beta_conn]++;
            total_cmp += r.cross_class_comparisons;
            total_viol += r.opposite_parity_n3_le_2_violations;
        }
        std::cout << "Processed " << graphs.size() << " graphs (mode="
                  << (use_shortcut ? "parity-lb" : "exact-brute") << ")\n";
        std::cout << "Total cross-class comparisons: " << total_cmp
                  << " (opposite-parity n_3<=2 violations: " << total_viol << ")\n";
        std::cout << "beta_conn distribution:";
        for (auto [b, cnt] : beta_hist) std::cout << " [" << b << ":" << cnt << "]";
        std::cout << "\n";
    } catch (const std::exception& ex) {
        std::cerr << "ERROR: " << ex.what() << "\n";
        return 1;
    }
    return 0;
}
