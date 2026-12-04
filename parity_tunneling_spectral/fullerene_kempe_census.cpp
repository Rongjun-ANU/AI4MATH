/*
 * fullerene_kempe_census.cpp
 *
 * Independent C++17 Verification & Census Engine for:
 * "Parity Tunneling, Kempe Spectral Bottlenecks, and Reconfiguration
 *  Structure on Fullerenes and Plane Cubic Graphs"
 * Gemini 4 Neon, GPT 6.2 Astra and Igniz. Proof date: December 4, 2026.
 *
 * Features:
 *   - Explicit CCW rotation-system representation with mandatory Euler check (V - E + F = 2).
 *   - Exact Tait coloring enumeration mod S_3, Vigneron parity check, Kempe graph builder.
 *   - Exact beta_conn and within-parity beta_same.
 *   - Tie-invariant opposite-parity star-hub checks: computes BOTH existential (some tied
 *     largest class per sector works) and universal (every tied largest class works) counts.
 *   - Exact component diameter via iFUB, and bridge and articulation-point counts via Tarjan's algorithm.
 *   - Five-fold self-tests directly count sector volumes, crossing edges and interior cycles.
 *   - Exact leapfrog transform Le(G). The Python verifier also constructs partial truncations.
 *   - Modes:
 *       --self-test              Run all built-in theorem & benchmark assertions (default).
 *       --planar-code <file.plc> Census all plane cubic graphs in planar_code format.
 *       --export-kmax <file.plc> [idx1 ...] Export all tied largest Kempe components
 *                                (parity, diameter, bridges, articulation points, edges).
 *
 * Compile:
 *   c++ -O3 -std=c++17 -Wall -Wextra -Werror -o fullerene_kempe_census fullerene_kempe_census.cpp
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
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

inline void require(bool cond, const char* msg) {
    if (!cond) throw std::runtime_error(std::string("ASSERTION FAILED: ") + msg);
}

static constexpr std::array<std::array<uint8_t, 3>, 6> S3_PERMS = {{
    {0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}
}};

struct PlaneCubicGraph {
    std::string name;
    int V = 0, E = 0, F = 0;
    std::vector<std::array<int, 3>> rot;
    std::vector<std::pair<int, int>> edges;
    std::vector<std::array<int, 3>> inc;
    std::map<int, int> face_sizes;

    void finalize() {
        V = static_cast<int>(rot.size());
        require(V > 0 && V % 2 == 0, "V must be positive even");
        edges.clear();
        std::map<std::pair<int, int>, int> eidx;
        for (int u = 0; u < V; ++u) {
            auto [a, b, c] = rot[u];
            require(a != b && b != c && a != c && a != u && b != u && c != u, "simple cubic");
            for (int w : rot[u]) {
                require(rot[w][0] == u || rot[w][1] == u || rot[w][2] == u, "symmetric adjacency");
                if (u < w && !eidx.count({u, w})) {
                    eidx[{u, w}] = static_cast<int>(edges.size());
                    edges.push_back({u, w});
                }
            }
        }
        E = static_cast<int>(edges.size());
        require(2 * E == 3 * V, "2E == 3V");
        inc.assign(V, {0, 0, 0});
        for (int u = 0; u < V; ++u)
            for (int k = 0; k < 3; ++k)
                inc[u][k] = eidx.at({std::min(u, rot[u][k]), std::max(u, rot[u][k])});

        std::vector<std::array<bool, 3>> vis(V, {false, false, false});
        face_sizes.clear();
        F = 0;
        for (int u = 0; u < V; ++u) {
            for (int k = 0; k < 3; ++k) {
                if (vis[u][k]) continue;
                int len = 0, cu = u, ck = k;
                while (!vis[cu][ck]) {
                    vis[cu][ck] = true;
                    int cv = rot[cu][ck], bk = -1;
                    for (int j = 0; j < 3; ++j) if (rot[cv][j] == cu) { bk = j; break; }
                    require(bk >= 0, "back edge exists");
                    cu = cv; ck = (bk + 1) % 3; ++len;
                }
                face_sizes[len]++;
                ++F;
            }
        }
        require(V - E + F == 2, "Euler characteristic V - E + F == 2");
    }
};

struct AnalysisResult {
    std::string name;
    int V = 0, T_mod6 = 0, K = 0, n_pi = 0;
    bool frag = false;
    bool has_singleton = false;
    bool has_size2 = false;
    int star_hub_exist = -1; // 1 if SOME choice of tied largest classes per sector covers all opp classes at <=4
    int star_hub_univ = -1;  // 1 if EVERY choice of tied largest classes per sector covers all opp classes at <=4
    int beta_conn = 0, beta_same = 0;
    int Kmax = 0, diam = 0, d_max = 0;
    double d_avg = 0.0;
    int n_bridges = 0, n_art = 0, max_art_basin = 0;
};

static std::vector<std::vector<uint8_t>> enumerate_tait_mod_s3(const PlaneCubicGraph& G) {
    const int V = G.V, E = G.E;
    std::vector<int> order;
    order.reserve(V);
    std::vector<bool> seen(V, false);
    std::queue<int> q;
    seen[0] = true; q.push(0);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        order.push_back(u);
        for (int k = 0; k < 3; ++k) {
            int w = G.rot[u][k];
            if (!seen[w]) { seen[w] = true; q.push(w); }
        }
    }
    std::vector<uint8_t> col(E, 3), used(V, 0), rem(V, 3);
    auto assign = [&](int ei, uint8_t c) -> bool {
        int u = G.edges[ei].first, v = G.edges[ei].second;
        uint8_t b = static_cast<uint8_t>(1u << c);
        if ((used[u] & b) || (used[v] & b)) return false;
        col[ei] = c; used[u] |= b; used[v] |= b; rem[u]--; rem[v]--;
        return true;
    };
    auto unassign = [&](int ei, uint8_t c) {
        int u = G.edges[ei].first, v = G.edges[ei].second;
        uint8_t b = static_cast<uint8_t>(1u << c);
        col[ei] = 3; used[u] ^= b; used[v] ^= b; rem[u]++; rem[v]++;
    };
    for (uint8_t k = 0; k < 3; ++k) require(assign(G.inc[0][k], k), "init color");

    std::vector<std::vector<uint8_t>> sols;
    std::vector<std::pair<int, uint8_t>> fs;
    fs.reserve(static_cast<size_t>(E) * 2);

    auto bt = [&](auto&& self) -> void {
        size_t mark = fs.size();
        bool ch = true;
        while (ch) {
            ch = false;
            for (int u : order) {
                if (rem[u] == 1) {
                    uint8_t m = static_cast<uint8_t>(7u ^ used[u]);
                    uint8_t c = (m == 1u) ? 0 : ((m == 2u) ? 1 : 2);
                    for (int k = 0; k < 3; ++k) {
                        int ei = G.inc[u][k];
                        if (col[ei] == 3) {
                            if (!assign(ei, c)) {
                                while (fs.size() > mark) { auto [e, cc] = fs.back(); fs.pop_back(); unassign(e, cc); }
                                return;
                            }
                            fs.push_back({ei, c}); ch = true; break;
                        }
                    }
                }
            }
        }
        int bei = -1;
        for (int u : order) if (rem[u] == 2) {
            for (int k = 0; k < 3; ++k) if (col[G.inc[u][k]] == 3) { bei = G.inc[u][k]; break; }
            if (bei != -1) break;
        }
        if (bei == -1) for (int ei = 0; ei < E; ++ei) if (col[ei] == 3) { bei = ei; break; }
        if (bei == -1) {
            sols.push_back(col);
            while (fs.size() > mark) { auto [e, cc] = fs.back(); fs.pop_back(); unassign(e, cc); }
            return;
        }
        int u = G.edges[bei].first, v = G.edges[bei].second;
        uint8_t av = static_cast<uint8_t>(7u ^ (used[u] | used[v]));
        for (uint8_t c = 0; c < 3; ++c) if (av & (1u << c)) {
            if (assign(bei, c)) { self(self); unassign(bei, c); }
        }
        while (fs.size() > mark) { auto [e, cc] = fs.back(); fs.pop_back(); unassign(e, cc); }
    };
    bt(bt);
    return sols;
}

static int exact_diameter_ifub(int M, const std::vector<std::vector<int>>& sub) {
    if (M <= 1) return 0;
    std::vector<int> dist(M), par(M), q(M);
    auto bfs = [&](int s, bool track) -> std::pair<int, int> {
        std::fill(dist.begin(), dist.end(), -1);
        int hd = 0, tl = 0;
        dist[s] = 0; if (track) par[s] = -1;
        q[tl++] = s;
        int far = s, md = 0;
        while (hd < tl) {
            int x = q[hd++], dx = dist[x];
            if (dx > md) { md = dx; far = x; }
            for (int y : sub[x]) if (dist[y] == -1) {
                dist[y] = dx + 1; if (track) par[y] = x; q[tl++] = y;
            }
        }
        return {far, md};
    };
    auto [v1, d1] = bfs(0, false);
    (void)d1;
    auto [v2, d2] = bfs(v1, true);
    int lb = d2;
    int u = v2;
    for (int step = 0; step < d2 / 2; ++step) u = par[u];
    auto [fu, h] = bfs(u, false);
    (void)fu;
    lb = std::max(lb, h);
    std::vector<std::vector<int>> layers(h + 1);
    for (int i = 0; i < M; ++i) layers[dist[i]].push_back(i);
    for (int i = h; i >= 0; --i) {
        if (lb >= 2 * i) break;
        for (int w : layers[i]) {
            auto [fw, ew] = bfs(w, false);
            (void)fw;
            if (ew > lb) lb = ew;
            if (lb >= 2 * i) break;
        }
    }
    return lb;
}

struct NorthSectorStats {
    std::array<int, 3> volume{};
    int max_cross = 0;
    int second_size = 0;
    int second_cycles = 0;
    int second_boundary = 0;
};

// In build_nanotube(5,k), the j-th disjoint pair of belts occupies rows
// 4j+1 through 4j+4. The caps and any unpaired south belt are outside.
static bool inside_five_fold_window(const PlaneCubicGraph& G, int start,
                                    const std::vector<int>& cycle_edges) {
    const int row = start / 5;
    const int windows = (G.V / 10 - 1) / 2;
    if (row < 1 || row > 4 * windows) return false;
    const int first = 1 + 4 * ((row - 1) / 4);
    auto inside = [first](int v) { return v / 5 >= first && v / 5 < first + 4; };
    return std::all_of(cycle_edges.begin(), cycle_edges.end(), [&](int e) {
        return inside(G.edges[e].first) && inside(G.edges[e].second);
    });
}

static AnalysisResult analyze_graph(const PlaneCubicGraph& G,
                                    std::map<int, NorthSectorStats>* north = nullptr) {
    AnalysisResult res;
    res.name = G.name; res.V = G.V;
    auto cols = enumerate_tait_mod_s3(G);
    int N = static_cast<int>(cols.size());
    res.T_mod6 = N;
    if (N == 0) return res;

    std::vector<int> pis(N);
    std::unordered_map<std::string, int> k2id;
    k2id.reserve(static_cast<size_t>(N) * 2);
    auto ckey = [&](const std::vector<uint8_t>& c) {
        uint8_t inv[3];
        inv[c[G.inc[0][0]]] = 0; inv[c[G.inc[0][1]]] = 1; inv[c[G.inc[0][2]]] = 2;
        std::string s(G.E, '\0');
        for (int i = 0; i < G.E; ++i) s[i] = static_cast<char>('0' + inv[c[i]]);
        return s;
    };
    for (int i = 0; i < N; ++i) {
        int np = 0;
        for (int u = 0; u < G.V; ++u)
            if (cols[i][G.inc[u][1]] == static_cast<uint8_t>((cols[i][G.inc[u][0]] + 1) % 3)) ++np;
        require(((np - (G.V - np)) % 4) == 0, "Vigneron parity mod 4");
        pis[i] = np % 4;
        k2id[ckey(cols[i])] = i;
    }

    std::vector<std::vector<int>> kadj(N);
    std::vector<int> interior_cycles(north ? N : 0);
    std::vector<uint8_t> tmp(G.E);
    std::vector<bool> sv(G.V);
    const std::array<std::pair<uint8_t, uint8_t>, 3> pairs = {{{0,1},{1,2},{0,2}}};
    for (int idx = 0; idx < N; ++idx) {
        const auto& c = cols[idx];
        for (auto [cA, cB] : pairs) {
            std::fill(sv.begin(), sv.end(), false);
            for (int st = 0; st < G.V; ++st) {
                if (sv[st]) continue;
                std::vector<int> ce; int cur = st, pe = -1;
                while (!sv[cur]) {
                    sv[cur] = true;
                    for (int k = 0; k < 3; ++k) {
                        int ei = G.inc[cur][k];
                        if (ei != pe && (c[ei] == cA || c[ei] == cB)) {
                            ce.push_back(ei); pe = ei; cur = G.rot[cur][k]; break;
                        }
                    }
                }
                if (north && inside_five_fold_window(G, st, ce)) ++interior_cycles[idx];
                tmp = c; for (int ei : ce) tmp[ei] = (tmp[ei] == cA) ? cB : cA;
                int j = k2id.at(ckey(tmp));
                if (j != idx) { kadj[idx].push_back(j); kadj[j].push_back(idx); }
            }
        }
    }
    for (int i = 0; i < N; ++i) {
        std::sort(kadj[i].begin(), kadj[i].end());
        kadj[i].erase(std::unique(kadj[i].begin(), kadj[i].end()), kadj[i].end());
    }

    if (north) {
        north->clear();
        std::vector<int> sector(N);
        for (int i = 0; i < N; ++i) {
            std::array<int, 3> count{};
            for (int v = 0; v < 5; ++v) ++count[cols[i][G.inc[v][0]]];
            auto majority = std::find(count.begin(), count.end(), 3);
            require(majority != count.end() && std::count(count.begin(), count.end(), 1) == 2,
                    "expected a (3,1,1) north cut");
            // The colors at the reference vertex are fixed in port order.
            sector[i] = static_cast<int>(majority - count.begin());
        }
        for (int i = 0; i < N; ++i) {
            auto& stats = (*north)[pis[i]];
            const int cross = static_cast<int>(std::count_if(kadj[i].begin(), kadj[i].end(),
                [&](int j) { return sector[j] != sector[i]; }));
            stats.volume[sector[i]] += static_cast<int>(kadj[i].size());
            stats.max_cross = std::max(stats.max_cross, cross);
            if (sector[i] == 1) {
                ++stats.second_size;
                stats.second_boundary += cross;
                stats.second_cycles += interior_cycles[i];
            }
        }
    }

    std::vector<bool> vis(N, false);
    std::vector<std::vector<int>> classes;
    std::vector<int> cpi;
    for (int i = 0; i < N; ++i) {
        if (vis[i]) continue;
        std::vector<int> comp; std::queue<int> qq; qq.push(i); vis[i] = true;
        while (!qq.empty()) {
            int u = qq.front(); qq.pop(); comp.push_back(u);
            for (int w : kadj[u]) if (!vis[w]) { vis[w] = true; qq.push(w); }
        }
        int p0 = pis[comp[0]];
        for (int id : comp) require(pis[id] == p0, "Kempe class preserves Vigneron parity");
        classes.push_back(std::move(comp));
        cpi.push_back(p0);
    }
    std::vector<int> perm(classes.size());
    std::iota(perm.begin(), perm.end(), 0);
    std::sort(perm.begin(), perm.end(), [&](int a, int b) {
        if (classes[a].size() != classes[b].size()) return classes[a].size() > classes[b].size();
        return cpi[a] < cpi[b];
    });
    std::vector<std::vector<int>> scls; std::vector<int> spi;
    for (int p : perm) { scls.push_back(std::move(classes[p])); spi.push_back(cpi[p]); }
    int K = static_cast<int>(scls.size());
    res.K = K;
    for (const auto& cl : scls) {
        if (cl.size() == 1) res.has_singleton = true;
        if (cl.size() == 2) res.has_size2 = true;
    }

    std::map<int, std::vector<int>> by_pi;
    for (int i = 0; i < K; ++i) by_pi[spi[i]].push_back(i);
    res.n_pi = static_cast<int>(by_pi.size());
    for (const auto& [p, vec] : by_pi) if (vec.size() >= 2) res.frag = true;

    auto pdist = [&](const std::vector<int>& A, const std::vector<int>& B, int lb) {
        const auto& X = (A.size() <= B.size()) ? A : B;
        const auto& Y = (A.size() <= B.size()) ? B : A;
        int best = G.V + 1;
        std::vector<uint8_t> deg(G.V);
        for (int ci : X) {
            const auto& c1 = cols[ci];
            for (int cj : Y) {
                const auto& c2 = cols[cj];
                for (const auto& sp : S3_PERMS) {
                    std::fill(deg.begin(), deg.end(), 0);
                    for (int ei = 0; ei < G.E; ++ei) if (c1[ei] != sp[c2[ei]]) {
                        deg[G.edges[ei].first]++; deg[G.edges[ei].second]++;
                    }
                    int n3 = 0; for (int u = 0; u < G.V; ++u) if (deg[u] == 3) ++n3;
                    if (n3 < best) best = n3;
                }
                if (best <= lb) return best;
            }
        }
        return best;
    };
    auto kruskal = [&](int n, std::vector<std::tuple<int,int,int>>& ew) {
        if (n <= 1) return 0;
        std::sort(ew.begin(), ew.end(), [](const auto& a, const auto& b){ return std::get<2>(a) < std::get<2>(b); });
        std::vector<int> par(n); std::iota(par.begin(), par.end(), 0);
        auto find = [&](int x){ while (par[x]!=x){par[x]=par[par[x]]; x=par[x];} return x; };
        int ans = 0;
        for (auto [i,j,w] : ew) { int ri=find(i), rj=find(j); if (ri!=rj){par[ri]=rj; ans=std::max(ans,w);} }
        return ans;
    };

    std::vector<std::tuple<int,int,int>> all_e;
    for (const auto& [p, vec] : by_pi) {
        int m = static_cast<int>(vec.size());
        if (m <= 1) continue;
        std::vector<std::tuple<int,int,int>> se;
        for (int a = 0; a < m; ++a)
            for (int b = a + 1; b < m; ++b) {
                int d = pdist(scls[vec[a]], scls[vec[b]], 2);
                se.push_back({a, b, d}); all_e.push_back({vec[a], vec[b], d});
            }
        res.beta_same = std::max(res.beta_same, kruskal(m, se));
    }

    if (res.n_pi == 2) {
        auto it0 = by_pi.begin(), it1 = std::next(it0);
        const auto& v0 = it0->second;
        const auto& v1 = it1->second;
        size_t max0 = scls[v0[0]].size(), max1 = scls[v1[0]].size();
        std::vector<int> hubs0, hubs1;
        for (int c0 : v0) if (scls[c0].size() == max0) hubs0.push_back(c0);
        for (int c1 : v1) if (scls[c1].size() == max1) hubs1.push_back(c1);

        // Cache opposite-parity distances needed for both beta_conn and tie-invariant star-hub tests
        std::map<std::pair<int, int>, int> opp_d;
        auto get_opp = [&](int a, int b) {
            auto key = std::make_pair(std::min(a, b), std::max(a, b));
            auto it = opp_d.find(key);
            if (it != opp_d.end()) return it->second;
            int d = pdist(scls[a], scls[b], 4);
            opp_d[key] = d;
            all_e.push_back({a, b, d});
            return d;
        };

        if (res.frag) {
            bool any_ok = false, all_ok = true;
            for (int h0 : hubs0) {
                for (int h1 : hubs1) {
                    bool ok = true;
                    for (int c0 : v0) if (get_opp(c0, h1) > 4) ok = false;
                    for (int c1 : v1) if (get_opp(h0, c1) > 4) ok = false;
                    if (ok) any_ok = true;
                    else all_ok = false;
                }
            }
            res.star_hub_exist = any_ok ? 1 : 0;
            res.star_hub_univ = all_ok ? 1 : 0;
        }
        // Ensure exact beta_conn even when no star hub works
        if (!res.frag || res.star_hub_exist == 0) {
            for (int c0 : v0)
                for (int c1 : v1)
                    get_opp(c0, c1);
        }
    }
    res.beta_conn = kruskal(K, all_e);

    const auto& kmax = scls[0];
    int M = static_cast<int>(kmax.size());
    res.Kmax = M;
    std::vector<int> lid(N, -1);
    for (int i = 0; i < M; ++i) lid[kmax[i]] = i;
    std::vector<std::vector<int>> sub(M);
    long long sdeg = 0;
    for (int i = 0; i < M; ++i) {
        for (int w : kadj[kmax[i]]) if (lid[w] >= 0) sub[i].push_back(lid[w]);
        int d = static_cast<int>(sub[i].size());
        sdeg += d; res.d_max = std::max(res.d_max, d);
    }
    res.d_avg = (M > 0) ? (static_cast<double>(sdeg) / M) : 0.0;
    res.diam = exact_diameter_ifub(M, sub);
    if (M > 2) {
        std::vector<int> disc(M, -1), low(M, 0), par(M, -1), sub_sz(M, 1);
        std::vector<std::vector<int>> art_c(M);
        int timer = 0;
        struct Frame { int u, idx; bool ret; };
        std::vector<Frame> st; st.push_back({0, 0, false});
        while (!st.empty()) {
            auto [u, idx, ret] = st.back(); st.pop_back();
            if (!ret) {
                if (disc[u] == -1) disc[u] = low[u] = timer++;
                if (idx < static_cast<int>(sub[u].size())) {
                    int v = sub[u][idx];
                    st.push_back({u, idx + 1, false});
                    if (disc[v] == -1) { par[v] = u; st.push_back({u, idx, true}); st.push_back({v, 0, false}); }
                    else if (v != par[u] && disc[v] < low[u]) low[u] = disc[v];
                }
            } else {
                int v = sub[u][idx];
                sub_sz[u] += sub_sz[v];
                if (low[v] < low[u]) low[u] = low[v];
                if (low[v] > disc[u]) res.n_bridges++;
                if (par[u] != -1 && low[v] >= disc[u]) art_c[u].push_back(sub_sz[v]);
            }
        }
        int rch = 0;
        for (int v : sub[0]) if (par[v] == 0) { ++rch; art_c[0].push_back(sub_sz[v]); }
        if (rch < 2) art_c[0].clear();
        for (int u = 0; u < M; ++u) {
            if (art_c[u].empty()) continue;
            res.n_art++;
            int sc = 0; for (int s : art_c[u]) sc += s;
            std::vector<int> cs = art_c[u];
            if (M - 1 - sc > 0) cs.push_back(M - 1 - sc);
            std::sort(cs.begin(), cs.end(), std::greater<int>());
            if (cs.size() >= 2) res.max_art_basin = std::max(res.max_art_basin, cs[1]);
        }
    }
    return res;
}

static PlaneCubicGraph build_nanotube(int w, int k) {
    PlaneCubicGraph G;
    G.name = "C_" + std::to_string(2 * w * k) + "(w=" + std::to_string(w) + ")";
    int L = 2 * k;
    G.rot.resize(w * L);
    auto v = [&](int r, int i) { return w * r + ((i % w + w) % w); };
    for (int r = 0; r < L; ++r) {
        for (int i = 0; i < w; ++i) {
            int u = v(r, i);
            if (r == 0) G.rot[u] = {v(1, i), v(0, i + 1), v(0, i - 1)};
            else if (r == L - 1) G.rot[u] = {v(L - 2, i), v(L - 1, i - 1), v(L - 1, i + 1)};
            else if (r % 2 == 1) {
                if (((r - 1) / 2) % 2 == 0) G.rot[u] = {v(r - 1, i), v(r + 1, i), v(r + 1, i + 1)};
                else G.rot[u] = {v(r - 1, i), v(r + 1, i - 1), v(r + 1, i)};
            } else {
                if (((r - 2) / 2) % 2 == 0) G.rot[u] = {v(r - 1, i - 1), v(r + 1, i), v(r - 1, i)};
                else G.rot[u] = {v(r - 1, i), v(r + 1, i), v(r - 1, i + 1)};
            }
        }
    }
    G.finalize();
    return G;
}

static PlaneCubicGraph leapfrog(const PlaneCubicGraph& G, const std::string& nm) {
    int V = G.V;
    auto did = [](int u, int k) { return 3 * u + k; };
    auto rev = [&](int u, int k) {
        int v = G.rot[u][k];
        for (int j = 0; j < 3; ++j) if (G.rot[v][j] == u) return did(v, j);
        return -1;
    };
    auto next_f = [&](int u, int k) {
        int v = G.rot[u][k], bk = 0;
        for (int j = 0; j < 3; ++j) if (G.rot[v][j] == u) { bk = j; break; }
        return did(v, (bk + 1) % 3);
    };
    std::vector<int> prev_f(3 * V, -1);
    for (int u = 0; u < V; ++u)
        for (int k = 0; k < 3; ++k) prev_f[next_f(u, k)] = did(u, k);
    PlaneCubicGraph L; L.name = nm; L.rot.resize(3 * V);
    for (int u = 0; u < V; ++u)
        for (int k = 0; k < 3; ++k)
            L.rot[did(u, k)] = {rev(u, k), next_f(u, k), prev_f[did(u, k)]};
    L.finalize();
    return L;
}

static std::vector<PlaneCubicGraph> read_plc(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::runtime_error("Cannot open " + path);
    std::vector<uint8_t> buf((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    size_t pos = 0;
    const std::string hdr = ">>planar_code<<";
    if (buf.size() >= hdr.size() && std::equal(hdr.begin(), hdr.end(), buf.begin())) pos = hdr.size();
    std::vector<PlaneCubicGraph> gs;
    int idx = 0;
    while (pos < buf.size()) {
        int n = buf[pos++];
        if (n == 0) continue;
        PlaneCubicGraph G; G.name = "G_" + std::to_string(++idx); G.rot.resize(n);
        for (int u = 0; u < n; ++u) {
            std::vector<int> nb;
            while (pos < buf.size() && buf[pos] != 0) nb.push_back(static_cast<int>(buf[pos++]) - 1);
            if (pos < buf.size() && buf[pos] == 0) pos++;
            require(nb.size() == 3, "cubic vertex in planar_code");
            G.rot[u] = {nb[0], nb[1], nb[2]};
        }
        G.finalize();
        gs.push_back(std::move(G));
    }
    return gs;
}


static void export_kmax_record(const PlaneCubicGraph& G, int record_idx) {
    auto cols = enumerate_tait_mod_s3(G);
    int N = static_cast<int>(cols.size());
    std::vector<int> pis(N);
    std::unordered_map<std::string, int> k2id;
    k2id.reserve(static_cast<size_t>(N) * 2);
    auto ckey = [&](const std::vector<uint8_t>& c) {
        uint8_t inv[3];
        inv[c[G.inc[0][0]]] = 0; inv[c[G.inc[0][1]]] = 1; inv[c[G.inc[0][2]]] = 2;
        std::string s(G.E, '\0');
        for (int i = 0; i < G.E; ++i) s[i] = static_cast<char>('0' + inv[c[i]]);
        return s;
    };
    for (int i = 0; i < N; ++i) {
        int np = 0;
        for (int u = 0; u < G.V; ++u)
            if (cols[i][G.inc[u][1]] == static_cast<uint8_t>((cols[i][G.inc[u][0]] + 1) % 3)) ++np;
        pis[i] = np % 4;
        k2id[ckey(cols[i])] = i;
    }

    std::vector<std::vector<int>> kadj(N);
    std::vector<uint8_t> tmp(G.E);
    std::vector<bool> sv(G.V);
    const std::array<std::pair<uint8_t, uint8_t>, 3> pairs = {{{0,1},{1,2},{0,2}}};
    for (int idx = 0; idx < N; ++idx) {
        const auto& c = cols[idx];
        for (auto [cA, cB] : pairs) {
            std::fill(sv.begin(), sv.end(), false);
            for (int st = 0; st < G.V; ++st) {
                if (sv[st]) continue;
                std::vector<int> ce;
                int cur = st, pe = -1;
                while (!sv[cur]) {
                    sv[cur] = true;
                    for (int ei : G.inc[cur]) {
                        if (ei == pe) continue;
                        if (c[ei] == cA || c[ei] == cB) {
                            ce.push_back(ei);
                            pe = ei;
                            cur = (G.edges[ei].first == cur) ? G.edges[ei].second : G.edges[ei].first;
                            break;
                        }
                    }
                }
                tmp = c; for (int ei : ce) tmp[ei] = (tmp[ei] == cA) ? cB : cA;
                int j = k2id.at(ckey(tmp));
                if (j != idx) { kadj[idx].push_back(j); kadj[j].push_back(idx); }
            }
        }
    }
    for (int i = 0; i < N; ++i) {
        std::sort(kadj[i].begin(), kadj[i].end());
        kadj[i].erase(std::unique(kadj[i].begin(), kadj[i].end()), kadj[i].end());
    }

    std::vector<bool> vis(N, false);
    std::vector<std::vector<int>> classes;
    std::vector<int> cpi;
    for (int i = 0; i < N; ++i) {
        if (vis[i]) continue;
        std::vector<int> comp; std::queue<int> qq; qq.push(i); vis[i] = true;
        while (!qq.empty()) {
            int u = qq.front(); qq.pop(); comp.push_back(u);
            for (int w : kadj[u]) if (!vis[w]) { vis[w] = true; qq.push(w); }
        }
        classes.push_back(std::move(comp));
        cpi.push_back(pis[classes.back()[0]]);
    }
    std::vector<int> perm(classes.size());
    std::iota(perm.begin(), perm.end(), 0);
    std::sort(perm.begin(), perm.end(), [&](int a, int b) {
        if (classes[a].size() != classes[b].size()) return classes[a].size() > classes[b].size();
        return cpi[a] < cpi[b];
    });
    size_t max_sz = classes[perm[0]].size();
    std::vector<int> tied;
    for (int p : perm) if (classes[p].size() == max_sz) tied.push_back(p);

    std::cout << "GRAPH idx=" << record_idx << " V=" << G.V << " T_mod6=" << N
              << " K=" << classes.size() << " Kmax=" << max_sz << " tied=" << tied.size() << "\n";

    std::vector<int> lid(N, -1);
    for (int p : tied) {
        const auto& comp = classes[p];
        int M = static_cast<int>(comp.size());
        for (int i = 0; i < M; ++i) lid[comp[i]] = i;
        std::vector<std::vector<int>> sub(M);
        std::vector<std::pair<int, int>> elist;
        for (int i = 0; i < M; ++i) {
            for (int w : kadj[comp[i]]) {
                int j = lid[w];
                if (j >= 0) {
                    sub[i].push_back(j);
                    if (i < j) elist.push_back({i, j});
                }
            }
        }
        int diam = (M > 1) ? exact_diameter_ifub(M, sub) : 0;
        int n_bridges = 0, n_art = 0;
        if (M > 1) {
            std::vector<int> tin(M, -1), low(M, 0);
            std::vector<bool> is_art(M, false);
            int timer = 0;
            auto dfs = [&](auto&& self, int u, int par) -> void {
                tin[u] = low[u] = timer++;
                int children = 0;
                for (int w : sub[u]) {
                    if (w == par) continue;
                    if (tin[w] != -1) {
                        low[u] = std::min(low[u], tin[w]);
                    } else {
                        self(self, w, u);
                        low[u] = std::min(low[u], low[w]);
                        if (low[w] > tin[u]) ++n_bridges;
                        if (low[w] >= tin[u] && par != -1) is_art[u] = true;
                        ++children;
                    }
                }
                if (par == -1 && children > 1) is_art[u] = true;
            };
            dfs(dfs, 0, -1);
            for (bool f : is_art) if (f) ++n_art;
        }
        std::cout << "COMP pi=" << cpi[p] << " n=" << M << " m=" << elist.size()
                  << " diam=" << diam << " bridges=" << n_bridges << " art=" << n_art << "\n";
        std::cout << "EDGES";
        for (const auto& [u, v] : elist) std::cout << " " << u << " " << v;
        std::cout << "\n";
        for (int i = 0; i < M; ++i) lid[comp[i]] = -1;
    }
}

static void run_self_test() {
    std::cout << "=======================================================================\n";
    std::cout << "FULLERENE KEMPE CENSUS — C++17 SELF-TEST\n";
    std::cout << "=======================================================================\n";

    PlaneCubicGraph K4; K4.name = "K_4";
    K4.rot = {{1,2,3},{0,3,2},{0,1,3},{0,2,1}}; K4.finalize();
    auto LeK4 = leapfrog(K4, "Le(K_4)");
    auto Le2K4 = leapfrog(LeK4, "Le^2(K_4)");
    auto C20 = build_nanotube(5, 2);
    auto C60_Ih = leapfrog(C20, "C_60(I_h)");

    // Keyed by (graph order, Vigneron residue). Values follow NorthSectorStats.
    const std::map<std::pair<int, int>, NorthSectorStats> five_expected = {
        {{50, 1}, {{2784, 928, 928}, 4, 144, 224, 128}},
        {{50, 3}, {{1152, 384, 384}, 2, 64, 96, 32}},
        {{60, 0}, {{17664, 5888, 5888}, 4, 672, 1088, 768}},
        {{60, 2}, {{10752, 3584, 3584}, 4, 416, 672, 384}}
    };
    std::vector<PlaneCubicGraph> suite = {
        Le2K4,
        build_nanotube(5, 3), // C_30
        build_nanotube(5, 4), // C_40
        build_nanotube(5, 5), // C_50
        build_nanotube(5, 6), // C_60 (5-fold)
        build_nanotube(6, 3), // C_36
        build_nanotube(6, 4), // C_48
        C60_Ih,
    };

    for (const auto& G : suite) {
        const bool five_fold = G.name == "C_50(w=5)" || G.name == "C_60(w=5)";
        std::map<int, NorthSectorStats> north;
        auto r = analyze_graph(G, five_fold ? &north : nullptr);
        std::cout << std::left << std::setw(14) << r.name
                  << " V=" << std::setw(3) << r.V
                  << " |T|/6=" << std::setw(5) << r.T_mod6
                  << " |K|=" << std::setw(3) << r.K
                  << " b_conn=" << r.beta_conn
                  << " b_same=" << r.beta_same
                  << " |Kmax|=" << std::setw(5) << r.Kmax
                  << " diam=" << std::setw(2) << r.diam
                  << " d_max=" << std::setw(2) << r.d_max
                  << " art=" << r.n_art << "\n";

        if (five_fold) {
            require(r.K == 2 && north.size() == 2, "two five-fold components");
            for (const auto& [residue, stats] : north) {
                const auto& expected = five_expected.at({G.V, residue});
                require(stats.volume == expected.volume, "degree-weighted north sector volumes");
                require(stats.max_cross == expected.max_cross, "maximum cross-sector degree");
                require(stats.second_size == expected.second_size, "second-sector population");
                require(stats.second_cycles == expected.second_cycles, "second-sector interior cycles");
                require(stats.second_boundary == expected.second_boundary, "second-sector cut boundary");
                std::cout << "  residue=" << residue << " volumes=" << stats.volume[0] << ","
                          << stats.volume[1] << "," << stats.volume[2] << " max_cross=" << stats.max_cross
                          << " S2_size=" << stats.second_size << " S2_cycles=" << stats.second_cycles
                          << " S2_boundary=" << stats.second_boundary << "\n";
            }
        }
        if (G.name == "Le^2(K_4)") {
            require(r.V == 36 && r.T_mod6 == 30 && r.K == 2 && r.beta_conn == 8, "Theorem 3.5: Le^2(K_4) == 8");
        } else if (G.name == "C_30(w=5)") {
            require(r.Kmax == 40 && r.diam == 6 && r.d_max == 5, "C_30 w=5");
        } else if (G.name == "C_40(w=5)") {
            require(r.Kmax == 160 && r.diam == 7 && r.d_max == 9 && r.beta_same == 4, "C_40 w=5");
        } else if (G.name == "C_50(w=5)") {
            require(r.Kmax == 720 && r.diam == 10 && r.d_max == 13, "C_50 w=5");
        } else if (G.name == "C_60(w=5)") {
            require(r.Kmax == 3360 && r.diam == 11 && r.d_max == 15, "C_60 w=5");
        } else if (G.name == "C_36(w=6)") {
            require(r.Kmax == 152 && r.diam == 8 && r.d_max == 12 && r.beta_conn == 0, "C_36 w=6");
        } else if (G.name == "C_48(w=6)") {
            require(r.Kmax == 992 && r.diam == 7 && r.d_max == 18 && r.beta_conn == 4, "C_48 w=6");
        } else if (G.name == "C_60(I_h)") {
            require(r.T_mod6 == 3190 && r.K == 52 && r.beta_conn == 4 && r.beta_same == 4 &&
                    r.star_hub_exist == 1 && r.star_hub_univ == 1 &&
                    r.Kmax == 1680 && r.diam == 10 && r.n_bridges == 0 && r.n_art == 0,
                    "C_60(I_h) IPR benchmark");
        }
    }
    std::cout << "ALL 8 C++17 GRAPH SELF-TESTS PASSED.\n";
}

int main(int argc, char** argv) {
    try {
        if (argc == 2 && (std::string(argv[1]) == "--help" || std::string(argv[1]) == "-h")) {
            std::cout << "Usage: " << argv[0] << " [--self-test]\n"
                      << "       " << argv[0] << " --planar-code FILE\n"
                      << "       " << argv[0] << " --export-kmax FILE [ATLAS_INDEX ...]\n"
                      << "Atlas indices start at 1. Omitting indices exports all records.\n";
            return 0;
        }
        if (argc >= 3 && std::string(argv[1]) == "--export-kmax") {
            auto gs = read_plc(argv[2]);
            std::vector<int> targets;
            if (argc == 3) {
                for (int i = 1; i <= static_cast<int>(gs.size()); ++i) targets.push_back(i);
            } else {
                for (int a = 3; a < argc; ++a) targets.push_back(std::stoi(argv[a]));
            }
            for (int idx : targets) {
                require(idx >= 1 && idx <= static_cast<int>(gs.size()), "1-based record index out of range");
                export_kmax_record(gs[idx - 1], idx);
            }
            return 0;
        }
        if (argc == 3 && std::string(argv[1]) == "--planar-code") {
            auto gs = read_plc(argv[2]);
            std::map<int, int> bc, bs;
            int frag = 0, has1 = 0, has2 = 0, sh_exist = 0, sh_univ = 0, sh_tot = 0, tie_diff = 0;
            int strict_tunneling = 0;
            for (const auto& G : gs) {
                auto r = analyze_graph(G);
                bc[r.beta_conn]++; bs[r.beta_same]++;
                if (r.frag) ++frag;
                if (r.beta_same > r.beta_conn) ++strict_tunneling;
                if (r.has_singleton) ++has1;
                if (r.has_size2) ++has2;
                if (r.star_hub_exist >= 0) {
                    ++sh_tot;
                    if (r.star_hub_exist == 1) ++sh_exist;
                    if (r.star_hub_univ == 1) ++sh_univ;
                    if (r.star_hub_exist != r.star_hub_univ) ++tie_diff;
                }
            }
            std::cout << "Processed " << gs.size() << " graphs | frag=" << frag << " | has_1=" << has1 << " | has_2=" << has2
                      << " | star_hub_exist=" << sh_exist << "/" << sh_tot
                      << " | star_hub_univ=" << sh_univ << "/" << sh_tot
                      << " | tie_sensitive=" << tie_diff
                      << " | beta_conn=";
            for (auto [b, c] : bc) std::cout << "[" << b << ":" << c << "]";
            std::cout << " | beta_same=";
            for (auto [b, c] : bs) std::cout << "[" << b << ":" << c << "]";
            std::cout << " | strict=" << strict_tunneling << "\n";
            return 0;
        }
        require(argc == 1 || (argc == 2 && std::string(argv[1]) == "--self-test"),
                "unrecognized or incomplete arguments (see --help)");
        run_self_test();
    } catch (const std::exception& ex) {
        std::cerr << "ERROR: " << ex.what() << "\n";
        return 1;
    }
    return 0;
}
