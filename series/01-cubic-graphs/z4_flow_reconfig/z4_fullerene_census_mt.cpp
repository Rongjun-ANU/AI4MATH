// Gemini 4 Neon, GPT 6.3 Astra and Igniz
#include <algorithm>
#include <array>
#include <atomic>
#include <stdexcept>
#include <chrono>
#include <cstdint>
#include <deque>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <tuple>
#include <unordered_map>
#include <vector>

using namespace std;

// ============================================================
// Part 1: Exact Fowler-Manolopoulos Face-Spiral Fullerene Generator
// ============================================================

struct DualTriangulation {
    int F;
    vector<int> deg;
    vector<vector<int>> adj; // cyclic ccw neighbor list
};

struct CubicGraph {
    int n;
    int m;
    vector<pair<int,int>> edges;
    int hex_adj;
    vector<int> canonical_spiral;
};

bool build_dual_from_spiral(const vector<int>& d, DualTriangulation& out) {
    int F = (int)d.size();
    vector<vector<int>> adj(F);
    auto add_edge = [&](int u, int v) -> bool {
        if (u == v) return false;
        if ((int)adj[u].size() >= d[u] || (int)adj[v].size() >= d[v]) return false;
        for (int x : adj[u]) if (x == v) return false;
        adj[u].push_back(v);
        adj[v].push_back(u);
        return true;
    };

    if (F < 12) return false;
    if (!add_edge(0, 1) || !add_edge(1, 2) || !add_edge(2, 0)) return false;

    deque<int> B = {0, 1, 2};
    for (int i = 3; i < F; ++i) {
        if (B.size() < 2) return false;
        if (i == F - 1) {
            if ((int)B.size() != d[i]) return false;
            for (int u : B) if (!add_edge(i, u)) return false;
            B.clear();
            break;
        }
        if (!add_edge(i, B.back()) || !add_edge(i, B.front())) return false;
        while (!B.empty() && (int)adj[B.front()].size() == d[B.front()]) {
            B.pop_front();
            if (B.size() < 2) return false;
            if ((int)adj[i].size() >= d[i]) return false;
            if (!add_edge(i, B.front())) return false;
        }
        while (!B.empty() && (int)adj[B.back()].size() == d[B.back()]) {
            B.pop_back();
            if (B.size() < 2) return false;
            if (!add_edge(i, B.back())) return false;
        }
        if ((int)adj[i].size() >= d[i]) return false;
        B.push_back(i);
    }

    for (int u = 0; u < F; ++u) if ((int)adj[u].size() != d[u]) return false;

    vector<vector<int>> cyc_adj(F);
    for (int u = 0; u < F; ++u) {
        int du = d[u];
        const auto& nbrs = adj[u];
        vector<int> order;
        order.reserve(du);
        vector<bool> used(du, false);
        order.push_back(nbrs[0]);
        used[0] = true;
        for (int step = 1; step < du; ++step) {
            int cur = order.back();
            int nxt = -1;
            for (int j = 0; j < du; ++j) {
                if (!used[j]) {
                    bool is_adj = false;
                    for (int x : adj[cur]) if (x == nbrs[j]) { is_adj = true; break; }
                    if (is_adj) { nxt = j; break; }
                }
            }
            if (nxt == -1) return false;
            used[nxt] = true;
            order.push_back(nbrs[nxt]);
        }
        bool closes = false;
        for (int x : adj[order.back()]) if (x == order.front()) { closes = true; break; }
        if (!closes) return false;
        cyc_adj[u] = move(order);
    }

    vector<bool> oriented(F, false);
    oriented[0] = true;
    queue<int> q;
    q.push(0);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        int du = (int)cyc_adj[u].size();
        for (int k = 0; k < du; ++k) {
            int v = cyc_adj[u][k];
            int w = cyc_adj[u][(k + 1) % du];
            int dv = (int)cyc_adj[v].size();
            int pos_w = -1;
            for (int j = 0; j < dv; ++j) if (cyc_adj[v][j] == w) { pos_w = j; break; }
            if (pos_w == -1) return false;
            bool ok_dir = (cyc_adj[v][(pos_w + 1) % dv] == u);
            if (!oriented[v]) {
                if (!ok_dir) {
                    reverse(cyc_adj[v].begin(), cyc_adj[v].end());
                    pos_w = -1;
                    for (int j = 0; j < dv; ++j) if (cyc_adj[v][j] == w) { pos_w = j; break; }
                    if (cyc_adj[v][(pos_w + 1) % dv] != u) return false;
                }
                oriented[v] = true;
                q.push(v);
            } else {
                if (!ok_dir) return false;
            }
        }
    }
    for (int u = 0; u < F; ++u) if (!oriented[u]) return false;

    out.F = F;
    out.deg = d;
    out.adj = move(cyc_adj);
    return true;
}

vector<int> canonical_spiral_of_dual(const DualTriangulation& T) {
    int F = T.F;
    vector<int> best;

    vector<vector<int>> next_ccw(F, vector<int>(F, -1));
    vector<vector<int>> next_cw(F, vector<int>(F, -1));
    for (int u = 0; u < F; ++u) {
        int du = (int)T.adj[u].size();
        for (int k = 0; k < du; ++k) {
            int v = T.adj[u][k];
            next_ccw[u][v] = T.adj[u][(k + 1) % du];
            next_cw[u][v]  = T.adj[u][(k + du - 1) % du];
        }
    }

    vector<int> vis(F), rem_deg(F);
    vector<int> pent_pos;
    pent_pos.reserve(12);

    for (int dir = 0; dir < 2; ++dir) {
        const auto& nxt_fn = (dir == 0 ? next_ccw : next_cw);
        for (int u0 = 0; u0 < F; ++u0) {
            if (T.deg[u0] != 5) continue;
            for (int v0 : T.adj[u0]) {
                fill(vis.begin(), vis.end(), 0);
                for (int i = 0; i < F; ++i) rem_deg[i] = T.deg[i];
                pent_pos.clear();

                int w0 = nxt_fn[u0][v0];
                vis[u0] = vis[v0] = vis[w0] = 1;
                rem_deg[u0] -= 2; rem_deg[v0] -= 2; rem_deg[w0] -= 2;
                if (T.deg[u0] == 5) pent_pos.push_back(0);
                if (T.deg[v0] == 5) pent_pos.push_back(1);
                if (T.deg[w0] == 5) pent_pos.push_back(2);

                deque<int> B = {u0, v0, w0};
                bool ok = true;
                for (int step = 3; step < F; ++step) {
                    int x = nxt_fn[B.front()][B.back()];
                    if (x == -1 || vis[x]) { ok = false; break; }
                    vis[x] = 1;
                    if (T.deg[x] == 5) pent_pos.push_back(step);

                    if (step == F - 1) {
                        for (int b : B) {
                            if (nxt_fn[x][b] == -1) { ok = false; break; }
                            rem_deg[b]--;
                            rem_deg[x]--;
                        }
                        break;
                    }
                    rem_deg[x] -= 2;
                    rem_deg[B.back()]--;
                    rem_deg[B.front()]--;
                    if (rem_deg[B.back()] < 0 || rem_deg[B.front()] < 0 || rem_deg[x] < 0) { ok = false; break; }

                    while (!B.empty() && rem_deg[B.front()] == 0) {
                        B.pop_front();
                        if (B.size() < 2) { ok = false; break; }
                        if (nxt_fn[x][B.front()] == -1) { ok = false; break; }
                        rem_deg[x]--;
                        rem_deg[B.front()]--;
                        if (rem_deg[x] < 0 || rem_deg[B.front()] < 0) { ok = false; break; }
                    }
                    if (!ok) break;
                    while (!B.empty() && rem_deg[B.back()] == 0) {
                        B.pop_back();
                        if (B.size() < 2) { ok = false; break; }
                        if (nxt_fn[x][B.back()] == -1) { ok = false; break; }
                        rem_deg[x]--;
                        rem_deg[B.back()]--;
                        if (rem_deg[x] < 0 || rem_deg[B.back()] < 0) { ok = false; break; }
                    }
                    if (!ok || rem_deg[x] <= 0) { ok = false; break; }
                    B.push_back(x);
                }

                if (ok && (int)pent_pos.size() == 12) {
                    bool all0 = true;
                    for (int i = 0; i < F; ++i) if (rem_deg[i] != 0) { all0 = false; break; }
                    if (all0 && (best.empty() || pent_pos < best)) {
                        best = pent_pos;
                    }
                }
            }
        }
    }
    return best;
}

CubicGraph dual_to_cubic(const DualTriangulation& T, const vector<int>& canon) {
    int F = T.F;
    map<array<int,3>, int> tri_id;
    vector<array<int,3>> tris;
    for (int u = 0; u < F; ++u) {
        int du = (int)T.adj[u].size();
        for (int k = 0; k < du; ++k) {
            int v = T.adj[u][k];
            int w = T.adj[u][(k + 1) % du];
            array<int,3> t = {u, v, w};
            sort(t.begin(), t.end());
            if (!tri_id.count(t)) {
                int id = (int)tris.size();
                tri_id[t] = id;
                tris.push_back(t);
            }
        }
    }
    int n = (int)tris.size();
    if (n != 2 * (F - 2)) throw logic_error("wrong dual order");

    map<pair<int,int>, vector<int>> edge_tris;
    for (int tid = 0; tid < n; ++tid) {
        auto t = tris[tid];
        edge_tris[{t[0], t[1]}].push_back(tid);
        edge_tris[{t[0], t[2]}].push_back(tid);
        edge_tris[{t[1], t[2]}].push_back(tid);
    }

    CubicGraph G;
    G.n = n;
    G.canonical_spiral = canon;
    G.hex_adj = 0;
    for (const auto& [de, tv] : edge_tris) {
        if (tv.size() != 2) throw logic_error("invalid dual edge");
        G.edges.push_back({min(tv[0], tv[1]), max(tv[0], tv[1])});
        if (T.deg[de.first] == 6 && T.deg[de.second] == 6) G.hex_adj++;
    }
    sort(G.edges.begin(), G.edges.end());
    G.m = (int)G.edges.size();
    if (G.m != 3 * n / 2) throw logic_error("wrong edge count");
    return G;
}

vector<CubicGraph> generate_all_fullerenes(int n) {
    int F = n / 2 + 2;
    int num6 = F - 12;
    set<vector<int>> seen_canon;
    vector<CubicGraph> result;

    struct State {
        int i, rem5, rem6;
        vector<int> d;
        vector<vector<int>> adj;
        deque<int> B;
    };

    auto try_step = [&](const State& st, int deg_i, State& nxt) -> bool {
        int i = st.i;
        nxt = st;
        nxt.d.push_back(deg_i);
        nxt.adj.emplace_back();
        if (deg_i == 5) nxt.rem5--; else nxt.rem6--;
        nxt.i = i + 1;

        auto add_e = [&](int u, int v) -> bool {
            if (u == v) return false;
            if ((int)nxt.adj[u].size() >= nxt.d[u] || (int)nxt.adj[v].size() >= nxt.d[v]) return false;
            for (int x : nxt.adj[u]) if (x == v) return false;
            nxt.adj[u].push_back(v);
            nxt.adj[v].push_back(u);
            return true;
        };

        if (i == 0) { nxt.B.push_back(0); return true; }
        if (i == 1) { if (!add_e(0, 1)) return false; nxt.B.push_back(1); return true; }
        if (i == 2) { if (!add_e(0, 2) || !add_e(1, 2)) return false; nxt.B.push_back(2); return true; }
        if (i == F - 1) {
            if ((int)nxt.B.size() != deg_i) return false;
            for (int u : nxt.B) if (!add_e(i, u)) return false;
            for (int u = 0; u < F; ++u) if ((int)nxt.adj[u].size() != nxt.d[u]) return false;
            nxt.B.clear();
            return true;
        }
        if (nxt.B.size() < 2) return false;
        if (!add_e(i, nxt.B.back()) || !add_e(i, nxt.B.front())) return false;
        while (!nxt.B.empty() && (int)nxt.adj[nxt.B.front()].size() == nxt.d[nxt.B.front()]) {
            nxt.B.pop_front();
            if (nxt.B.size() < 2) return false;
            if (!add_e(i, nxt.B.front())) return false;
        }
        while (!nxt.B.empty() && (int)nxt.adj[nxt.B.back()].size() == nxt.d[nxt.B.back()]) {
            nxt.B.pop_back();
            if (nxt.B.size() < 2) return false;
            if (!add_e(i, nxt.B.back())) return false;
        }
        if ((int)nxt.adj[i].size() >= deg_i) return false;
        nxt.B.push_back(i);

        int rem_verts = F - 1 - i;
        if ((int)nxt.B.size() > 3 * rem_verts + 6) return false;
        return true;
    };

    function<void(const State&)> dfs = [&](const State& st) {
        if (st.i == F) {
            DualTriangulation T;
            if (build_dual_from_spiral(st.d, T)) {
                auto canon = canonical_spiral_of_dual(T);
                if (!canon.empty() && !seen_canon.count(canon)) {
                    seen_canon.insert(canon);
                    result.push_back(dual_to_cubic(T, canon));
                }
            }
            return;
        }
        if (st.i == 0) {
            State nxt;
            if (try_step(st, 5, nxt)) dfs(nxt);
            return;
        }
        if (st.rem5 > 0) { State nxt; if (try_step(st, 5, nxt)) dfs(nxt); }
        if (st.rem6 > 0) { State nxt; if (try_step(st, 6, nxt)) dfs(nxt); }
    };

    State init{0, 12, num6, {}, {}, {}};
    dfs(init);
    sort(result.begin(), result.end(), [](const CubicGraph& a, const CubicGraph& b) {
        return a.canonical_spiral < b.canonical_spiral;
    });
    return result;
}

// ============================================================
// Part 2: Optimized __uint128_t V_4 & Z_4 Branching Solver
// - O(N*n) hash-table Kempe-cycle pass for V4 at b=0
// - O(N*n) hash-table +2 cycle-flip pass for Z4 at b=0
// - Component-grouped early-break scan for b >= 2
// ============================================================

using u128 = unsigned __int128;

struct FlowKey {
    u128 lo, hi;
    bool operator==(const FlowKey& o) const { return lo == o.lo && hi == o.hi; }
};

struct FlowKeyHash {
    size_t operator()(const FlowKey& k) const {
        uint64_t a = (uint64_t)k.lo ^ (uint64_t)(k.lo >> 64);
        uint64_t b = (uint64_t)k.hi ^ (uint64_t)(k.hi >> 64);
        uint64_t h = a * 0x9e3779b97f4a7c15ULL ^ (b + 0x9e3779b97f4a7c15ULL + (a << 6) + (a >> 2));
        return (size_t)h;
    }
};

struct FlowResult {
    int num_flows;
    int c0_v4, beta_v4;
    int c0_z4, c2_z4, c4_z4, beta_z4;
};

struct DSU {
    vector<int> p, sz;
    int comps;
    DSU(int n) : p(n), sz(n, 1), comps(n) { iota(p.begin(), p.end(), 0); }
    int find(int x) {
        while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; }
        return x;
    }
    bool unite(int a, int b) {
        a = find(a); b = find(b);
        if (a == b) return false;
        if (sz[a] > sz[b]) swap(a, b);
        p[a] = b;
        sz[b] += sz[a];
        comps--;
        return true;
    }
};

FlowResult analyze_fullerene_flows(const CubicGraph& G) {
    int n = G.n;
    int m = G.m;
    if (n > 64 || m > 128) throw logic_error("graph exceeds bitset capacity");

    vector<array<pair<int,int>, 3>> v_adj(n);
    vector<array<int, 3>> v_nbr(n);
    vector<int> deg_cnt(n, 0);
    vector<u128> inc_mask(n, 0);

    for (int ei = 0; ei < m; ++ei) {
        int u = G.edges[ei].first;
        int v = G.edges[ei].second;
        if (u < 0 || u >= v || v >= n || deg_cnt[u] >= 3 || deg_cnt[v] >= 3 ||
            (ei && G.edges[ei-1] >= G.edges[ei])) throw logic_error("invalid edge");
        v_adj[u][deg_cnt[u]] = {ei, +1};
        v_nbr[u][deg_cnt[u]] = v;
        deg_cnt[u]++;
        v_adj[v][deg_cnt[v]] = {ei, -1};
        v_nbr[v][deg_cnt[v]] = u;
        deg_cnt[v]++;
        inc_mask[u] |= (u128(1) << ei);
        inc_mask[v] |= (u128(1) << ei);
    }

    if (m * 2 != n * 3) throw logic_error("noncubic graph");
    // BFS edge ordering
    vector<int> edge_order;
    edge_order.reserve(m);
    vector<bool> seen_e(m, false), seen_v(n, false);
    queue<int> q;
    q.push(0); seen_v[0] = true;
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (int k = 0; k < 3; ++k) {
            int ei = v_adj[u][k].first;
            if (!seen_e[ei]) {
                seen_e[ei] = true;
                edge_order.push_back(ei);
                int w = v_nbr[u][k];
                if (!seen_v[w]) { seen_v[w] = true; q.push(w); }
            }
        }
    }
    if (int(edge_order.size()) != m) throw logic_error("disconnected input");
    vector<int> pos(m);
    for (int i = 0; i < m; ++i) pos[edge_order[i]] = i;
    vector<vector<int>> checks_at(m);
    for (int v = 0; v < n; ++v) {
        int last = max({pos[v_adj[v][0].first], pos[v_adj[v][1].first], pos[v_adj[v][2].first]});
        checks_at[last].push_back(v);
    }

    auto enumerate_flows = [&](bool is_z4) -> vector<FlowKey> {
        vector<int> vals(m, 0);
        vector<FlowKey> flows;
        function<void(int)> dfs = [&](int step) {
            if (step == m) {
                u128 lo = 0, hi = 0;
                for (int ei = 0; ei < m; ++ei) {
                    if (vals[ei] & 1) lo |= (u128(1) << ei);
                    if (vals[ei] & 2) hi |= (u128(1) << ei);
                }
                flows.push_back({lo, hi});
                return;
            }
            int ei = edge_order[step];
            int u = G.edges[ei].first, v = G.edges[ei].second;
            int forced = 0;
            for (int w : {u, v}) {
                int un = 0;
                for (int k = 0; k < 3; ++k) if (vals[v_adj[w][k].first] == 0) un++;
                if (un == 1) {
                    int cand = 0;
                    if (is_z4) {
                        int s = 0, ms = 0;
                        for (int k = 0; k < 3; ++k) {
                            int e2 = v_adj[w][k].first, sgn = v_adj[w][k].second;
                            if (e2 == ei) ms = sgn;
                            else s += sgn * vals[e2];
                        }
                        cand = ((-ms * s) % 4 + 4) % 4;
                    } else {
                        int s = 0;
                        for (int k = 0; k < 3; ++k) {
                            int e2 = v_adj[w][k].first;
                            if (e2 != ei) s ^= vals[e2];
                        }
                        cand = s;
                    }
                    if (cand == 0) return;
                    if (forced != 0 && forced != cand) return;
                    forced = cand;
                }
            }
            int lo_v = forced ? forced : 1;
            int hi_v = forced ? forced : 3;
            for (int val = lo_v; val <= hi_v; ++val) {
                vals[ei] = val;
                bool ok = true;
                for (int w : checks_at[step]) {
                    if (is_z4) {
                        int s = 0;
                        for (int k = 0; k < 3; ++k) s += v_adj[w][k].second * vals[v_adj[w][k].first];
                        if ((s & 3) != 0) { ok = false; break; }
                    } else {
                        int s = vals[v_adj[w][0].first] ^ vals[v_adj[w][1].first] ^ vals[v_adj[w][2].first];
                        if (s != 0) { ok = false; break; }
                    }
                }
                if (ok) dfs(step + 1);
            }
            vals[ei] = 0;
        };
        dfs(0);
        return flows;
    };

    auto f_v4 = enumerate_flows(false);
    auto f_z4 = enumerate_flows(true);
    if (f_v4.empty() || f_v4.size() != f_z4.size()) throw logic_error("flow count mismatch");
    int N = (int)f_z4.size();

    // Fast connected-support check with early n3 abort!
    auto is_valid_move = [&](u128 diff, int max_n3) -> bool {
        int n3 = 0;
        uint64_t active = 0;
        int start_v = -1;
        for (int v = 0; v < n; ++v) {
            u128 inter = diff & inc_mask[v];
            if (inter) {
                if (inter == inc_mask[v]) {
                    if (++n3 > max_n3) return false;
                }
                active |= (1ULL << v);
                if (start_v == -1) start_v = v;
            }
        }
        if (start_v == -1) return false;
        uint64_t vis = (1ULL << start_v);
        int qbuf[64];
        int head = 0, tail = 0;
        qbuf[tail++] = start_v;
        while (head < tail) {
            int x = qbuf[head++];
            for (int k = 0; k < 3; ++k) {
                int ei = v_adj[x][k].first;
                if ((diff >> ei) & 1) {
                    int y = v_nbr[x][k];
                    if (!(vis & (1ULL << y))) {
                        vis |= (1ULL << y);
                        qbuf[tail++] = y;
                    }
                }
            }
        }
        return vis == active;
    };

    // Component-grouped merge at threshold b:
    // Collects current components, sorts smallest first, and for each pair of distinct components
    // checks for a single witness edge (breaking immediately upon merge!).
    auto merge_components_at_b = [&](const vector<FlowKey>& flows, DSU& dsu, int b) {
        if (dsu.comps <= 1) return;
        // Group members by root
        unordered_map<int, vector<int>> groups;
        groups.reserve(dsu.comps * 2);
        for (int i = 0; i < N; ++i) groups[dsu.find(i)].push_back(i);
        vector<int> roots;
        roots.reserve(groups.size());
        for (auto& [r, _] : groups) roots.push_back(r);
        sort(roots.begin(), roots.end(), [&](int a, int b_) {
            return groups[a].size() < groups[b_].size();
        });

        int R = (int)roots.size();
        for (int ia = 0; ia < R && dsu.comps > 1; ++ia) {
            int ra = roots[ia];
            const auto& ga = groups[ra];
            for (int ib = ia + 1; ib < R && dsu.comps > 1; ++ib) {
                int rb = roots[ib];
                if (dsu.find(ra) == dsu.find(rb)) continue;
                const auto& gb = groups[rb];
                bool merged = false;
                for (int u : ga) {
                    u128 ulo = flows[u].lo, uhi = flows[u].hi;
                    for (int v : gb) {
                        u128 diff = (ulo ^ flows[v].lo) | (uhi ^ flows[v].hi);
                        if (is_valid_move(diff, b)) {
                            dsu.unite(ra, rb);
                            merged = true;
                            break;
                        }
                    }
                    if (merged) break;
                }
            }
        }
    };

    // --- Solve V4 ---
    FlowResult res{};
    res.num_flows = N;
    {
        unordered_map<FlowKey, int, FlowKeyHash> idx_map;
        idx_map.reserve(N * 2);
        for (int i = 0; i < N; ++i)
            if (!idx_map.emplace(f_v4[i],i).second) throw logic_error("duplicate flow");

        DSU dsu(N);
        // O(N * n) exact b=0 Kempe-cycle pass!
        for (int i = 0; i < N; ++i) {
            u128 lo = f_v4[i].lo, hi = f_v4[i].hi;
            // 3 color-class masks: c1 = lo & ~hi, c2 = ~lo & hi, c3 = lo & hi
            // Kempe swap of {cA, cB} (avoiding color c_fixed in {1,2,3}):
            // XORs every edge in the cycle with c_fixed!
            for (int c_fixed = 1; c_fixed <= 3; ++c_fixed) {
                u128 fixed_mask = (c_fixed == 1) ? (lo & ~hi) : (c_fixed == 2 ? (~lo & hi) : (lo & hi));
                uint64_t vis = 0;
                for (int s = 0; s < n; ++s) {
                    if (vis & (1ULL << s)) continue;
                    u128 cyc = 0;
                    int cur = s, prev = -1;
                    while (true) {
                        vis |= (1ULL << cur);
                        int nxt = -1, nxt_e = -1;
                        for (int k = 0; k < 3; ++k) {
                            int ei = v_adj[cur][k].first;
                            int nb = v_nbr[cur][k];
                            if (!((fixed_mask >> ei) & 1) && nb != prev) {
                                nxt = nb; nxt_e = ei; break;
                            }
                        }
                        if (nxt_e < 0) throw logic_error("broken cycle");
                        cyc |= (u128(1) << nxt_e);
                        if (nxt == s) break;
                        prev = cur; cur = nxt;
                    }
                    u128 nlo = lo ^ ((c_fixed & 1) ? cyc : u128(0));
                    u128 nhi = hi ^ ((c_fixed & 2) ? cyc : u128(0));
                    auto it = idx_map.find({nlo, nhi});
                    if (it == idx_map.end()) throw logic_error("missing Kempe swap");
                    dsu.unite(i, it->second);
                }
            }
        }
        res.c0_v4 = dsu.comps;
        res.beta_v4 = (dsu.comps == 1) ? 0 : -1;
        for (int b = 2; b <= n && dsu.comps > 1; b += 2) {
            merge_components_at_b(f_v4, dsu, b);
            if (dsu.comps == 1) { res.beta_v4 = b; break; }
        }
    }

    // --- Solve Z4 ---
    {
        unordered_map<FlowKey, int, FlowKeyHash> idx_map;
        idx_map.reserve(N * 2);
        for (int i = 0; i < N; ++i)
            if (!idx_map.emplace(f_z4[i],i).second) throw logic_error("duplicate flow");

        DSU dsu(N);
        // Step 1: O(N * n) exact Type-1 (+2 cycle flip on each cycle of F(f))
        // Note: in Z4, adding 2 to odd edge (1 <-> 3) simply flips its hi bit (lo stays 1)!
        for (int i = 0; i < N; ++i) {
            u128 lo = f_z4[i].lo, hi = f_z4[i].hi;
            // F(f) = edges with val in {1,3} = edges with lo == 1!
            uint64_t vis = 0;
            for (int s = 0; s < n; ++s) {
                if (vis & (1ULL << s)) continue;
                u128 cyc = 0;
                int cur = s, prev = -1;
                while (true) {
                    vis |= (1ULL << cur);
                    int nxt = -1, nxt_e = -1;
                    for (int k = 0; k < 3; ++k) {
                        int ei = v_adj[cur][k].first;
                        int nb = v_nbr[cur][k];
                        if (((lo >> ei) & 1) && nb != prev) {
                            nxt = nb; nxt_e = ei; break;
                        }
                    }
                    if (nxt_e < 0) throw logic_error("broken cycle");
                    cyc |= (u128(1) << nxt_e);
                    if (nxt == s) break;
                    prev = cur; cur = nxt;
                }
                auto it = idx_map.find({lo, hi ^ cyc});
                if (it == idx_map.end()) throw logic_error("missing cycle flip");
                dsu.unite(i, it->second);
            }
        }
        // Step 2: Type-2 (+/-1 cycle moves at b=0) via component-grouped scan!
        merge_components_at_b(f_z4, dsu, 0);
        res.c0_z4 = dsu.comps;
        res.c2_z4 = dsu.comps;
        res.c4_z4 = dsu.comps;
        res.beta_z4 = (dsu.comps == 1) ? 0 : -1;

        for (int b = 2; b <= n && dsu.comps > 1; b += 2) {
            merge_components_at_b(f_z4, dsu, b);
            if (b == 2) res.c2_z4 = res.c4_z4 = dsu.comps;
            if (b == 4) res.c4_z4 = dsu.comps;
            if (dsu.comps == 1) { res.beta_z4 = b; break; }
        }
    }

    if (res.beta_z4 < 0 || res.beta_v4 < 0) throw logic_error("unresolved threshold");
    return res;
}

int main(int argc, char** argv) {
    int min_n = 20, max_n = 50;
    string csv_path = "census.csv";
    int n_threads = max(1u, thread::hardware_concurrency());
    if (argc >= 2) min_n = stoi(argv[1]);
    if (argc >= 3) max_n = stoi(argv[2]);
    if (argc >= 4) csv_path = argv[3];
    if (argc >= 5) n_threads = stoi(argv[4]);
    if (argc > 5 || min_n < 20 || max_n > 50 || min_n > max_n ||
        min_n % 2 || max_n % 2 || n_threads < 1) {
        cerr << "Use even orders 20 <= min <= max <= 50 and a positive thread count.\n";
        return 2;
    }

    map<int, int> known_counts = {
        {20,1}, {22,0}, {24,1}, {26,1}, {28,2}, {30,3}, {32,6}, {34,6},
        {36,15}, {38,17}, {40,40}, {42,45}, {44,89}, {46,116}, {48,199}, {50,271}
    };

    ofstream csv(csv_path);
    if (!csv) { cerr << "Cannot open output file\n"; return 2; }
    csv << "n,iso_idx,hex_adj,num_flows,c0_v4,beta_v4,c0_z4,c2_z4,c4_z4,beta_z4,spiral,edges\n";

    auto t_start = chrono::steady_clock::now();
    int total_iso = 0;
    map<pair<int,int>, int> beta_joint;
    int z4_conn_count = 0;
    int max_beta_z4 = 0;
    string max_beta_z4_id;

    cout << "=== Multi-Threaded C++20 Fullerene Z_4 vs V_4 Census (C" << min_n << "..C" << max_n
         << ", threads=" << n_threads << ") ===\n";
    cout << left << setw(5) << "n" << setw(6) << "#iso" << setw(10) << "max|F|"
         << setw(16) << "beta_V4 hist" << setw(20) << "beta_Z4 hist"
         << setw(10) << "c0_Z4 min" << setw(9) << "gen(s)" << setw(9) << "solv(s)" << "\n";
    cout << string(85, '-') << "\n" << flush;

    for (int n = min_n; n <= max_n; n += 2) {
        auto tg0 = chrono::steady_clock::now();
        auto graphs = generate_all_fullerenes(n);
        auto tg1 = chrono::steady_clock::now();
        double dt_gen = chrono::duration<double>(tg1 - tg0).count();

        if (known_counts.count(n) && (int)graphs.size() != known_counts[n]) {
            cerr << "ERROR: C" << n << " generated " << graphs.size()
                 << " isomers, expected " << known_counts[n] << "!\n";
            return 1;
        }

        int K = (int)graphs.size();
        vector<FlowResult> results(K);
        atomic<int> next_idx{0};

        auto ts0 = chrono::steady_clock::now();
        vector<thread> workers;
        int nt = min(n_threads, max(1, K));
        for (int t = 0; t < nt; ++t) {
            workers.emplace_back([&]() {
                while (true) {
                    int idx = next_idx.fetch_add(1);
                    if (idx >= K) break;
                    results[idx] = analyze_fullerene_flows(graphs[idx]);
                }
            });
        }
        for (auto& w : workers) w.join();
        auto ts1 = chrono::steady_clock::now();
        double dt_solv = chrono::duration<double>(ts1 - ts0).count();

        map<int,int> hv4, hz4;
        int maxF = 0, min_c0_z4 = 1e9;
        for (int idx = 0; idx < K; ++idx) {
            const auto& G = graphs[idx];
            const auto& r = results[idx];
            total_iso++;
            hv4[r.beta_v4]++;
            hz4[r.beta_z4]++;
            beta_joint[{r.beta_v4, r.beta_z4}]++;
            if (r.beta_z4 == 0) z4_conn_count++;
            if (r.num_flows > maxF) maxF = r.num_flows;
            if (r.c0_z4 < min_c0_z4) min_c0_z4 = r.c0_z4;
            if (r.beta_z4 > max_beta_z4) {
                max_beta_z4 = r.beta_z4;
                max_beta_z4_id = "C" + to_string(n) + "#" + to_string(idx + 1);
            }
            ostringstream sp;
            for (int k = 0; k < (int)G.canonical_spiral.size(); ++k) {
                if (k) sp << "-";
                sp << (G.canonical_spiral[k] + 1);
            }
            csv << n << "," << (idx + 1) << "," << G.hex_adj << "," << r.num_flows << ","
                << r.c0_v4 << "," << r.beta_v4 << "," << r.c0_z4 << "," << r.c2_z4 << ","
                << r.c4_z4 << "," << r.beta_z4 << "," << sp.str() << ",";
            for (size_t t = 0; t < G.edges.size(); ++t) {
                const auto [u,v] = G.edges[t];
                if (t) csv << ' ';
                csv << u << "-" << v;
            }
            csv << '\n';
        }
        csv.flush();
        if (!csv) { cerr << "Census write failed\n"; return 2; }

        auto fmt_hist = [](const map<int,int>& h) {
            ostringstream os;
            bool first = true;
            for (auto [k, v] : h) { if (!first) os << " "; os << k << ":" << v; first = false; }
            return os.str();
        };

        cout << left << setw(5) << n << setw(6) << K << setw(10) << maxF
             << setw(16) << fmt_hist(hv4) << setw(20) << fmt_hist(hz4)
             << setw(10) << (K == 0 ? 0 : min_c0_z4)
             << fixed << setprecision(2) << setw(9) << dt_gen << setw(9) << dt_solv << "\n" << flush;
    }

    auto t_end = chrono::steady_clock::now();
    double total_t = chrono::duration<double>(t_end - t_start).count();
    cout << string(85, '-') << "\n";
    cout << "Total isomers processed: " << total_iso << " (elapsed " << fixed << setprecision(2) << total_t << "s)\n";
    cout << "Z4-flow-connected (beta_Z4 == 0) fullerenes: " << z4_conn_count << "\n";
    cout << "Max beta_Z4 observed: " << max_beta_z4 << " (first seen at " << max_beta_z4_id << ")\n";
    cout << "Joint distribution (beta_V4, beta_Z4):\n";
    for (auto [kv, cnt] : beta_joint) {
        cout << "  (V4=" << kv.first << ", Z4=" << kv.second << "): " << cnt << "\n";
    }
    return 0;
}
