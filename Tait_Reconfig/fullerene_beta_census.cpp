// =============================================================================
// fullerene_beta_census.cpp
// =============================================================================
// Unified C++17 numerical census program for:
//   "Branching Complexity of Tait-Coloring Reconfiguration on Plane Cubic
//    Graphs and Fullerenes"
//
// Modes (all 128-bit bit-parallel, supporting n <= 128 vertices):
//   --mode census [min_n max_n]  Exhaustive fullerene census C_{min_n}..C_{max_n}
//                                (default 20..50: all 812 isomers, OEIS A007894)
//   --mode ipr                   Exhaustive IPR census C_60..C_80 (all 18 isomers)
//   --mode leapfrog              C_28(T_d) vs. C_84(T_d) = Le(C_28(T_d)) contrast
//   --mode all                   Runs census(20..50) + ipr(C_60..C_80) + leapfrog
//
// Compilation & Usage:
//   g++ -O3 -std=c++17 fullerene_beta_census.cpp -o fullerene_beta_census
//   ./fullerene_beta_census --mode census 20 50
//   ./fullerene_beta_census --mode ipr
//   ./fullerene_beta_census --mode leapfrog
//   ./fullerene_beta_census --mode all
// =============================================================================

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <iomanip>
#include <iostream>
#include <map>
#include <queue>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;

struct Fullerene {
    int n = 0, F = 0, aut_size = 0;
    vector<int> dual_deg;
    vector<vector<int>> dual_adj;
    vector<vector<int>> adj;
};

// Canonical planar-dual BFS code over all directed flags starting at pentagons.
vector<int> canonical_dual(int F, const vector<vector<int>>& adj) {
    vector<int> best;
    vector<int> id(F), order(F), ref_nb(F);
    for (int start = 0; start < F; ++start) {
        if (static_cast<int>(adj[start].size()) != 5) continue;
        for (int dir = 0; dir < 2; ++dir) {
            for (int k = 0; k < 5; ++k) {
                fill(id.begin(), id.end(), -1);
                fill(ref_nb.begin(), ref_nb.end(), -1);
                vector<int> code;
                code.reserve(7 * F);
                int head = 0, tail = 0;
                id[start] = 0;
                order[tail++] = start;
                int first_nb = adj[start][k];
                id[first_nb] = 1;
                order[tail++] = first_nb;
                ref_nb[start] = first_nb;
                ref_nb[first_nb] = start;
                int cmp_state = best.empty() ? -1 : 0;
                while (head < tail) {
                    int u = order[head++];
                    int d = static_cast<int>(adj[u].size());
                    code.push_back(d);
                    int pos = 0;
                    while (adj[u][pos] != ref_nb[u]) ++pos;
                    for (int i = 0; i < d; ++i) {
                        int idx = (dir == 0) ? (pos + i) % d : (pos - i + d) % d;
                        int v = adj[u][idx];
                        if (id[v] == -1) {
                            id[v] = tail;
                            ref_nb[v] = u;
                            order[tail++] = v;
                        }
                        code.push_back(id[v]);
                    }
                    if (cmp_state == 0) {
                        int sz = static_cast<int>(code.size());
                        for (int j = sz - d - 1; j < sz; ++j) {
                            if (code[j] != best[j]) {
                                cmp_state = (code[j] < best[j]) ? -1 : 1;
                                break;
                            }
                        }
                        if (cmp_state == 1) break;
                    }
                }
                if (cmp_state == -1) best = move(code);
            }
        }
    }
    return best;
}

int compute_aut_size(int F, const vector<vector<int>>& adj) {
    auto get_code = [&](int start, int dir, int k) {
        vector<int> id(F, -1), order(F), ref_nb(F, -1);
        vector<int> code;
        code.reserve(7 * F);
        int head = 0, tail = 0;
        id[start] = 0;
        order[tail++] = start;
        int first_nb = adj[start][k];
        id[first_nb] = 1;
        order[tail++] = first_nb;
        ref_nb[start] = first_nb;
        ref_nb[first_nb] = start;
        while (head < tail) {
            int u = order[head++];
            int d = static_cast<int>(adj[u].size());
            code.push_back(d);
            int pos = 0;
            while (adj[u][pos] != ref_nb[u]) ++pos;
            for (int i = 0; i < d; ++i) {
                int idx = (dir == 0) ? (pos + i) % d : (pos - i + d) % d;
                int v = adj[u][idx];
                if (id[v] == -1) {
                    id[v] = tail;
                    ref_nb[v] = u;
                    order[tail++] = v;
                }
                code.push_back(id[v]);
            }
        }
        return code;
    };
    auto base = get_code(0, 0, 0);
    int cnt = 0;
    for (int s = 0; s < F; ++s) {
        if (adj[s].size() != adj[0].size()) continue;
        for (int dir = 0; dir < 2; ++dir)
            for (int k = 0; k < static_cast<int>(adj[s].size()); ++k)
                if (get_code(s, dir, k) == base) cnt++;
    }
    return cnt;
}

bool build_from_spiral(int F, const vector<int>& target_deg, vector<vector<int>>& adj_out) {
    vector<deque<int>> adj(F);
    vector<int> deg(F, 0);
    uint64_t has_edge[64] = {0};
    auto add_edge_check = [&](int u, int v) -> bool {
        if (u == v || (has_edge[u] & (1ULL << v)) ||
            deg[u] >= target_deg[u] || deg[v] >= target_deg[v])
            return false;
        has_edge[u] |= (1ULL << v);
        has_edge[v] |= (1ULL << u);
        deg[u]++;
        deg[v]++;
        return true;
    };
    if (!add_edge_check(0, 1) || !add_edge_check(1, 2) || !add_edge_check(2, 0)) return false;
    adj[0] = {1, 2};
    adj[1] = {2, 0};
    adj[2] = {0, 1};
    deque<int> B = {0, 1, 2};
    for (int k = 3; k < F; ++k) {
        if (B.size() < 2) return false;
        int bf = B.front(), bb = B.back();
        if (!add_edge_check(k, bb) || !add_edge_check(k, bf)) return false;
        adj[bb].push_front(k);
        adj[bf].push_back(k);
        adj[k] = {bf, bb};
        while (B.size() > 2 && deg[B.front()] == target_deg[B.front()]) {
            B.pop_front();
            int nf = B.front();
            if (!add_edge_check(k, nf)) return false;
            adj[nf].push_back(k);
            adj[k].push_front(nf);
        }
        while (B.size() > 2 && deg[B.back()] == target_deg[B.back()]) {
            B.pop_back();
            int nb = B.back();
            if (!add_edge_check(k, nb)) return false;
            adj[nb].push_front(k);
            adj[k].push_back(nb);
        }
        if (k < F - 1) {
            if (deg[k] >= target_deg[k]) return false;
            B.push_back(k);
        } else {
            if (B.size() != 2) return false;
        }
    }
    for (int i = 0; i < F; ++i)
        if (deg[i] != target_deg[i]) return false;
    adj_out.assign(F, {});
    for (int i = 0; i < F; ++i) adj_out[i].assign(adj[i].begin(), adj[i].end());
    return true;
}

void dual_to_primal(const vector<vector<int>>& dual_adj, vector<vector<int>>& primal_adj) {
    int F = static_cast<int>(dual_adj.size());
    map<pair<int, int>, int> edge_to_tri;
    vector<array<int, 3>> tris;
    for (int u = 0; u < F; ++u) {
        int d = static_cast<int>(dual_adj[u].size());
        for (int i = 0; i < d; ++i) {
            int v = dual_adj[u][i], w = dual_adj[u][(i + 1) % d];
            if (u < v && u < w) {
                int tid = static_cast<int>(tris.size());
                tris.push_back({u, v, w});
                edge_to_tri[{u, v}] = tid;
                edge_to_tri[{v, w}] = tid;
                edge_to_tri[{w, u}] = tid;
            }
        }
    }
    int n = static_cast<int>(tris.size());
    primal_adj.assign(n, {});
    for (int t = 0; t < n; ++t) {
        int a = tris[t][0], b = tris[t][1], c = tris[t][2];
        primal_adj[t] = {edge_to_tri[{b, a}], edge_to_tri[{c, b}], edge_to_tri[{a, c}]};
    }
}

void gen_fullerenes_dfs(int k, int rem5, int F, bool ipr_only, deque<int> B,
                        vector<int>& deg, vector<int>& target, vector<uint64_t>& has_edge,
                        set<vector<int>>& seen, vector<Fullerene>& out) {
    if (rem5 < 0 || rem5 > F - k) return;
    if (k == F) {
        if (B.size() != 2) return;
        for (int i = 0; i < F; ++i)
            if (deg[i] != target[i]) return;
        vector<vector<int>> dual_adj;
        if (!build_from_spiral(F, target, dual_adj)) return;
        auto canon = canonical_dual(F, dual_adj);
        if (seen.insert(canon).second) {
            Fullerene ful;
            ful.F = F;
            ful.dual_deg = target;
            ful.dual_adj = move(dual_adj);
            ful.aut_size = compute_aut_size(F, ful.dual_adj);
            dual_to_primal(ful.dual_adj, ful.adj);
            ful.n = static_cast<int>(ful.adj.size());
            out.push_back(move(ful));
        }
        return;
    }
    int lo = (ipr_only && k == 0) ? 5 : ((ipr_only && (k == 1 || k == 2)) ? 6 : 5);
    int hi = (ipr_only && k == 0) ? 5 : ((ipr_only && (k == 1 || k == 2)) ? 6 : 6);
    for (int d_val = lo; d_val <= hi; ++d_val) {
        if (d_val == 5 && rem5 == 0) continue;
        if (d_val == 6 && rem5 == F - k) continue;
        if (k < 3) {
            target[k] = d_val;
            if (k == 2) {
                deg[0] = deg[1] = deg[2] = 2;
                has_edge[0] = (1ULL << 1) | (1ULL << 2);
                has_edge[1] = (1ULL << 0) | (1ULL << 2);
                has_edge[2] = (1ULL << 0) | (1ULL << 1);
                deque<int> B0 = {0, 1, 2};
                gen_fullerenes_dfs(3, rem5 - (d_val == 5), F, ipr_only, B0, deg, target, has_edge, seen, out);
                deg[0] = deg[1] = deg[2] = 0;
                has_edge[0] = has_edge[1] = has_edge[2] = 0;
            } else {
                gen_fullerenes_dfs(k + 1, rem5 - (d_val == 5), F, ipr_only, B, deg, target, has_edge, seen, out);
            }
            continue;
        }
        if (B.size() < 2) continue;
        target[k] = d_val;
        deque<int> B_new = B;
        vector<pair<int, int>> added_edges;
        bool ok = true;
        auto add_e = [&](int u, int v) -> bool {
            if (u == v || (has_edge[u] & (1ULL << v)) ||
                deg[u] >= target[u] || deg[v] >= target[v])
                return false;
            if (ipr_only && target[u] == 5 && target[v] == 5) return false;
            has_edge[u] |= (1ULL << v);
            has_edge[v] |= (1ULL << u);
            deg[u]++;
            deg[v]++;
            added_edges.push_back({u, v});
            return true;
        };
        if (!add_e(k, B_new.back()) || !add_e(k, B_new.front())) ok = false;
        while (ok && B_new.size() > 2 && deg[B_new.front()] == target[B_new.front()]) {
            B_new.pop_front();
            if (!add_e(k, B_new.front())) ok = false;
        }
        while (ok && B_new.size() > 2 && deg[B_new.back()] == target[B_new.back()]) {
            B_new.pop_back();
            if (!add_e(k, B_new.back())) ok = false;
        }
        if (ok) {
            if (k < F - 1) {
                if (deg[k] < target[k]) {
                    B_new.push_back(k);
                    gen_fullerenes_dfs(k + 1, rem5 - (d_val == 5), F, ipr_only, B_new, deg, target, has_edge, seen, out);
                }
            } else {
                if (B_new.size() == 2 && deg[k] == target[k] &&
                    deg[B_new[0]] == target[B_new[0]] && deg[B_new[1]] == target[B_new[1]])
                    gen_fullerenes_dfs(k + 1, rem5 - (d_val == 5), F, ipr_only, B_new, deg, target, has_edge, seen, out);
            }
        }
        for (auto& e : added_edges) {
            has_edge[e.first] ^= (1ULL << e.second);
            has_edge[e.second] ^= (1ULL << e.first);
            deg[e.first]--;
            deg[e.second]--;
        }
    }
}

// Leapfrog operation on a dual triangulation D (triples primal vertex count).
vector<vector<int>> leapfrog_dual(const vector<vector<int>>& D) {
    int F = static_cast<int>(D.size());
    map<pair<int, int>, int> edge_to_tri;
    vector<array<int, 3>> tris;
    for (int u = 0; u < F; ++u) {
        int d = static_cast<int>(D[u].size());
        for (int i = 0; i < d; ++i) {
            int v = D[u][i], w = D[u][(i + 1) % d];
            if (u < v && u < w) {
                int tid = static_cast<int>(tris.size());
                tris.push_back({u, v, w});
                edge_to_tri[{u, v}] = tid;
                edge_to_tri[{v, w}] = tid;
                edge_to_tri[{w, u}] = tid;
            }
        }
    }
    int T = static_cast<int>(tris.size());
    vector<vector<int>> L(F + T);
    for (int u = 0; u < F; ++u)
        for (int v : D[u]) L[u].push_back(F + edge_to_tri[{u, v}]);
    for (int t = 0; t < T; ++t) {
        int a = tris[t][0], b = tris[t][1], c = tris[t][2];
        L[F + t] = {a, F + edge_to_tri[{b, a}], b, F + edge_to_tri[{c, b}], c, F + edge_to_tri[{a, c}]};
    }
    return L;
}

vector<vector<int>> make_c28_td_dual() {
    int pid[4][4], cur = 4;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            if (i != j) pid[i][j] = cur++;
    int face[4][3] = {{1, 2, 3}, {0, 3, 2}, {0, 1, 3}, {0, 2, 1}};
    vector<vector<int>> D(16);
    for (int m = 0; m < 4; ++m) {
        int a = face[m][0], b = face[m][1], c = face[m][2];
        D[m] = {pid[a][b], pid[b][a], pid[b][c], pid[c][b], pid[c][a], pid[a][c]};
    }
    for (int l = 0; l < 4; ++l) {
        for (int idx = 0; idx < 3; ++idx) {
            int i = face[l][idx], j = face[l][(idx + 1) % 3], k = face[l][(idx + 2) % 3];
            D[pid[i][j]] = {pid[j][i], l, pid[i][k], pid[i][l], k};
        }
    }
    return D;
}

struct Edge { int u, v; };
struct VecHash {
    size_t operator()(const vector<uint8_t>& v) const noexcept {
        uint64_t h = 1469598103934665603ULL;
        for (uint8_t x : v) { h ^= x; h *= 1099511628211ULL; }
        return static_cast<size_t>(h);
    }
};
struct DSU {
    vector<int> p;
    int comps;
    explicit DSU(int n) : p(n), comps(n) { for (int i = 0; i < n; ++i) p[i] = i; }
    int find(int x) { return p[x] == x ? x : p[x] = find(p[x]); }
    bool unite(int a, int b) {
        a = find(a); b = find(b);
        if (a == b) return false;
        p[a] = b; comps--; return true;
    }
};

struct CensusResult {
    int T_mod_s3, K_classes, beta_conn, num_parities;
};

// Exact Tait enumeration, Kempe classes, Vigneron parity check, and beta_conn (n <= 128).
CensusResult analyze_graph(const vector<vector<int>>& adj) {
    int n = static_cast<int>(adj.size());
    assert(n <= 128);
    vector<Edge> edges;
    vector<vector<int>> v_edges(n);
    map<pair<int, int>, int> e_map;
    for (int u = 0; u < n; ++u) {
        for (int v : adj[u]) {
            int a = min(u, v), b = max(u, v);
            if (!e_map.count({a, b})) {
                e_map[{a, b}] = static_cast<int>(edges.size());
                edges.push_back({a, b});
            }
            v_edges[u].push_back(e_map[{a, b}]);
        }
    }
    int m = static_cast<int>(edges.size());
    vector<int> edge_order;
    vector<bool> e_used(m, false), v_vis(n, false);
    queue<int> q;
    q.push(0);
    v_vis[0] = true;
    while (!q.empty()) {
        int u = q.front();
        q.pop();
        for (int eid : v_edges[u]) {
            if (!e_used[eid]) {
                e_used[eid] = true;
                edge_order.push_back(eid);
            }
            int w = edges[eid].u ^ edges[eid].v ^ u;
            if (!v_vis[w]) {
                v_vis[w] = true;
                q.push(w);
            }
        }
    }

    vector<uint8_t> color(m, 255), v_mask(n, 0);
    for (int i = 0; i < 3; ++i) {
        int eid = edge_order[i];
        color[eid] = static_cast<uint8_t>(i);
        v_mask[edges[eid].u] |= (1 << i);
        v_mask[edges[eid].v] |= (1 << i);
    }
    vector<vector<uint8_t>> taits;
    auto solve = [&](auto& self) -> void {
        int best_e = -1, best_cnt = 4;
        uint8_t best_avail = 0;
        for (int i = 3; i < m; ++i) {
            int e = edge_order[i];
            if (color[e] != 255) continue;
            uint8_t avail = static_cast<uint8_t>(7 & ~(v_mask[edges[e].u] | v_mask[edges[e].v]));
            int cnt = __builtin_popcount(avail);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best_e = e;
                best_avail = avail;
                if (cnt == 1) break;
            }
        }
        if (best_e == -1) {
            taits.push_back(color);
            return;
        }
        int u = edges[best_e].u, v = edges[best_e].v;
        for (int c = 0; c < 3; ++c) {
            if (best_avail & (1 << c)) {
                color[best_e] = static_cast<uint8_t>(c);
                v_mask[u] |= (1 << c);
                v_mask[v] |= (1 << c);
                self(self);
                color[best_e] = 255;
                v_mask[u] ^= (1 << c);
                v_mask[v] ^= (1 << c);
            }
        }
    };
    solve(solve);

    int T = static_cast<int>(taits.size());
    unordered_map<vector<uint8_t>, int, VecHash> tid;
    tid.reserve(T * 2);
    for (int i = 0; i < T; ++i) tid[taits[i]] = i;

    auto canon = [&](vector<uint8_t> c) {
        uint8_t perm[3];
        perm[c[edge_order[0]]] = 0;
        perm[c[edge_order[1]]] = 1;
        perm[c[edge_order[2]]] = 2;
        for (int e = 0; e < m; ++e) c[e] = perm[c[e]];
        return c;
    };

    vector<int> comp(T, -1);
    vector<vector<int>> classes;
    for (int i = 0; i < T; ++i) {
        if (comp[i] != -1) continue;
        int cid = static_cast<int>(classes.size());
        classes.push_back({});
        queue<int> bq;
        comp[i] = cid;
        bq.push(i);
        while (!bq.empty()) {
            int cur = bq.front();
            bq.pop();
            classes[cid].push_back(cur);
            const auto& col = taits[cur];
            for (int c1 = 0; c1 < 3; ++c1) {
                for (int c2 = c1 + 1; c2 < 3; ++c2) {
                    bool vis[128] = {false};
                    for (int s = 0; s < n; ++s) {
                        if (vis[s]) continue;
                        int cyc[128], clen = 0, u = s, pe = -1;
                        while (!vis[u]) {
                            vis[u] = true;
                            for (int eid : v_edges[u]) {
                                if (eid != pe && (col[eid] == c1 || col[eid] == c2)) {
                                    cyc[clen++] = eid;
                                    pe = eid;
                                    u = edges[eid].u ^ edges[eid].v ^ u;
                                    break;
                                }
                            }
                        }
                        vector<uint8_t> nxt = col;
                        for (int k = 0; k < clen; ++k) nxt[cyc[k]] = (nxt[cyc[k]] == c1) ? c2 : c1;
                        int nid = tid[canon(nxt)];
                        if (comp[nid] == -1) {
                            comp[nid] = cid;
                            bq.push(nid);
                        }
                    }
                }
            }
        }
    }

    int K = static_cast<int>(classes.size());
    sort(classes.begin(), classes.end(),
         [](const auto& a, const auto& b) { return a.size() < b.size(); });

    int p2id[3][3][3];
    int id2p[6][3] = {{0, 1, 2}, {1, 2, 0}, {2, 0, 1}, {0, 2, 1}, {2, 1, 0}, {1, 0, 2}};
    for (int p = 0; p < 6; ++p) p2id[id2p[p][0]][id2p[p][1]][id2p[p][2]] = p;
    int cp[6][6];
    for (int s = 0; s < 6; ++s)
        for (int q = 0; q < 6; ++q)
            cp[s][q] = p2id[id2p[s][id2p[q][0]]][id2p[s][id2p[q][1]]][id2p[s][id2p[q][2]]];

    struct CB { uint64_t v0[6], v1[6], em0, em1, om0, om1; int np; };
    vector<CB> cb(T);
    for (int i = 0; i < T; ++i) {
        memset(&cb[i], 0, sizeof(CB));
        for (int u = 0; u < n; ++u) {
            int pid = p2id[taits[i][v_edges[u][0]]][taits[i][v_edges[u][1]]][taits[i][v_edges[u][2]]];
            if (u < 64) cb[i].v0[pid] |= (1ULL << u);
            else        cb[i].v1[pid] |= (1ULL << (u - 64));
        }
        cb[i].em0 = cb[i].v0[0] | cb[i].v0[1] | cb[i].v0[2];
        cb[i].em1 = cb[i].v1[0] | cb[i].v1[1] | cb[i].v1[2];
        cb[i].om0 = cb[i].v0[3] | cb[i].v0[4] | cb[i].v0[5];
        cb[i].om1 = cb[i].v1[3] | cb[i].v1[4] | cb[i].v1[5];
        cb[i].np = __builtin_popcountll(cb[i].em0) + __builtin_popcountll(cb[i].em1);
    }

    set<int> pars;
    for (int a = 0; a < K; ++a) {
        int p0 = cb[classes[a][0]].np % 4;
        for (int idx : classes[a]) assert(cb[idx].np % 4 == p0);
        pars.insert(p0);
    }

    if (K <= 1) return {T, K, 0, static_cast<int>(pars.size())};

    auto can_connect = [&](int thresh) -> bool {
        DSU dsu(K);
        for (int b = K - 1; b >= 0 && dsu.comps > 1; --b) {
            for (int a = 0; a < b && dsu.comps > 1; ++a) {
                if (dsu.find(a) == dsu.find(b)) continue;
                bool ok = false;
                for (int i : classes[a]) {
                    const auto& A = cb[i];
                    for (int j : classes[b]) {
                        const auto& B = cb[j];
                        int spe = __builtin_popcountll((A.em0 & B.em0) | (A.om0 & B.om0))
                                + __builtin_popcountll((A.em1 & B.em1) | (A.om1 & B.om1));
                        int spo = n - spe;
                        for (int s = 0; s < 6; ++s) {
                            int sp = (s < 3) ? spe : spo;
                            uint64_t m0 = 0, m1 = 0;
                            for (int q = 0; q < 6; ++q) {
                                m0 |= (A.v0[cp[s][q]] & B.v0[q]);
                                m1 |= (A.v1[cp[s][q]] & B.v1[q]);
                            }
                            if (sp - __builtin_popcountll(m0) - __builtin_popcountll(m1) <= thresh) {
                                ok = true;
                                break;
                            }
                        }
                        if (ok) break;
                    }
                    if (ok) break;
                }
                if (ok) dsu.unite(a, b);
            }
        }
        return dsu.comps == 1;
    };

    int bconn = 0;
    for (int thresh = 2; thresh <= n; thresh += 2) {
        if (thresh == 2 && pars.size() > 1) continue;
        if (can_connect(thresh)) { bconn = thresh; break; }
    }
    return {T, K, bconn, static_cast<int>(pars.size())};
}

void run_census(int min_n, int max_n) {
    cout << "=== Exhaustive Fullerene Census (C_" << min_n << " .. C_" << max_n << ") ===\n";
    cout << left << setw(6) << "n" << setw(9) << "Isomers"
         << setw(7) << "b=0" << setw(7) << "b=2" << setw(7) << "b=4"
         << setw(7) << "b=6" << setw(7) << "b>=8" << "SinglePar(b>=4)\n";
    int tot_iso = 0, tot_sp4 = 0;
    map<int, int> tot_dist;
    for (int n = min_n; n <= max_n; n += 2) {
        int F = n / 2 + 2;
        deque<int> B;
        vector<int> deg(F, 0), target(F, 0);
        vector<uint64_t> has_edge(F, 0);
        set<vector<int>> seen;
        vector<Fullerene> isomers;
        gen_fullerenes_dfs(0, 12, F, false, B, deg, target, has_edge, seen, isomers);
        map<int, int> dist;
        int sp4 = 0;
        for (const auto& iso : isomers) {
            auto r = analyze_graph(iso.adj);
            dist[r.beta_conn]++;
            tot_dist[r.beta_conn]++;
            if (r.num_parities == 1 && r.beta_conn >= 4) { sp4++; tot_sp4++; }
        }
        tot_iso += static_cast<int>(isomers.size());
        int ge8 = 0;
        for (const auto& [k, v] : dist) if (k >= 8) ge8 += v;
        cout << left << setw(6) << n << setw(9) << isomers.size()
             << setw(7) << dist[0] << setw(7) << dist[2] << setw(7) << dist[4]
             << setw(7) << dist[6] << setw(7) << ge8 << sp4 << "\n" << flush;
    }
    int tot_ge8 = 0;
    for (const auto& [k, v] : tot_dist) if (k >= 8) tot_ge8 += v;
    cout << "Total: " << tot_iso << " isomers | b=0:" << tot_dist[0] << " b=2:" << tot_dist[2]
         << " b=4:" << tot_dist[4] << " b=6:" << tot_dist[6] << " b>=8:" << tot_ge8
         << " single_par(b>=4):" << tot_sp4 << "\n\n";
}

void run_ipr_census() {
    cout << "=== Complete IPR Fullerene Census (C_60 .. C_80, 18 Isomers) ===\n";
    int tot = 0;
    for (int n : {60, 70, 72, 74, 76, 78, 80}) {
        int F = n / 2 + 2;
        deque<int> B;
        vector<int> deg(F, 0), target(F, 0);
        vector<uint64_t> has_edge(F, 0);
        set<vector<int>> seen;
        vector<Fullerene> isomers;
        gen_fullerenes_dfs(0, 12, F, true, B, deg, target, has_edge, seen, isomers);
        sort(isomers.begin(), isomers.end(),
             [](const auto& a, const auto& b) { return a.aut_size > b.aut_size; });
        for (int i = 0; i < static_cast<int>(isomers.size()); ++i) {
            auto r = analyze_graph(isomers[i].adj);
            cout << "  C_" << n << "#" << (i + 1) << " |Aut|=" << setw(3) << isomers[i].aut_size
                 << " T/6=" << setw(7) << r.T_mod_s3 << " #K=" << setw(4) << r.K_classes
                 << " #par=" << r.num_parities << " beta_conn=" << r.beta_conn << "\n" << flush;
        }
        tot += static_cast<int>(isomers.size());
    }
    cout << "Total IPR isomers (C_60..C_80): " << tot << "\n\n";
}

void run_leapfrog_contrast() {
    cout << "=== C_28(T_d) vs. Leapfrog C_84(T_d) = Le(C_28(T_d)) ===\n";
    auto d28 = make_c28_td_dual();
    vector<vector<int>> p28, p84;
    dual_to_primal(d28, p28);
    auto r28 = analyze_graph(p28);
    cout << "  C_28(T_d) (n=28): T/6=" << r28.T_mod_s3 << " #K=" << r28.K_classes
         << " #par=" << r28.num_parities << " beta_conn=" << r28.beta_conn << "\n";
    auto d84 = leapfrog_dual(d28);
    dual_to_primal(d84, p84);
    auto r84 = analyze_graph(p84);
    cout << "  C_84(T_d) (n=84): T/6=" << r84.T_mod_s3 << " #K=" << r84.K_classes
         << " #par=" << r84.num_parities << " beta_conn=" << r84.beta_conn << "\n\n";
}

int main(int argc, char* argv[]) {
    string mode = (argc >= 3 && string(argv[1]) == "--mode") ? argv[2] : "all";
    if (mode == "census") {
        int lo = (argc >= 5) ? atoi(argv[3]) : 20;
        int hi = (argc >= 5) ? atoi(argv[4]) : 50;
        run_census(lo, hi);
    } else if (mode == "ipr") {
        run_ipr_census();
    } else if (mode == "leapfrog") {
        run_leapfrog_contrast();
    } else {
        run_census(20, 50);
        run_ipr_census();
        run_leapfrog_contrast();
    }
    return 0;
}