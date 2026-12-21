// jflat_foam_engine.cpp -- Zero-dependency C++17 Combinatorial SL(3) Foam Homology Engine
// Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
// Modes: verify | sweep <N> <expected> <max_k2> | c40_big <max_k2> <ranks...> |
//        tube <p> <k> <max_k2> | extra107 | kempe | torus |
//        squares <N> <T> <max_edges> [extend] | squares all [extend] |
//        export_basis [N T] | batch_file <path> | w4_stars | c20_collars
#include <fstream>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

// F_4 arithmetic: 0=0, 1=1, 2=w, 3=w^2 (w^2 + w + 1 = 0)
static constexpr uint8_t MUL_F4[4][4] = {
    {0, 0, 0, 0},
    {0, 1, 2, 3},
    {0, 2, 3, 1},
    {0, 3, 1, 2},
};
static constexpr uint8_t POW_W[3] = {1, 2, 3}; // w^0, w^1, w^2

// Packed F_4 vector of length T using two uint64_t bitplanes (lo, hi)
struct F4Vec {
    vector<uint64_t> lo, hi;
    F4Vec() = default;
    explicit F4Vec(int words) : lo(words, 0), hi(words, 0) {}

    inline void set(int idx, uint8_t val) {
        int w = idx >> 6;
        uint64_t mask = 1ULL << (idx & 63);
        if (val & 1) lo[w] |= mask; else lo[w] &= ~mask;
        if (val & 2) hi[w] |= mask; else hi[w] &= ~mask;
    }
    inline void xor_at(int idx, uint8_t val) {
        int w = idx >> 6;
        uint64_t mask = 1ULL << (idx & 63);
        if (val & 1) lo[w] ^= mask;
        if (val & 2) hi[w] ^= mask;
    }
    inline uint8_t get(int idx) const {
        int w = idx >> 6;
        int b = idx & 63;
        return uint8_t(((lo[w] >> b) & 1ULL) | (((hi[w] >> b) & 1ULL) << 1));
    }
    inline void xor_with(const F4Vec& o) {
        size_t n = lo.size();
        for (size_t i = 0; i < n; ++i) {
            lo[i] ^= o.lo[i];
            hi[i] ^= o.hi[i];
        }
    }
    // Highest set bit in [0 .. 2*64*W - 1]: hi bits live at 2*idx+1, lo bits at 2*idx
    // Actually simpler: treat hi plane as bits [64*W .. 128*W-1], lo plane as [0 .. 64*W-1]
    inline int msb() const {
        int W = (int)lo.size();
        for (int w = W - 1; w >= 0; --w) {
            if (hi[w]) return 64 * W + 64 * w + (63 - __builtin_clzll(hi[w]));
        }
        for (int w = W - 1; w >= 0; --w) {
            if (lo[w]) return 64 * w + (63 - __builtin_clzll(lo[w]));
        }
        return -1;
    }
};

// Bit-parallel F_4 weighted dot product: sum_i (a[i] * b[i] * w[i]) in F_4
// Returns 0 or 1 (asserts hi-bit == 0, i.e., result in F_2)
static inline int f4_weighted_dot(const F4Vec& a, const F4Vec& b, const F4Vec& w) {
    uint64_t acc0 = 0, acc1 = 0;
    size_t n = a.lo.size();
    for (size_t i = 0; i < n; ++i) {
        uint64_t a0 = a.lo[i], a1 = a.hi[i];
        uint64_t b0 = b.lo[i], b1 = b.hi[i];
        // p = a * b
        uint64_t p0 = (a0 & b0) ^ (a1 & b1);
        uint64_t p1 = (a0 & b1) ^ (a1 & b0) ^ (a1 & b1);
        // q = p * w
        uint64_t w0 = w.lo[i], w1 = w.hi[i];
        acc0 ^= (p0 & w0) ^ (p1 & w1);
        acc1 ^= (p0 & w1) ^ (p1 & w0) ^ (p1 & w1);
    }
    int r1 = __builtin_popcountll(acc1) & 1;
    int r0 = __builtin_popcountll(acc0) & 1;
    if (r1 != 0) {
        cerr << "FATAL: Non-F2 pairing result!\n";
        exit(2);
    }
    return r0;
}

struct GF2Basis {
    unordered_map<int, F4Vec> piv;
    vector<F4Vec> kept; // original unreduced independent vectors
    bool add(const F4Vec& v) {
        F4Vec cur = v;
        while (true) {
            int b = cur.msb();
            if (b < 0) return false;
            auto it = piv.find(b);
            if (it != piv.end()) {
                cur.xor_with(it->second);
            } else {
                piv.emplace(b, std::move(cur));
                kept.push_back(v);
                return true;
            }
        }
    }
    bool add_only_piv(const F4Vec& v) {
        F4Vec cur = v;
        while (true) {
            int b = cur.msb();
            if (b < 0) return false;
            auto it = piv.find(b);
            if (it != piv.end()) {
                cur.xor_with(it->second);
            } else {
                piv.emplace(b, std::move(cur));
                return true;
            }
        }
    }
};

// Planar cubic web (possibly with multiedges and verticeless circles)
struct PlanarWeb {
    map<int, array<int, 3>> adj;     // v -> 3 incident edge IDs in CCW order
    map<int, pair<int, int>> edges;  // e -> (u, v)
    vector<int> circles;             // verticeless circle edge IDs

    bool is_empty() const { return adj.empty() && circles.empty(); }

    int other(int e, int u) const {
        auto it = edges.find(e);
        return (it->second.first == u) ? it->second.second : it->second.first;
    }

    vector<int> all_edges() const {
        vector<int> res;
        res.reserve(edges.size() + circles.size());
        for (const auto& kv : edges) res.push_back(kv.first);
        for (int c : circles) res.push_back(c);
        sort(res.begin(), res.end());
        return res;
    }

    bool has_bridge() const {
        for (const auto& kv : edges) {
            if (kv.second.first == kv.second.second) return true;
        }
        if (adj.empty()) return false;
        // Map vertices to 0..n-1
        vector<int> vs;
        vs.reserve(adj.size());
        for (const auto& kv : adj) vs.push_back(kv.first);
        unordered_map<int, int> vid;
        vid.reserve(vs.size() * 2);
        for (int i = 0; i < (int)vs.size(); ++i) vid[vs[i]] = i;
        int n = (int)vs.size();
        vector<int> disc(n, -1), low(n, -1);
        int timer = 0;
        bool found = false;
        function<void(int, int)> dfs = [&](int ui, int pe) {
            disc[ui] = low[ui] = timer++;
            int u = vs[ui];
            for (int e : adj.at(u)) {
                if (e == pe) continue;
                int w = other(e, u);
                int wi = vid[w];
                if (disc[wi] < 0) {
                    dfs(wi, e);
                    low[ui] = min(low[ui], low[wi]);
                    if (low[wi] > disc[ui]) found = true;
                } else {
                    low[ui] = min(low[ui], disc[wi]);
                }
            }
        };
        for (int i = 0; i < n; ++i) {
            if (disc[i] < 0) {
                dfs(i, -1);
                if (found) return true;
            }
        }
        return false;
    }

    // Returns faces: each face is vector of (u, e, v)
    vector<vector<tuple<int, int, int>>> faces() const {
        set<pair<int, int>> vis;
        vector<vector<tuple<int, int, int>>> res;
        for (const auto& kv : adj) {
            int u0 = kv.first;
            for (int e0 : kv.second) {
                if (vis.count({u0, e0})) continue;
                vector<tuple<int, int, int>> f;
                int cu = u0, ce = e0;
                while (!vis.count({cu, ce})) {
                    vis.insert({cu, ce});
                    int cv = other(ce, cu);
                    f.emplace_back(cu, ce, cv);
                    const auto& nbrs = adj.at(cv);
                    int idx = (nbrs[0] == ce) ? 0 : (nbrs[1] == ce ? 1 : 2);
                    int ne = nbrs[(idx + 2) % 3];
                    cu = cv;
                    ce = ne;
                }
                res.push_back(std::move(f));
            }
        }
        return res;
    }
};

// Fast reducibility check (pure graph surgery, no Tait enumeration!)
static bool is_reducible(const PlanarWeb& web, int& next_eid) {
    if (web.is_empty()) return true;
    if (web.has_bridge()) return false;
    if (!web.circles.empty()) {
        PlanarWeb w1 = web;
        w1.circles.erase(w1.circles.begin());
        return is_reducible(w1, next_eid);
    }
    auto fs = web.faces();
    for (const auto& f : fs) {
        if (f.size() == 2) {
            int u = get<0>(f[0]), e_a = get<1>(f[0]), v = get<2>(f[0]);
            int e_b = get<1>(f[1]);
            int eu = -1, ev = -1;
            for (int e : web.adj.at(u)) if (e != e_a && e != e_b) eu = e;
            for (int e : web.adj.at(v)) if (e != e_a && e != e_b) ev = e;
            PlanarWeb w1 = web;
            w1.adj.erase(u); w1.adj.erase(v);
            w1.edges.erase(e_a); w1.edges.erase(e_b);
            if (eu == ev) {
                w1.edges.erase(eu);
                w1.circles.push_back(next_eid++);
            } else {
                int nu = web.other(eu, u), nv = web.other(ev, v);
                w1.edges.erase(eu); w1.edges.erase(ev);
                int ne = next_eid++;
                w1.edges[ne] = {nu, nv};
                for (int& x : w1.adj[nu]) if (x == eu) { x = ne; break; }
                for (int& x : w1.adj[nv]) if (x == ev) { x = ne; break; }
            }
            return is_reducible(w1, next_eid);
        }
    }
    for (const auto& f : fs) {
        if (f.size() == 3) {
            int v0 = get<0>(f[0]), v1 = get<0>(f[1]), v2 = get<0>(f[2]);
            if (v0 == v1 || v1 == v2 || v0 == v2) continue;
            int e0 = get<1>(f[0]), e1 = get<1>(f[1]), e2 = get<1>(f[2]);
            array<int, 3> vs = {v0, v1, v2}, ext;
            for (int i = 0; i < 3; ++i) {
                for (int e : web.adj.at(vs[i])) if (e != e0 && e != e1 && e != e2) ext[i] = e;
            }
            PlanarWeb w1 = web;
            int v_new = w1.adj.rbegin()->first + 1;
            for (int v : vs) w1.adj.erase(v);
            w1.edges.erase(e0); w1.edges.erase(e1); w1.edges.erase(e2);
            for (int i = 0; i < 3; ++i) {
                auto& ep = w1.edges[ext[i]];
                if (ep.first == vs[i]) ep.first = v_new;
                if (ep.second == vs[i]) ep.second = v_new;
            }
            w1.adj[v_new] = ext;
            return is_reducible(w1, next_eid);
        }
    }
    for (const auto& f : fs) {
        if (f.size() == 4) {
            array<int, 4> vs = {get<0>(f[0]), get<0>(f[1]), get<0>(f[2]), get<0>(f[3])};
            if (vs[0]==vs[1]||vs[0]==vs[2]||vs[0]==vs[3]||vs[1]==vs[2]||vs[1]==vs[3]||vs[2]==vs[3]) continue;
            array<int, 4> es = {get<1>(f[0]), get<1>(f[1]), get<1>(f[2]), get<1>(f[3])};
            array<int, 4> ext;
            for (int i = 0; i < 4; ++i) {
                for (int e : web.adj.at(vs[i]))
                    if (e != es[0] && e != es[1] && e != es[2] && e != es[3]) ext[i] = e;
            }
            auto make_sq = [&](pair<int,int> p1, pair<int,int> p2) {
                PlanarWeb w = web;
                for (int v : vs) w.adj.erase(v);
                for (int e : es) w.edges.erase(e);
                for (auto [ia, ib] : {p1, p2}) {
                    int ea = ext[ia], eb = ext[ib];
                    int va = vs[ia], vb = vs[ib];
                    if (ea == eb) {
                        w.edges.erase(ea);
                        w.circles.push_back(next_eid++);
                    } else {
                        int na = web.other(ea, va), nb = web.other(eb, vb);
                        w.edges.erase(ea); w.edges.erase(eb);
                        int ne = next_eid++;
                        w.edges[ne] = {na, nb};
                        for (int& x : w.adj[na]) if (x == ea) { x = ne; break; }
                        for (int& x : w.adj[nb]) if (x == eb) { x = ne; break; }
                    }
                }
                return w;
            };
            PlanarWeb w4a = make_sq({0, 1}, {2, 3});
            if (!is_reducible(w4a, next_eid)) continue;
            PlanarWeb w4b = make_sq({1, 2}, {3, 0});
            if (!is_reducible(w4b, next_eid)) continue;
            return true;
        }
    }
    return false;
}

// Compact Tait coloring representation (supports up to 128 edges)
struct ColKey {
    uint64_t lo = 0, hi = 0; // 2 bits per edge, up to 64 edges in lo/hi... wait: 128 edges need 256 bits!
    // Use 4 uint64_t: lo0 (edges 0..63 bit0), hi0 (edges 0..63 bit1), lo1 (edges 64..127 bit0), hi1 (edges 64..127 bit1)
    uint64_t lo1 = 0, hi1 = 0;
    bool operator==(const ColKey& o) const {
        return lo == o.lo && hi == o.hi && lo1 == o.lo1 && hi1 == o.hi1;
    }
    inline void set(int pos, uint8_t c) {
        if (pos < 64) {
            uint64_t m = 1ULL << pos;
            if (c & 1) lo |= m; else lo &= ~m;
            if (c & 2) hi |= m; else hi &= ~m;
        } else {
            uint64_t m = 1ULL << (pos - 64);
            if (c & 1) lo1 |= m; else lo1 &= ~m;
            if (c & 2) hi1 |= m; else hi1 &= ~m;
        }
    }
    inline uint8_t get(int pos) const {
        if (pos < 64) return uint8_t(((lo >> pos) & 1ULL) | (((hi >> pos) & 1ULL) << 1));
        int p = pos - 64;
        return uint8_t(((lo1 >> p) & 1ULL) | (((hi1 >> p) & 1ULL) << 1));
    }
};

struct ColKeyHash {
    size_t operator()(const ColKey& k) const {
        uint64_t h = k.lo ^ (k.hi * 0x9e3779b97f4a7c15ULL);
        h ^= (k.lo1 * 0xbf58476d1ce4e5b9ULL) ^ (k.hi1 * 0x94d049bb133111ebULL);
        h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ULL;
        h ^= h >> 27; h *= 0x94d049bb133111ebULL;
        return (size_t)(h ^ (h >> 31));
    }
};

struct TaitData {
    vector<int> edge_list;
    unordered_map<int, int> e_to_pos;
    vector<ColKey> cols;
    vector<array<uint8_t, 3>> d_counts; // (d01, d02, d12)
    unordered_map<ColKey, int, ColKeyHash> col_to_idx;
    F4Vec weights;
    int words = 0;
};

static TaitData enumerate_tait(const PlanarWeb& web) {
    TaitData td;
    td.edge_list = web.all_edges();
    int m = (int)td.edge_list.size();
    assert(m <= 128);
    for (int i = 0; i < m; ++i) td.e_to_pos[td.edge_list[i]] = i;

    if (m == 0) {
        ColKey k;
        td.cols.push_back(k);
        td.d_counts.push_back({0, 0, 0});
        td.col_to_idx[k] = 0;
        td.words = 1;
        td.weights = F4Vec(1);
        td.weights.set(0, 1);
        return td;
    }

    vector<int> verts;
    verts.reserve(web.adj.size());
    for (const auto& kv : web.adj) verts.push_back(kv.first);
    int n = (int)verts.size();
    unordered_map<int, int> v_to_idx;
    v_to_idx.reserve(n * 2);
    for (int i = 0; i < n; ++i) v_to_idx[verts[i]] = i;

    vector<int> reg_pos;
    vector<pair<int, int>> reg_uv;
    for (const auto& kv : web.edges) {
        reg_pos.push_back(td.e_to_pos[kv.first]);
        reg_uv.emplace_back(v_to_idx[kv.second.first], v_to_idx[kv.second.second]);
    }
    vector<int> circ_pos;
    for (int c : web.circles) circ_pos.push_back(td.e_to_pos[c]);

    vector<array<pair<int, int>, 3>> v_adj(n);
    vector<int> v_deg(n, 0);
    for (size_t i = 0; i < reg_pos.size(); ++i) {
        int ui = reg_uv[i].first, vi = reg_uv[i].second, ep = reg_pos[i];
        v_adj[ui][v_deg[ui]++] = {vi, ep};
        v_adj[vi][v_deg[vi]++] = {ui, ep};
    }

    vector<int8_t> color(m, -1);
    vector<uint8_t> used(n, 0);
    vector<int> order(reg_pos.size());
    iota(order.begin(), order.end(), 0);
    vector<uint8_t> vis(n, 0);

    auto count_d = [&]() -> array<uint8_t, 3> {
        array<uint8_t, 3> res = {0, 0, 0};
        constexpr int pairs[3][2] = {{0, 1}, {0, 2}, {1, 2}};
        for (int pi = 0; pi < 3; ++pi) {
            int c1 = pairs[pi][0], c2 = pairs[pi][1];
            uint8_t cnt = 0;
            for (int cp : circ_pos) if (color[cp] == c1 || color[cp] == c2) ++cnt;
            fill(vis.begin(), vis.end(), 0);
            for (int s = 0; s < n; ++s) {
                if (vis[s]) continue;
                ++cnt;
                int cur = s, prev_e = -1;
                while (true) {
                    vis[cur] = 1;
                    int nxt = -1, nxt_e = -1;
                    for (int k = 0; k < 3; ++k) {
                        int ep = v_adj[cur][k].second;
                        if (ep != prev_e && (color[ep] == c1 || color[ep] == c2)) {
                            nxt = v_adj[cur][k].first;
                            nxt_e = ep;
                            break;
                        }
                    }
                    if (nxt == s || vis[nxt]) break;
                    cur = nxt;
                    prev_e = nxt_e;
                }
            }
            res[pi] = cnt;
        }
        return res;
    };

    function<void(size_t)> fill_circles = [&](size_t ci) {
        if (ci == circ_pos.size()) {
            ColKey key;
            for (int i = 0; i < m; ++i) key.set(i, (uint8_t)color[i]);
            td.cols.push_back(key);
            td.d_counts.push_back(count_d());
            return;
        }
        int ep = circ_pos[ci];
        for (int c = 0; c < 3; ++c) {
            color[ep] = (int8_t)c;
            fill_circles(ci + 1);
        }
        color[ep] = -1;
    };

    function<void(size_t)> bt = [&](size_t pos) {
        if (pos == order.size()) {
            fill_circles(0);
            return;
        }
        size_t best = pos;
        int best_cnt = 4;
        for (size_t i = pos; i < order.size(); ++i) {
            int ri = order[i];
            auto [ui, vi] = reg_uv[ri];
            int avail = 7 & ~(used[ui] | used[vi]);
            int cnt = __builtin_popcount(avail);
            if (cnt == 0) return;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best = i;
                if (cnt == 1) break;
            }
        }
        swap(order[pos], order[best]);
        int ri = order[pos];
        int ep = reg_pos[ri];
        auto [ui, vi] = reg_uv[ri];
        int avail = 7 & ~(used[ui] | used[vi]);
        for (int c = 0; c < 3; ++c) {
            if (avail & (1 << c)) {
                color[ep] = (int8_t)c;
                used[ui] |= (uint8_t)(1 << c);
                used[vi] |= (uint8_t)(1 << c);
                bt(pos + 1);
                used[ui] &= (uint8_t)~(1 << c);
                used[vi] &= (uint8_t)~(1 << c);
                color[ep] = -1;
            }
        }
        swap(order[pos], order[best]);
    };

    bt(0);
    int T = (int)td.cols.size();
    td.col_to_idx.reserve(T * 2 + 16);
    for (int i = 0; i < T; ++i) td.col_to_idx[td.cols[i]] = i;
    td.words = (T + 63) >> 6;
    td.weights = F4Vec(td.words);
    for (int i = 0; i < T; ++i) td.weights.set(i, POW_W[td.d_counts[i][1] % 3]);
    return td;
}

// Sparse transfer: each output index i2 maps to a list of (i1, f4_weight)
struct TransferOp {
    int T2 = 0, words2 = 0;
    vector<pair<int, uint8_t>> single_term; // fast path when <= 1 term per i2!
    bool is_single = true;
    vector<vector<pair<int, uint8_t>>> multi_terms;
};

static pair<vector<F4Vec>, vector<int>> apply_sparse_transfer(
    const vector<F4Vec>& vecs_in,
    const vector<int>& degs_in,
    const TransferOp& op,
    int step_deg
) {
    vector<F4Vec> out_v;
    vector<int> out_d;
    out_v.reserve(vecs_in.size());
    out_d.reserve(degs_in.size());
    for (size_t k = 0; k < vecs_in.size(); ++k) {
        const F4Vec& vin = vecs_in[k];
        F4Vec vout(op.words2);
        if (op.is_single) {
            for (int i2 = 0; i2 < op.T2; ++i2) {
                auto [i1, w] = op.single_term[i2];
                if (i1 >= 0) {
                    uint8_t val = vin.get(i1);
                    if (val) vout.set(i2, MUL_F4[val][w]);
                }
            }
        } else {
            for (int i2 = 0; i2 < op.T2; ++i2) {
                uint8_t acc = 0;
                for (auto [i1, w] : op.multi_terms[i2]) {
                    uint8_t val = vin.get(i1);
                    if (val) acc ^= MUL_F4[val][w];
                }
                if (acc) vout.set(i2, acc);
            }
        }
        out_v.push_back(std::move(vout));
        out_d.push_back(degs_in[k] + step_deg);
    }
    return {std::move(out_v), std::move(out_d)};
}

// Build single-term transfer operator from callback:
// fn(i2, c2) -> tuple(valid, c1, chi01, chi02, dot1, dot2)
template <typename Fn>
static TransferOp build_single_transfer(const TaitData& K1, const TaitData& K2, Fn&& fn) {
    TransferOp op;
    op.T2 = (int)K2.cols.size();
    op.words2 = K2.words;
    op.is_single = true;
    op.single_term.assign(op.T2, {-1, 0});
    for (int i2 = 0; i2 < op.T2; ++i2) {
        auto [ok, c1, chi01, chi02, dot1, dot2] = fn(i2, K2.cols[i2]);
        if (!ok) continue;
        auto it = K1.col_to_idx.find(c1);
        if (it == K1.col_to_idx.end()) continue;
        int i1 = it->second;
        int d02_2 = K2.d_counts[i2][1];
        int d02_1 = K1.d_counts[i1][1];
        int diff = chi02 + d02_2 - d02_1;
        assert(diff % 2 == 0);
        int exp = (dot1 + 2 * dot2 - chi01 - (diff / 2)) % 3;
        if (exp < 0) exp += 3;
        op.single_term[i2] = {i1, POW_W[exp]};
    }
    return op;
}

struct ReducedBasis {
    TaitData K_data;
    vector<F4Vec> vecs;
    vector<int> degs;
    bool ok = false;
};

static ReducedBasis reduce_web_basis(const PlanarWeb& web, int& next_eid) {
    ReducedBasis res;
    if (web.is_empty()) {
        res.K_data = enumerate_tait(web);
        F4Vec v(1); v.set(0, 1);
        res.vecs.push_back(std::move(v));
        res.degs.push_back(0);
        res.ok = true;
        return res;
    }
    if (web.has_bridge()) return res;

    // 1. Disk
    if (!web.circles.empty()) {
        int c_eid = web.circles[0];
        PlanarWeb w1 = web;
        w1.circles.erase(w1.circles.begin());
        auto sub = reduce_web_basis(w1, next_eid);
        if (!sub.ok) return res;
        res.K_data = enumerate_tait(web);
        vector<int> e1_in_e2(sub.K_data.edge_list.size());
        for (size_t i = 0; i < sub.K_data.edge_list.size(); ++i)
            e1_in_e2[i] = res.K_data.e_to_pos.at(sub.K_data.edge_list[i]);
        int c_pos = res.K_data.e_to_pos.at(c_eid);

        constexpr int nd_list[3] = {0, 1, 2};
        constexpr int sd_list[3] = {-2, 0, 2};
        for (int k = 0; k < 3; ++k) {
            int nd = nd_list[k], sdeg = sd_list[k];
            auto op = build_single_transfer(sub.K_data, res.K_data, [&](int, const ColKey& c2) {
                uint8_t cc = c2.get(c_pos);
                ColKey c1;
                for (size_t i = 0; i < e1_in_e2.size(); ++i) c1.set((int)i, c2.get(e1_in_e2[i]));
                int chi01 = (cc == 0 || cc == 1) ? 1 : 0;
                int chi02 = (cc == 0 || cc == 2) ? 1 : 0;
                int dot1 = (cc == 1) ? nd : 0;
                int dot2 = (cc == 2) ? nd : 0;
                return make_tuple(true, c1, chi01, chi02, dot1, dot2);
            });
            auto [vo, do_] = apply_sparse_transfer(sub.vecs, sub.degs, op, sdeg);
            for (auto& v : vo) res.vecs.push_back(std::move(v));
            for (int d : do_) res.degs.push_back(d);
        }
        res.ok = true;
        return res;
    }

    auto fs = web.faces();
    // 2. Bigon
    for (const auto& f : fs) {
        if (f.size() == 2) {
            int u = get<0>(f[0]), e_a = get<1>(f[0]), v = get<2>(f[0]);
            int e_b = get<1>(f[1]);
            int eu = -1, ev = -1;
            for (int e : web.adj.at(u)) if (e != e_a && e != e_b) eu = e;
            for (int e : web.adj.at(v)) if (e != e_a && e != e_b) ev = e;
            PlanarWeb w1 = web;
            w1.adj.erase(u); w1.adj.erase(v);
            w1.edges.erase(e_a); w1.edges.erase(e_b);
            int new_e = next_eid++;
            if (eu == ev) {
                w1.edges.erase(eu);
                w1.circles.push_back(new_e);
            } else {
                int nu = web.other(eu, u), nv = web.other(ev, v);
                w1.edges.erase(eu); w1.edges.erase(ev);
                w1.edges[new_e] = {nu, nv};
                for (int& x : w1.adj[nu]) if (x == eu) { x = new_e; break; }
                for (int& x : w1.adj[nv]) if (x == ev) { x = new_e; break; }
            }
            auto sub = reduce_web_basis(w1, next_eid);
            if (!sub.ok) return res;
            res.K_data = enumerate_tait(web);
            vector<int> pos_in_e2(sub.K_data.edge_list.size());
            for (size_t i = 0; i < sub.K_data.edge_list.size(); ++i) {
                int ee = sub.K_data.edge_list[i];
                pos_in_e2[i] = res.K_data.e_to_pos.at(ee == new_e ? eu : ee);
            }
            int pa = res.K_data.e_to_pos.at(e_a);
            int pu = res.K_data.e_to_pos.at(eu);
            constexpr int nd_list[2] = {0, 1};
            constexpr int sd_list[2] = {-1, 1};
            for (int k = 0; k < 2; ++k) {
                int nd = nd_list[k], sdeg = sd_list[k];
                auto op = build_single_transfer(sub.K_data, res.K_data, [&](int, const ColKey& c2) {
                    uint8_t ca = c2.get(pa);
                    uint8_t c0 = c2.get(pu);
                    ColKey c1;
                    for (size_t i = 0; i < pos_in_e2.size(); ++i) c1.set((int)i, c2.get(pos_in_e2[i]));
                    int chi01 = (c0 == 2) ? 1 : 0;
                    int chi02 = (c0 == 1) ? 1 : 0;
                    int dot1 = (ca == 1) ? nd : 0;
                    int dot2 = (ca == 2) ? nd : 0;
                    return make_tuple(true, c1, chi01, chi02, dot1, dot2);
                });
                auto [vo, do_] = apply_sparse_transfer(sub.vecs, sub.degs, op, sdeg);
                for (auto& vv : vo) res.vecs.push_back(std::move(vv));
                for (int d : do_) res.degs.push_back(d);
            }
            res.ok = true;
            return res;
        }
    }

    // 3. Triangle
    for (const auto& f : fs) {
        if (f.size() == 3) {
            array<int, 3> vs = {get<0>(f[0]), get<0>(f[1]), get<0>(f[2])};
            if (vs[0] == vs[1] || vs[1] == vs[2] || vs[0] == vs[2]) continue;
            array<int, 3> es = {get<1>(f[0]), get<1>(f[1]), get<1>(f[2])};
            array<int, 3> ext;
            for (int i = 0; i < 3; ++i)
                for (int e : web.adj.at(vs[i])) if (e != es[0] && e != es[1] && e != es[2]) ext[i] = e;
            PlanarWeb w1 = web;
            int v_new = w1.adj.rbegin()->first + 1;
            for (int v : vs) w1.adj.erase(v);
            for (int e : es) w1.edges.erase(e);
            for (int i = 0; i < 3; ++i) {
                auto& ep = w1.edges[ext[i]];
                if (ep.first == vs[i]) ep.first = v_new;
                if (ep.second == vs[i]) ep.second = v_new;
            }
            w1.adj[v_new] = ext;
            auto sub = reduce_web_basis(w1, next_eid);
            if (!sub.ok) return res;
            res.K_data = enumerate_tait(web);
            vector<int> pos_in_e2(sub.K_data.edge_list.size());
            for (size_t i = 0; i < sub.K_data.edge_list.size(); ++i)
                pos_in_e2[i] = res.K_data.e_to_pos.at(sub.K_data.edge_list[i]);
            auto op = build_single_transfer(sub.K_data, res.K_data, [&](int, const ColKey& c2) {
                ColKey c1;
                for (size_t i = 0; i < pos_in_e2.size(); ++i) c1.set((int)i, c2.get(pos_in_e2[i]));
                return make_tuple(true, c1, 0, 0, 0, 0);
            });
            auto [vo, do_] = apply_sparse_transfer(sub.vecs, sub.degs, op, 0);
            res.vecs = std::move(vo);
            res.degs = std::move(do_);
            res.ok = true;
            return res;
        }
    }

    // 4. Square
    for (const auto& f : fs) {
        if (f.size() == 4) {
            array<int, 4> vs = {get<0>(f[0]), get<0>(f[1]), get<0>(f[2]), get<0>(f[3])};
            if (vs[0]==vs[1]||vs[0]==vs[2]||vs[0]==vs[3]||vs[1]==vs[2]||vs[1]==vs[3]||vs[2]==vs[3]) continue;
            array<int, 4> es = {get<1>(f[0]), get<1>(f[1]), get<1>(f[2]), get<1>(f[3])};
            array<int, 4> ext;
            for (int i = 0; i < 4; ++i)
                for (int e : web.adj.at(vs[i]))
                    if (e != es[0] && e != es[1] && e != es[2] && e != es[3]) ext[i] = e;

            auto make_sq = [&](pair<int,int> p1, pair<int,int> p2) {
                PlanarWeb w = web;
                for (int v : vs) w.adj.erase(v);
                for (int e : es) w.edges.erase(e);
                vector<pair<int, int>> ne_info;
                for (auto [ia, ib] : {p1, p2}) {
                    int ea = ext[ia], eb = ext[ib];
                    int va = vs[ia], vb = vs[ib];
                    int ne = next_eid++;
                    if (ea == eb) {
                        w.edges.erase(ea);
                        w.circles.push_back(ne);
                    } else {
                        int na = web.other(ea, va), nb = web.other(eb, vb);
                        w.edges.erase(ea); w.edges.erase(eb);
                        w.edges[ne] = {na, nb};
                        for (int& x : w.adj[na]) if (x == ea) { x = ne; break; }
                        for (int& x : w.adj[nb]) if (x == eb) { x = ne; break; }
                    }
                    ne_info.emplace_back(ne, ea);
                }
                return make_pair(std::move(w), std::move(ne_info));
            };

            // Quick reducibility check before full recursion
            auto [w4a_chk, _a] = make_sq({0, 1}, {2, 3});
            if (!is_reducible(w4a_chk, next_eid)) continue;
            auto [w4b_chk, _b] = make_sq({1, 2}, {3, 0});
            if (!is_reducible(w4b_chk, next_eid)) continue;

            auto [w4a, ne_a] = make_sq({0, 1}, {2, 3});
            auto sub_a = reduce_web_basis(w4a, next_eid);
            if (!sub_a.ok) continue;
            auto [w4b, ne_b] = make_sq({1, 2}, {3, 0});
            auto sub_b = reduce_web_basis(w4b, next_eid);
            if (!sub_b.ok) continue;

            res.K_data = enumerate_tait(web);
            struct Branch { ReducedBasis* sub; vector<pair<int,int>>* ne; int i0, i1, sp; };
            Branch br[2] = {
                {&sub_a, &ne_a, 0, 1, es[0]},
                {&sub_b, &ne_b, 1, 2, es[1]},
            };
            for (int bi = 0; bi < 2; ++bi) {
                auto& sub = *br[bi].sub;
                unordered_map<int, int> ne_map;
                for (auto [ne, oe] : *br[bi].ne) ne_map[ne] = oe;
                vector<int> pos_in_e2(sub.K_data.edge_list.size());
                for (size_t i = 0; i < sub.K_data.edge_list.size(); ++i) {
                    int ee = sub.K_data.edge_list[i];
                    auto it = ne_map.find(ee);
                    pos_in_e2[i] = res.K_data.e_to_pos.at(it != ne_map.end() ? it->second : ee);
                }
                int pa = res.K_data.e_to_pos.at(ext[br[bi].i0]);
                int pb = res.K_data.e_to_pos.at(ext[br[bi].i1]);
                int pc = res.K_data.e_to_pos.at(ext[(br[bi].i0 + 2) % 4]);
                int pd = res.K_data.e_to_pos.at(ext[(br[bi].i1 + 2) % 4]);
                int psp = res.K_data.e_to_pos.at(br[bi].sp);

                auto op = build_single_transfer(sub.K_data, res.K_data, [&](int, const ColKey& c2) {
                    uint8_t ca = c2.get(pa), cb = c2.get(pb), cc = c2.get(pc), cd = c2.get(pd);
                    if (ca != cb || cc != cd) return make_tuple(false, ColKey{}, 0, 0, 0, 0);
                    ColKey c1;
                    for (size_t i = 0; i < pos_in_e2.size(); ++i) c1.set((int)i, c2.get(pos_in_e2[i]));
                    if (ca != cc) return make_tuple(true, c1, 0, 0, 0, 0);
                    uint8_t c_par = c2.get(psp);
                    uint8_t c_perp = (uint8_t)(3 - ca - c_par);
                    auto get_chi = [&](uint8_t x, uint8_t y) -> int {
                        if ((x == ca && y == c_par) || (x == c_par && y == ca)) return 0;
                        if ((x == ca && y == c_perp) || (x == c_perp && y == ca)) return -1;
                        return 1;
                    };
                    return make_tuple(true, c1, get_chi(0, 1), get_chi(0, 2), 0, 0);
                });
                auto [vo, do_] = apply_sparse_transfer(sub.vecs, sub.degs, op, 0);
                for (auto& vv : vo) res.vecs.push_back(std::move(vv));
                for (int d : do_) res.degs.push_back(d);
            }
            res.ok = true;
            return res;
        }
    }
    return res;
}

struct IHInfo {
    int e, ea, ed, ec, eb;
};

static pair<bool, pair<PlanarWeb, IHInfo>> ih_move(const PlanarWeb& web, int e) {
    auto [u, v] = web.edges.at(e);
    const auto& au = web.adj.at(u);
    int iu = (au[0] == e) ? 0 : (au[1] == e ? 1 : 2);
    int ea = au[(iu + 1) % 3], eb = au[(iu + 2) % 3];
    const auto& av = web.adj.at(v);
    int iv = (av[0] == e) ? 0 : (av[1] == e ? 1 : 2);
    int ec = av[(iv + 1) % 3], ed = av[(iv + 2) % 3];
    set<int> s = {e, ea, eb, ec, ed};
    if (s.size() < 5) return {false, {}};
    PlanarWeb w = web;
    w.adj[u] = {e, ed, ea};
    w.adj[v] = {e, eb, ec};
    auto& ep_d = w.edges[ed];
    if (ep_d.first == v) ep_d.first = u;
    if (ep_d.second == v) ep_d.second = u;
    auto& ep_b = w.edges[eb];
    if (ep_b.first == u) ep_b.first = v;
    if (ep_b.second == u) ep_b.second = v;
    return {true, {std::move(w), {e, ea, ed, ec, eb}}};
}

static TransferOp build_ih_transfer(const TaitData& K1, const TaitData& K2, const IHInfo& info) {
    vector<int> pos_in_e2(K1.edge_list.size());
    for (size_t i = 0; i < K1.edge_list.size(); ++i)
        pos_in_e2[i] = K2.e_to_pos.at(K1.edge_list[i]);
    int pa = K2.e_to_pos.at(info.ea);
    int pd = K2.e_to_pos.at(info.ed);
    int pc = K2.e_to_pos.at(info.ec);
    int pb = K2.e_to_pos.at(info.eb);
    return build_single_transfer(K1, K2, [&](int, const ColKey& c2) {
        uint8_t ca = c2.get(pa), cd = c2.get(pd), cc = c2.get(pc), cb = c2.get(pb);
        if (ca != cc || cd != cb || ca == cd) return make_tuple(false, ColKey{}, 0, 0, 0, 0);
        ColKey c1;
        for (size_t i = 0; i < pos_in_e2.size(); ++i) c1.set((int)i, c2.get(pos_in_e2[i]));
        int chi01 = ((ca == 0 && cd == 1) || (ca == 1 && cd == 0)) ? -1 : 0;
        int chi02 = ((ca == 0 && cd == 2) || (ca == 2 && cd == 0)) ? -1 : 0;
        return make_tuple(true, c1, chi01, chi02, 0, 0);
    });
}

// Orientation-preserving planar automorphisms Aut+(web)
static vector<unordered_map<int, int>> get_planar_aut_plus(const PlanarWeb& web) {
    int v0 = web.adj.begin()->first;
    int e0 = web.adj.begin()->second[0];
    int n = (int)web.adj.size();
    vector<unordered_map<int, int>> auts;
    for (const auto& kv : web.adj) {
        int u0 = kv.first;
        for (int f0 : kv.second) {
            unordered_map<int, int> vmap, emap;
            vmap[v0] = u0;
            vector<tuple<int, int, int, int>> q = {{v0, e0, u0, f0}};
            bool ok = true;
            while (!q.empty() && ok) {
                auto [v, ev, u, eu] = q.back(); q.pop_back();
                const auto& av = web.adj.at(v);
                const auto& au = web.adj.at(u);
                int iv = (av[0] == ev) ? 0 : (av[1] == ev ? 1 : 2);
                int iu = (au[0] == eu) ? 0 : (au[1] == eu ? 1 : 2);
                for (int k = 0; k < 3; ++k) {
                    int e1 = av[(iv + k) % 3], e2 = au[(iu + k) % 3];
                    auto it = emap.find(e1);
                    if (it != emap.end()) {
                        if (it->second != e2) { ok = false; break; }
                    } else {
                        emap[e1] = e2;
                    }
                    int vn = web.other(e1, v), un = web.other(e2, u);
                    auto ivn = vmap.find(vn);
                    if (ivn != vmap.end()) {
                        if (ivn->second != un) { ok = false; break; }
                    } else {
                        vmap[vn] = un;
                        q.emplace_back(vn, e1, un, e2);
                    }
                }
            }
            if (ok && (int)vmap.size() == n) auts.push_back(std::move(emap));
        }
    }
    return auts;
}

// Compute l_q and r_q and also check E*Q == 0 (for E^2-torsion detection!)
struct FoamReport {
    int T = 0, n_even = 0, n_odd = 0;
    int l_val = 0;
    map<int, int> lq, rq, diff;
};

static FoamReport compute_lq_rq(const map<int, GF2Basis>& by_deg, const TaitData& K) {
    FoamReport rep;
    rep.T = (int)K.cols.size();
    for (const auto& dc : K.d_counts) {
        if (((dc[0] + dc[1] + dc[2]) & 1) == 0) ++rep.n_even; else ++rep.n_odd;
    }

    // l_q: pairing rank between d <= 0 and -d
    for (const auto& [d, bas_a] : by_deg) {
        if (d > 0) break;
        auto it_b = by_deg.find(-d);
        if (it_b == by_deg.end()) continue;
        const auto& va = bas_a.kept;
        const auto& vb = it_b->second.kept;
        int nb = (int)vb.size();
        int bw = (nb + 63) >> 6;
        // GF(2) rank of matrix va.size() x vb.size()
        unordered_map<int, vector<uint64_t>> piv;
        for (const auto& u : va) {
            vector<uint64_t> row(bw, 0);
            for (int j = 0; j < nb; ++j) {
                if (f4_weighted_dot(u, vb[j], K.weights)) row[j >> 6] |= (1ULL << (j & 63));
            }
            while (true) {
                int msb = -1;
                for (int w = bw - 1; w >= 0; --w) {
                    if (row[w]) { msb = (w << 6) + (63 - __builtin_clzll(row[w])); break; }
                }
                if (msb < 0) break;
                auto pit = piv.find(msb);
                if (pit != piv.end()) {
                    for (int w = 0; w < bw; ++w) row[w] ^= pit->second[w];
                } else {
                    piv.emplace(msb, std::move(row));
                    break;
                }
            }
        }
        int rk = (int)piv.size();
        if (rk > 0) {
            rep.lq[d] = rk;
            rep.lq[-d] = rk;
        }
    }
    for (const auto& [d, c] : rep.lq) rep.l_val += c;

    // r_q: degree filtration mod 6
    for (int res6 = 0; res6 < 6; ++res6) {
        GF2Basis cum;
        int prev_dim = 0;
        for (const auto& [d, bas] : by_deg) {
            int dm = ((d % 6) + 6) % 6;
            if (dm != res6) continue;
            for (const auto& v : bas.kept) cum.add_only_piv(v);
            int cur_dim = (int)cum.piv.size();
            if (cur_dim > prev_dim) {
                rep.rq[d] = cur_dim - prev_dim;
                prev_dim = cur_dim;
            }
        }
    }

    set<int> all_d;
    for (const auto& [d, _] : rep.lq) all_d.insert(d);
    for (const auto& [d, _] : rep.rq) all_d.insert(d);
    for (int d : all_d) {
        int df = rep.rq[d] - rep.lq[d];
        if (df != 0) rep.diff[d] = df;
    }
    return rep;
}


// Exact Smith Normal Form E-torsion analyzer for Q(M) = M# / M
// Returns vector<int> counts where counts[k] = number of F2[E]/(E^k) summands (k >= 1).
// Returns {-1} if M does not have full rank T.
static vector<int> analyze_e_torsion(const map<int, GF2Basis>& by_deg, const TaitData& K) {
    int T = (int)K.cols.size();
    vector<F4Vec> b_vecs;
    vector<int> b_degs;
    b_vecs.reserve(T);
    b_degs.reserve(T);
    for (int res6 = 0; res6 < 6; ++res6) {
        GF2Basis cum;
        for (const auto& [d, bas] : by_deg) {
            if (((d % 6) + 6) % 6 != res6) continue;
            for (const auto& v : bas.kept) {
                if (cum.add_only_piv(v)) {
                    b_vecs.push_back(v);
                    b_degs.push_back(d);
                }
            }
        }
    }
    if ((int)b_vecs.size() < T) return {-1};
    assert((int)b_vecs.size() == T);

    // Build T x T GF(2) Gram matrix A at E=1 and invert via Gauss-Jordan
    int W = (T + 63) >> 6;
    vector<vector<uint64_t>> A(T, vector<uint64_t>(W, 0));
    vector<vector<uint64_t>> B(T, vector<uint64_t>(W, 0));
    for (int i = 0; i < T; ++i) {
        B[i][i >> 6] |= (1ULL << (i & 63));
        for (int j = i; j < T; ++j) {
            if (f4_weighted_dot(b_vecs[i], b_vecs[j], K.weights)) {
                // A binary unit value lifts to an integral homogeneous Gram
                // entry exactly when the corresponding power of E is allowed.
                const int degree = b_degs[i] + b_degs[j];
                assert(degree >= 0 && degree % 6 == 0);
                A[i][j >> 6] |= (1ULL << (j & 63));
                A[j][i >> 6] |= (1ULL << (i & 63));
            }
        }
    }
    for (int col = 0; col < T; ++col) {
        int cw = col >> 6;
        uint64_t cm = 1ULL << (col & 63);
        int piv = -1;
        for (int r = col; r < T; ++r) {
            if (A[r][cw] & cm) { piv = r; break; }
        }
        if (piv < 0) return {-1};
        if (piv != col) { swap(A[col], A[piv]); swap(B[col], B[piv]); }
        for (int r = 0; r < T; ++r) {
            if (r != col && (A[r][cw] & cm)) {
                for (int w = 0; w < W; ++w) { A[r][w] ^= A[col][w]; B[r][w] ^= B[col][w]; }
            }
        }
    }

    // Compute dual basis vectors g*_i = sum_j B[i][j] g_j (degree -b_degs[i])
    vector<F4Vec> gs_vecs(T, F4Vec(K.words));
    vector<int> gs_degs(T);
    for (int i = 0; i < T; ++i) {
        gs_degs[i] = -b_degs[i];
        for (int w = 0; w < W; ++w) {
            uint64_t m = B[i][w];
            while (m) {
                int j = (w << 6) + __builtin_ctzll(m);
                gs_vecs[i].xor_with(b_vecs[j]);
                m &= m - 1;
            }
        }
    }

    // For each residue class mod 6, compute dim(E^{k-1} Q) = sum_d dim((V_d(M#) + V_{d+6(k-1)}(M)) / V_{d+6(k-1)}(M))
    int min_d = *min_element(gs_degs.begin(), gs_degs.end());
    int max_d = *max_element(b_degs.begin(), b_degs.end());

    // Precompute V_d(M) bases for all d in [min_d, max_d]; for d > max_d, V_d(M) stabilizes at V_{max_d_res}(M).
    map<int, GF2Basis> VM;
    array<GF2Basis, 6> VM_top;
    for (int res6 = 0; res6 < 6; ++res6) {
        GF2Basis cur;
        int d0 = min_d;
        while (((d0 % 6) + 6) % 6 != res6) ++d0;
        for (int d = d0; d <= max_d; d += 6) {
            for (int i = 0; i < T; ++i) {
                if (b_degs[i] == d) cur.add_only_piv(b_vecs[i]);
            }
            VM[d] = cur;
        }
        VM_top[res6] = cur;
    }

    // Compute dim(E^s Q) for s = 0, 1, 2, ... until strictly 0 (with terminal-zero assertion)
    vector<int> dim_EsQ;
    for (int s = 0; s <= 64; ++s) {
        int tot = 0;
        for (int d = min_d; d <= max_d; ++d) {
            int target_d = d + 6 * s;
            int res6 = ((d % 6) + 6) % 6;
            const GF2Basis& base_ref = (target_d <= max_d) ? VM.at(target_d) : VM_top[res6];
            GF2Basis aug = base_ref;
            int base_sz = (int)aug.piv.size();
            for (int i = 0; i < T; ++i) {
                if (gs_degs[i] <= d && ((gs_degs[i] - d) % 6 == 0)) {
                    aug.add_only_piv(gs_vecs[i]);
                }
            }
            tot += (int)aug.piv.size() - base_sz;
        }
        dim_EsQ.push_back(tot);
        if (tot == 0) break;
    }
    assert(!dim_EsQ.empty() && dim_EsQ.back() == 0);
    // Convert dim(E^s Q) to exact SNF invariant factor multiplicities:
    // Let n_k = #{summands of size >= k} = dim(E^{k-1} Q) - dim(E^k Q)
    // Then m_k = #{summands of size == k} = n_k - n_{k+1}
    int S = (int)dim_EsQ.size();
    vector<int> n_ge(S + 1, 0);
    for (int k = 1; k < S; ++k) n_ge[k] = dim_EsQ[k - 1] - dim_EsQ[k];
    vector<int> m_eq(S, 0);
    for (int k = 1; k < S; ++k) m_eq[k] = n_ge[k] - n_ge[k + 1];
    return m_eq;
}

static string fmt_snf(const vector<int>& m_eq) {
    if (m_eq.empty()) return "trivial";
    if (m_eq[0] == -1) return "RANK_DEFICIENT";
    string s;
    for (size_t k = 1; k < m_eq.size(); ++k) {
        if (m_eq[k] > 0) {
            if (!s.empty()) s += "+";
            s += to_string(m_eq[k]) + "*E^" + to_string(k);
        }
    }
    return s.empty() ? "0" : s;
}

// Verify the lift even on saturated samples where no SNF is printed.
static string checked_snf(const map<int, GF2Basis>& by_deg, const TaitData& K, int ell) {
    const auto factors = analyze_e_torsion(by_deg, K);
    if (ell == (int)K.cols.size()) {
        assert(factors.size() == 1 && factors.front() == 0);
        return "";
    }
    return " SNF=" + fmt_snf(factors);
}

// Connected sum K1 #_3 K2 along vertex v1 of K1 and vertex v2 of K2
static vector<array<int, 3>> connected_sum_3(const vector<array<int, 3>>& a1, const vector<array<int, 3>>& a2) {
    int n1 = (int)a1.size(), n2 = (int)a2.size();
    // Delete vertex 0 from a1 (neighbors u0, u1, u2 in CCW) and vertex 0 from a2 (neighbors w0, w1, w2 in CCW)
    // To preserve planarity when gluing two disks, glue u0-w0, u1-w2, u2-w1!
    auto u = a1[0];
    auto w = a2[0];
    int N = (n1 - 1) + (n2 - 1);
    vector<array<int, 3>> res(N);
    auto map1 = [&](int v) { return v - 1; };
    auto map2 = [&](int v) { return (n1 - 1) + (v - 1); };
    for (int v = 1; v < n1; ++v) {
        for (int k = 0; k < 3; ++k) {
            int nb = a1[v][k];
            if (nb == 0) {
                int idx = (v == u[0]) ? 0 : (v == u[1] ? 1 : 2);
                int wi = (idx == 0) ? w[0] : (idx == 1 ? w[2] : w[1]);
                res[map1(v)][k] = map2(wi);
            } else {
                res[map1(v)][k] = map1(nb);
            }
        }
    }
    for (int v = 1; v < n2; ++v) {
        for (int k = 0; k < 3; ++k) {
            int nb = a2[v][k];
            if (nb == 0) {
                int idx = (v == w[0]) ? 0 : (v == w[2] ? 1 : 2);
                res[map2(v)][k] = map1(u[idx]);
            } else {
                res[map2(v)][k] = map2(nb);
            }
        }
    }
    return res;
}

static string fmt_diff(const map<int, int>& diff) {
    if (diff.empty()) return "{}";
    string s = "{";
    bool first = true;
    for (const auto& [d, c] : diff) {
        if (!first) s += ", ";
        first = false;
        s += to_string(d) + ":" + to_string(c);
    }
    s += "}";
    return s;
}

static PlanarWeb make_web_from_ccw(const vector<array<int, 3>>& adj_ccw) {
    PlanarWeb w;
    map<pair<int, int>, int> pair_to_e;
    int eid = 0;
    int n = (int)adj_ccw.size();
    for (int u = 0; u < n; ++u) {
        for (int v : adj_ccw[u]) {
            if (u < v) {
                w.edges[eid] = {u, v};
                pair_to_e[{u, v}] = eid;
                pair_to_e[{v, u}] = eid;
                ++eid;
            }
        }
    }
    for (int u = 0; u < n; ++u) {
        w.adj[u] = {pair_to_e[{u, adj_ccw[u][0]}], pair_to_e[{u, adj_ccw[u][1]}], pair_to_e[{u, adj_ccw[u][2]}]};
    }
    return w;
}

// Fast-failing Fowler-Manolopoulos spiral fullerene builder
static bool fast_spiral_fullerene(int n_verts, const vector<uint8_t>& is_hex, vector<array<int, 3>>& adj_ccw) {
    int F = n_verts / 2 + 2;
    vector<int> fdeg(F);
    for (int i = 0; i < F; ++i) fdeg[i] = is_hex[i] ? 6 : 5;
    vector<vector<int>> nbrs(F);
    nbrs[0] = {1, 2};
    nbrs[1] = {2, 0};
    nbrs[2] = {0, 1};
    vector<int> B = {0, 1, 2};

    for (int k = 3; k < F; ++k) {
        if (k == F - 1) {
            if ((int)B.size() != fdeg[k]) return false;
            for (int v : B) {
                if ((int)nbrs[v].size() + 1 != fdeg[v]) return false;
                nbrs[v].push_back(k);
            }
            nbrs[k].assign(B.rbegin(), B.rend());
            B.clear();
            break;
        }
        int m = (int)B.size();
        if (m < 2) return false;
        int left_idx = m - 1, right_idx = 0, steps = 0;
        while ((int)nbrs[B[right_idx]].size() + 1 == fdeg[B[right_idx]]) {
            right_idx = (right_idx + 1) % m;
            if (++steps > m || right_idx == left_idx) return false;
        }
        while (left_idx != right_idx && (int)nbrs[B[left_idx]].size() + 1 == fdeg[B[left_idx]]) {
            left_idx = (left_idx - 1 + m) % m;
            if (++steps > m) return false;
        }
        vector<int> arc;
        for (int idx = left_idx; ; idx = (idx + 1) % m) {
            arc.push_back(B[idx]);
            if (idx == right_idx) break;
        }
        if ((int)arc.size() < 2 || (int)arc.size() >= fdeg[k]) return false;
        int bL = arc.front(), bR = arc.back();
        if ((int)nbrs[bL].size() + 1 >= fdeg[bL] || (int)nbrs[bR].size() + 1 >= fdeg[bR]) return false;
        for (size_t i = 1; i + 1 < arc.size(); ++i)
            if ((int)nbrs[arc[i]].size() + 1 != fdeg[arc[i]]) return false;

        nbrs[bL].insert(nbrs[bL].begin(), k);
        for (size_t i = 1; i + 1 < arc.size(); ++i) nbrs[arc[i]].push_back(k);
        nbrs[bR].push_back(k);
        nbrs[k].assign(arc.rbegin(), arc.rend());

        vector<int> new_B;
        for (int idx = right_idx; ; idx = (idx + 1) % m) {
            new_B.push_back(B[idx]);
            if (idx == left_idx) break;
        }
        new_B.push_back(k);
        B = std::move(new_B);
    }

    for (int f = 0; f < F; ++f) {
        if ((int)nbrs[f].size() != fdeg[f]) return false;
        for (int i = 0; i < fdeg[f]; ++i)
            for (int j = i + 1; j < fdeg[f]; ++j)
                if (nbrs[f][i] == nbrs[f][j]) return false;
    }

    auto canon_tri = [](int a, int b, int c) -> tuple<int,int,int> {
        if (a <= b && a <= c) return {a, b, c};
        if (b <= a && b <= c) return {b, c, a};
        return {c, a, b};
    };
    map<tuple<int,int,int>, int> tri_id;
    vector<tuple<int,int,int>> tris;
    for (int u = 0; u < F; ++u) {
        int d = (int)nbrs[u].size();
        for (int i = 0; i < d; ++i) {
            auto key = canon_tri(u, nbrs[u][i], nbrs[u][(i + 1) % d]);
            if (!tri_id.count(key)) {
                tri_id[key] = (int)tris.size();
                tris.push_back(key);
            }
        }
    }
    if ((int)tris.size() != n_verts) return false;
    adj_ccw.assign(n_verts, {});
    for (int tid = 0; tid < n_verts; ++tid) {
        auto [a, b, c] = tris[tid];
        pair<int,int> ps[3] = {{a, b}, {b, c}, {c, a}};
        for (int i = 0; i < 3; ++i) {
            auto [x, y] = ps[i];
            const auto& ny = nbrs[y];
            auto it = find(ny.begin(), ny.end(), x);
            if (it == ny.end()) return false;
            int idx = (int)(it - ny.begin());
            int z = ny[(idx + 1) % ny.size()];
            auto key = canon_tri(y, x, z);
            auto tit = tri_id.find(key);
            if (tit == tri_id.end()) return false;
            adj_ccw[tid][i] = tit->second;
        }
        auto& r = adj_ccw[tid];
        if (r[0]==r[1]||r[1]==r[2]||r[0]==r[2]||r[0]==tid||r[1]==tid||r[2]==tid) return false;
    }
    return true;
}

// Canonical planar signature (up to orientation-preserving or reversing)
static vector<int> canonical_sig(const vector<array<int, 3>>& adj_ccw) {
    int n = (int)adj_ccw.size();
    vector<int> best;
    vector<int> vmap(n), order, inc(n), code;
    order.reserve(n); code.reserve(3 * n);
    for (int rev = 0; rev < 2; ++rev) {
        int step = rev ? 2 : 1;
        for (int v0 = 0; v0 < n; ++v0) {
            for (int e0 = 0; e0 < 3; ++e0) {
                fill(vmap.begin(), vmap.end(), -1);
                order.clear(); code.clear();
                vmap[v0] = 0; order.push_back(v0);
                int u0 = adj_ccw[v0][e0];
                vmap[u0] = 1; order.push_back(u0);
                inc[v0] = u0; inc[u0] = v0;
                bool pruned = false, strictly_less = best.empty();
                for (int ptr = 0; ptr < (int)order.size(); ++ptr) {
                    int v = order[ptr];
                    const auto& ns = adj_ccw[v];
                    int i0 = (ns[0] == inc[v]) ? 0 : (ns[1] == inc[v] ? 1 : 2);
                    for (int k = 0; k < 3; ++k) {
                        int w = ns[(i0 + step * k) % 3];
                        if (vmap[w] < 0) {
                            vmap[w] = (int)order.size();
                            order.push_back(w);
                            inc[w] = v;
                        }
                        int val = vmap[w];
                        code.push_back(val);
                        if (!strictly_less) {
                            int bval = best[code.size() - 1];
                            if (val > bval) { pruned = true; break; }
                            if (val < bval) strictly_less = true;
                        }
                    }
                    if (pruned) break;
                }
                if (!pruned && (int)code.size() == 3 * n) {
                    if (best.empty() || code < best) best = code;
                }
            }
        }
    }
    return best;
}

// General (p,0) fullerene nanotube C_{2*p*k} for p=5 or p=6, k >= 2
static vector<array<int, 3>> make_nanotube(int p, int k) {
    int R = 2 * k;
    vector<array<int, 3>> adj(p * R);
    for (int r = 0; r < R; ++r) {
        for (int i = 0; i < p; ++i) {
            int v = p * r + i;
            if (r == 0) {
                adj[v] = {p * 1 + i, (i + 1) % p, (i - 1 + p) % p};
            } else if (r == R - 1) {
                adj[v] = {p * (R - 2) + i, p * r + (i - 1 + p) % p, p * r + (i + 1) % p};
            } else if (r % 2 == 1) {
                adj[v] = {p * (r - 1) + i, p * (r + 1) + (i - 1 + p) % p, p * (r + 1) + i};
            } else {
                adj[v] = {p * (r + 1) + i, p * (r - 1) + (i + 1) % p, p * (r - 1) + i};
            }
        }
    }
    return adj;
}


// 2-edge connected sum K1 #_2 K2 (delete edge (u1,v1) in K1 and (u2,v2) in K2, splice u1-u2 and v1-v2)
static vector<array<int, 3>> connected_sum_2(const vector<array<int, 3>>& a1, const vector<array<int, 3>>& a2) {
    int n1 = (int)a1.size(), n2 = (int)a2.size();
    int u1 = 0, v1 = a1[0][0];
    int u2 = 0, v2 = a2[0][0];
    vector<array<int, 3>> res(n1 + n2);
    for (int v = 0; v < n1; ++v) res[v] = a1[v];
    for (int v = 0; v < n2; ++v)
        for (int k = 0; k < 3; ++k) res[n1 + v][k] = n1 + a2[v][k];
    // Replace u1-v1 and u2-v2 with u1-u2 and v1-v2 (or u1-v2 and v1-u2 for planarity:
    // keep orientation of a2 reversed? Actually, splicing two edges on outer face: u1-v2, v1-u2 preserves planarity!)
    for (int& x : res[u1]) if (x == v1) { x = n1 + v2; break; }
    for (int& x : res[v1]) if (x == u1) { x = n1 + u2; break; }
    for (int& x : res[n1 + u2]) if (x == n1 + v2) { x = v1; break; }
    for (int& x : res[n1 + v2]) if (x == n1 + u2) { x = u1; break; }
    return res;
}

// 4-edge connected sum K1 #_4 K2: delete edge (0, a1[0][0]) and its two endpoints from each,
// glue the 4 dangling legs in planar-preserving reverse cyclic order!
static vector<array<int, 3>> connected_sum_4(const vector<array<int, 3>>& a1, const vector<array<int, 3>>& a2) {
    auto get_legs = [](const vector<array<int, 3>>& a) {
        int u = 0, v = a[0][0];
        // At u: CCW is [v, ua, ub]; at v: CCW is [u, vc, vd]
        // Around edge (u,v) in CCW order: ua, vd, vc, ub!
        int ua = a[u][1], ub = a[u][2];
        int iv = (a[v][0] == u) ? 0 : (a[v][1] == u ? 1 : 2);
        int vc = a[v][(iv + 1) % 3], vd = a[v][(iv + 2) % 3];
        return make_tuple(u, v, array<int, 4>{ua, vd, vc, ub});
    };
    auto [u1, v1, L1] = get_legs(a1);
    auto [u2, v2, L2] = get_legs(a2);
    int n1 = (int)a1.size(), n2 = (int)a2.size();
    vector<int> id1(n1, -1), id2(n2, -1);
    int nxt = 0;
    for (int i = 0; i < n1; ++i) if (i != u1 && i != v1) id1[i] = nxt++;
    for (int i = 0; i < n2; ++i) if (i != u2 && i != v2) id2[i] = nxt++;
    vector<array<int, 3>> res(nxt);
    // Glue L1[0]-L2[0], L1[1]-L2[3], L1[2]-L2[2], L1[3]-L2[1] (reverses cyclic order for planarity)
    array<int, 4> partner1 = {id2[L2[0]], id2[L2[3]], id2[L2[2]], id2[L2[1]]};
    array<int, 4> partner2 = {id1[L1[0]], id1[L1[3]], id1[L1[2]], id1[L1[1]]};
    for (int i = 0; i < n1; ++i) {
        if (id1[i] < 0) continue;
        for (int k = 0; k < 3; ++k) {
            int nb = a1[i][k];
            if (nb == u1 || nb == v1) {
                // find which leg i is
                int li = -1;
                for (int t = 0; t < 4; ++t) if (L1[t] == i) { li = t; break; }
                res[id1[i]][k] = partner1[li];
            } else res[id1[i]][k] = id1[nb];
        }
    }
    for (int i = 0; i < n2; ++i) {
        if (id2[i] < 0) continue;
        for (int k = 0; k < 3; ++k) {
            int nb = a2[i][k];
            if (nb == u2 || nb == v2) {
                int li = -1;
                for (int t = 0; t < 4; ++t) if (L2[t] == i) { li = t; break; }
                res[id2[i]][k] = partner2[li];
            } else res[id2[i]][k] = id2[nb];
        }
    }
    return res;
}

static void analyze_web(const string& name, const vector<array<int, 3>>& adj_ccw, int max_k2_per_k1) {
    auto t0 = chrono::steady_clock::now();
    PlanarWeb web = make_web_from_ccw(adj_ccw);
    int next_eid = (int)web.edges.size() + 100;
    auto auts = get_planar_aut_plus(web);
    TaitData K = enumerate_tait(web);
    int T = (int)K.cols.size();

    // Precompute Tait permutations for Aut+
    vector<vector<int>> aut_perms;
    aut_perms.reserve(auts.size());
    for (const auto& em : auts) {
        unordered_map<int, int> inv_e;
        for (const auto& [k, v] : em) inv_e[v] = k;
        vector<int> pe(K.edge_list.size());
        for (size_t i = 0; i < K.edge_list.size(); ++i) pe[i] = K.e_to_pos.at(inv_e.at(K.edge_list[i]));
        vector<int> pc(T);
        for (int i = 0; i < T; ++i) {
            ColKey cn;
            for (size_t j = 0; j < pe.size(); ++j) cn.set((int)j, K.cols[i].get(pe[j]));
            pc[i] = K.col_to_idx.at(cn);
        }
        aut_perms.push_back(std::move(pc));
    }

    // Edge orbits under Aut+
    set<int> seen_e;
    vector<vector<int>> orbits;
    for (const auto& [e, _] : web.edges) {
        if (seen_e.count(e)) continue;
        set<int> orb_s;
        for (const auto& em : auts) orb_s.insert(em.at(e));
        vector<int> orb(orb_s.begin(), orb_s.end());
        seen_e.insert(orb.begin(), orb.end());
        orbits.push_back(std::move(orb));
    }

    map<int, GF2Basis> by_deg;
    auto add_vec_orbit = [&](int deg, const F4Vec& v) {
        auto& bas = by_deg[deg];
        for (const auto& pc : aut_perms) {
            F4Vec vimg(K.words);
            for (int i = 0; i < T; ++i) {
                uint8_t val = v.get(i);
                if (val) vimg.set(pc[i], val);
            }
            bas.add(vimg);
        }
    };

    struct NonRedK1 { int orb_sz; int e1; PlanarWeb w1; IHInfo info1; };
    vector<NonRedK1> nonred;
    int red_edges = 0;
    for (const auto& orb : orbits) {
        int e = orb[0];
        auto [ok, mv] = ih_move(web, e);
        if (!ok) continue;
        int eid_tmp = next_eid;
        if (!is_reducible(mv.first, eid_tmp)) {
            nonred.push_back({(int)orb.size(), e, std::move(mv.first), mv.second});
            continue;
        }
        int eid_run = next_eid;
        auto sub = reduce_web_basis(mv.first, eid_run);
        assert(sub.ok);
        red_edges += (int)orb.size();
        auto op = build_ih_transfer(sub.K_data, K, mv.second);
        auto [vo, do_] = apply_sparse_transfer(sub.vecs, sub.degs, op, 1);
        for (size_t i = 0; i < vo.size(); ++i) add_vec_orbit(do_[i], vo[i]);
    }

    auto rep1 = compute_lq_rq(by_deg, K);
    int nonred_edges = (int)web.edges.size() - red_edges;

    if (rep1.l_val == T || nonred.empty() || max_k2_per_k1 <= 0) {
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        string tag = (rep1.l_val == T) ? " *** EXACT ZERO DROP ***" : "";
        string snf1 = checked_snf(by_deg, K, rep1.l_val);
        printf("%-14s | T=%4d (%4de+%4do) |Aut+|=%2zu | 1-step=%4d/%4d (nr=%2d, orbs=%2zu) diff=%s%s%s (%.2fs)\n",
               name.c_str(), T, rep1.n_even, rep1.n_odd, auts.size(),
               rep1.l_val, T, nonred_edges, nonred.size(), fmt_diff(rep1.diff).c_str(), snf1.c_str(), tag.c_str(), dt);
        fflush(stdout);
        return;
    }

    // 2-step IH -> IH across all nonreducible K1 orbits
    for (const auto& nr : nonred) {
        TaitData K1 = enumerate_tait(nr.w1);
        auto op1 = build_ih_transfer(K1, K, nr.info1);
        map<int, GF2Basis> k1_deg;
        int k2_cnt = 0;
        for (const auto& [e2, _] : nr.w1.edges) {
            if (e2 == nr.e1) continue;
            auto [ok2, mv2] = ih_move(nr.w1, e2);
            if (!ok2) continue;
            int eid_tmp = next_eid;
            if (!is_reducible(mv2.first, eid_tmp)) continue;
            int eid_run = next_eid;
            auto sub2 = reduce_web_basis(mv2.first, eid_run);
            if (!sub2.ok) continue;
            auto op2 = build_ih_transfer(sub2.K_data, K1, mv2.second);
            auto [vo1, do1] = apply_sparse_transfer(sub2.vecs, sub2.degs, op2, 1);
            for (size_t i = 0; i < vo1.size(); ++i) k1_deg[do1[i]].add(vo1[i]);
            if (++k2_cnt >= max_k2_per_k1) break;
        }
        vector<F4Vec> v1_all;
        vector<int> d1_all;
        for (const auto& [d, bas] : k1_deg) {
            for (const auto& v : bas.kept) { v1_all.push_back(v); d1_all.push_back(d); }
        }
        if (!v1_all.empty()) {
            auto [vo, do_] = apply_sparse_transfer(v1_all, d1_all, op1, 1);
            for (size_t i = 0; i < vo.size(); ++i) add_vec_orbit(do_[i], vo[i]);
        }
    }

    auto rep2 = compute_lq_rq(by_deg, K);
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    string tag = (rep2.l_val == T) ? " *** ZERO DROP BY 2-STEP! ***" :
                 (rep2.l_val > rep1.l_val ? " *** 2-STEP LIFTED! ***" : "");
    string snf2 = checked_snf(by_deg, K, rep2.l_val);
    printf("%-14s | T=%4d (%4de+%4do) |Aut+|=%2zu | 1-step=%4d -> 2-step=%4d/%4d (nr=%2d, orbs=%2zu) %s -> %s%s%s (%.2fs)\n",
           name.c_str(), T, rep2.n_even, rep2.n_odd, auts.size(),
           rep1.l_val, rep2.l_val, T, nonred_edges, nonred.size(),
           fmt_diff(rep1.diff).c_str(), fmt_diff(rep2.diff).c_str(), snf2.c_str(), tag.c_str(), dt);
    fflush(stdout);
}

static void sweep_fullerenes(int n_verts, int expected, int max_k2) {
    auto t0 = chrono::steady_clock::now();
    int F = n_verts / 2 + 2;
    int n_hex = F - 12;
    vector<uint8_t> mask(F, 0);
    fill(mask.end() - n_hex, mask.end(), 1);
    set<vector<int>> seen;
    vector<vector<array<int, 3>>> isomers;

    do {
        vector<array<int, 3>> adj;
        if (!fast_spiral_fullerene(n_verts, mask, adj)) continue;
        auto sig = canonical_sig(adj);
        if (seen.insert(sig).second) {
            isomers.push_back(std::move(adj));
            if ((int)isomers.size() == expected) break;
        }
    } while (next_permutation(mask.begin(), mask.end()));

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("\n================ C%d (%zu/%d isomers found in %.2fs, max_k2=%d) ================\n",
           n_verts, isomers.size(), expected, dt, max_k2);
    fflush(stdout);

    // Sort by Tait count
    vector<pair<int, int>> order;
    for (int i = 0; i < (int)isomers.size(); ++i) {
        PlanarWeb w = make_web_from_ccw(isomers[i]);
        order.emplace_back((int)enumerate_tait(w).cols.size(), i);
    }
    sort(order.begin(), order.end());
    for (int rank = 0; rank < (int)order.size(); ++rank) {
        analyze_web("C" + to_string(n_verts) + "#" + to_string(rank + 1), isomers[order[rank].second], max_k2);
    }
}


// ============================================================================
// INTEGRATED ROUND-1 VERIFICATION MODULES:
//   1. kempe        -- 92-fullerene Kempe homogeneity & Aut-orbit census
//   2. torus        -- 449-triple / 107-map toroidal fullerene census (pq<=25)
//   3. squares      -- 4-periodic complexes (L0,L1,K0,K1), SNF pivots & C20 cone
//   4. extra107     -- 4 girth-5 heptagon webs + 10 connected sums
//   5. export_basis -- exact F_4 basis exporter for independent coordinate checks
// ============================================================================

using AdjCCW = vector<array<int, 3>>;

struct KempeSearch {
    int n;
    AdjCCW inc;
    vector<pair<int, int>> uv;
    vector<int> used;
    vector<int> c;
    bool dfs(int left, const function<bool(const vector<int>&)>& visit) {
        if (!left) return visit(c);
        int k = -1, best = 4, mask = 0;
        for (int i = 0; i < (int)c.size(); ++i) if (c[i] < 0) {
            auto [u, v] = uv[i];
            int m = 7 & ~(used[u] | used[v]);
            if (!m) return false;
            int bc = __builtin_popcount(m);
            if (bc < best) { k = i; best = bc; mask = m; if (best == 1) break; }
        }
        auto [u, v] = uv[k];
        for (int a = 0; a < 3; ++a) if ((mask >> a) & 1) {
            c[k] = a; used[u] ^= 1 << a; used[v] ^= 1 << a;
            bool stop = dfs(left - 1, visit);
            c[k] = -1; used[u] ^= 1 << a; used[v] ^= 1 << a;
            if (stop) return true;
        }
        return false;
    }
    explicit KempeSearch(const AdjCCW& g) : n((int)g.size()), inc(n), used(n, 0) {
        for (int v = 0; v < n; ++v) for (int j = 0; j < 3; ++j) {
            int w = g[v][j];
            auto it = find(g[w].begin(), g[w].end(), v);
            assert(w != v && it != g[w].end() && count(g[v].begin(), g[v].end(), w) == 1);
            if (w < v) continue;
            inc[v][j] = inc[w][it - g[w].begin()] = (int)uv.size();
            uv.emplace_back(v, w);
            c.push_back(-1);
        }
        for (int j = 0; j < 3; ++j) {
            c[inc[0][j]] = j;
            used[0] |= 1 << j; used[g[0][j]] |= 1 << j;
        }
    }
    int charge(const vector<int>& s) const {
        int V = 0;
        for (auto r : inc) V += ((s[r[1]] - s[r[0]] + 3) % 3 == 1) ? 1 : -1;
        return V;
    }
    void norm(vector<int>& s) const {
        int f[3];
        for (int j = 0; j < 3; ++j) f[s[inc[0][j]]] = j;
        for (int& a : s) a = f[a];
    }
    void run(const function<bool(const vector<int>&)>& visit) { dfs((int)c.size() - 3, visit); }
};

static void kempe_class_action(const string& label, const AdjCCW& g, const KempeSearch& x, const map<vector<int>, int>& cl) {
    int n = (int)g.size(), plus = 0, minus = 0;
    map<int, set<int>> orbit;
    for (int v = 0; v < n; ++v) for (int start = 0; start < 3; ++start) for (int sign : {-1, 1}) {
        vector<int> p(n, -1), offset(n, -1), todo{0};
        p[0] = v; offset[0] = start;
        bool ok = true;
        for (size_t i = 0; i < todo.size() && ok; ++i) {
            int a = todo[i];
            for (int j = 0; j < 3; ++j) {
                int b = g[a][j], y = g[p[a]][(offset[a] + sign * j + 3) % 3];
                if (p[b] == -1) {
                    p[b] = y; todo.push_back(b);
                    int k = (int)(find(g[b].begin(), g[b].end(), a) - g[b].begin());
                    int l = (int)(find(g[y].begin(), g[y].end(), p[a]) - g[y].begin());
                    offset[b] = (l - sign * k + 3) % 3;
                } else if (p[b] != y) { ok = false; break; }
            }
        }
        if (!ok || (int)set<int>(p.begin(), p.end()).size() != n) continue;
        if (sign > 0) ++plus; else ++minus;
        map<int, int> action;
        for (const auto& [col, id] : cl) {
            vector<int> z(col.size(), -1);
            for (int a = 0; a < n; ++a) for (int j = 0; j < 3; ++j)
                z[x.inc[p[a]][(offset[a] + sign * j + 3) % 3]] = col[x.inc[a][j]];
            x.norm(z);
            int target = cl.at(z);
            if (action.count(id)) assert(action.at(id) == target);
            action[id] = target;
            orbit[id].insert(target);
        }
    }
    cout << "  Aut(" << label << "): plus=" << plus << " minus=" << minus << " class_orbits=[";
    set<set<int>> blocks;
    bool first = true;
    for (const auto& [key, block] : orbit) {
        if (blocks.insert(block).second) {
            if (!first) cout << ",";
            cout << block.size();
            first = false;
        }
    }
    cout << "]\n";
}

static void run_kempe_census() {
    int total = 0, weak = 0, semi = 0, hom = 0, deg3 = 0;
    long long total_tait = 0, total_classes = 0;
    for (int n = 20; n <= 40; n += 2) {
        vector<uint8_t> mask(n / 2 + 2, 1);
        fill_n(mask.begin(), 12, 0);
        set<vector<int>> seen;
        vector<pair<int, AdjCCW>> isomers;
        do {
            AdjCCW g;
            if (!fast_spiral_fullerene(n, mask, g) || !seen.insert(canonical_sig(g)).second) continue;
            auto faces = make_web_from_ccw(g).faces();
            assert((int)faces.size() == n / 2 + 2);
            for (auto& f : faces) { (void)f; assert(f.size() == 5 || f.size() == 6); }
            int T = (int)enumerate_tait(make_web_from_ccw(g)).cols.size();
            isomers.emplace_back(T, std::move(g));
        } while (next_permutation(mask.begin(), mask.end()));
        stable_sort(isomers.begin(), isomers.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
        for (int idx = 0; idx < (int)isomers.size(); ++idx) {
            const AdjCCW& g = isomers[idx].second;
            string label = "C" + to_string(n) + "#" + to_string(idx + 1);
            KempeSearch x(g);
            set<vector<int>> left;
            x.run([&](const vector<int>& s) { assert(x.charge(s) % 4 == 0); left.insert(s); return false; });
            int T = 6 * (int)left.size(), h = 0, classes = 0;
            set<int> dd;
            string detail;
            map<vector<int>, int> membership;
            while (!left.empty()) {
                vector<vector<int>> q{*left.begin()};
                left.erase(left.begin());
                set<int> deg;
                for (size_t i = 0; i < q.size(); ++i) {
                    vector<int> s = q[i];
                    int d = 0;
                    for (int b = 0; b < 3; ++b) {
                        vector<int> vis(s.size(), 0);
                        for (int e = 0; e < (int)s.size(); ++e) if (!vis[e] && s[e] != b) {
                            ++d;
                            vector<int> z = s;
                            vector<int> work{e};
                            vis[e] = 1;
                            while (!work.empty()) {
                                int a = work.back(); work.pop_back();
                                z[a] = 3 - b - s[a];
                                auto [u, v] = x.uv[a];
                                for (int w : {u, v}) for (int j : x.inc[w]) if (!vis[j] && s[j] != b) {
                                    vis[j] = 1; work.push_back(j);
                                }
                            }
                            x.norm(z);
                            if (left.erase(z)) q.push_back(std::move(z));
                        }
                    }
                    deg.insert(d); dd.insert(d);
                }
                if (n <= 30) for (auto& w : q) membership[w] = classes;
                ++classes;
                if (deg.size() == 1) ++h;
                detail += " " + to_string(6 * (int)q.size()) + "{";
                bool f0 = true;
                for (int d : deg) { if (!f0) detail += ","; detail += to_string(d); f0 = false; }
                detail += "}";
            }
            ++total;
            total_tait += T;
            total_classes += classes;
            if (h > 0) ++weak;
            if (h == classes) ++semi;
            if (dd.size() == 1) ++hom;
            if (dd == set<int>{3}) ++deg3;
            if (n <= 30 || dd.size() == 1 || h == classes) {
                cout << label << " T=" << T << " classes=" << classes << " hom_classes=" << h << detail << "\n";
                if (n <= 30) kempe_class_action(label, g, x, membership);
            }
        }
    }
    cout << "KEMPE SUMMARY: total=" << total << " total_tait=" << total_tait
         << " total_classes=" << total_classes << " weak=" << weak
         << " semi=" << semi << " hom=" << hom << " deg3_hom=" << deg3 << "\n";
    cout.flush();
    assert(total == 92 && total_tait == 63660 && total_classes == 484 && weak == 69 && semi == 2 && hom == 2 && deg3 == 1);
}

static AdjCCW make_torus_hex(int p, int q, int t) {
    auto at = [&](int i, int j) { return 2 * (((i + p) % p) * q + j); };
    AdjCCW a(2 * p * q);
    for (int i = 0; i < p; ++i) for (int j = 0; j < q; ++j) {
        int z = at(i, j);
        a[z] = {z + 1, at(i - 1, j) + 1, 1 + (j ? at(i, j - 1) : at(i - t, q - 1))};
        a[z + 1] = {z, at(i + 1, j), (j + 1 < q) ? at(i, j + 1) : at(i + t, 0)};
    }
    return a;
}

static void run_torus_census() {
    map<vector<int>, bool> has_zero;
    set<vector<int>> mod4_empty;
    int triples = 0, zero_triples = 0, zero_maps = 0;
    for (int p = 2; p <= 25; ++p) {
        for (int q = 1; p * q <= 25; ++q) {
            if (p * q < 3) continue;
            for (int t = (q == 1 ? 2 : 0); t < p; ++t) {
                AdjCCW g = make_torus_hex(p, q, t);
                ++triples;
                auto faces = make_web_from_ccw(g).faces();
                assert((int)faces.size() == p * q);
                for (auto& f : faces) { (void)f; assert(f.size() == 6); }
                auto sig = canonical_sig(g);
                if (!has_zero.count(sig)) {
                    KempeSearch x(g);
                    int z = 0, m = 0;
                    map<int, int> dist;
                    x.run([&](const vector<int>& s) {
                        int v = x.charge(s);
                        if (v == 0) z += 6;
                        if (v % 4 == 0) m += 6;
                        dist[v] += 3; dist[-v] += 3;
                        return z != 0;
                    });
                    has_zero[sig] = (z > 0);
                    if (z > 0) ++zero_maps;
                    if (!z) {
                        cout << "Zero-free map H(" << p << "," << q << "," << t << ") mod4=" << m << " V_dist:";
                        for (auto [v, k] : dist) cout << " " << v << ":" << k;
                        cout << "\n";
                        if (!m) mod4_empty.insert(sig);
                    }
                }
                if (has_zero[sig]) ++zero_triples;
            }
        }
    }
    cout << "TORUS SUMMARY: triples=" << triples << " zero_triples=" << zero_triples
         << " distinct_maps=" << has_zero.size() << " zero_maps=" << zero_maps
         << " mod4_empty_maps=" << mod4_empty.size() << "\n";
    assert(triples == 449 && zero_triples == 447 && (int)has_zero.size() == 107
           && zero_maps == 106 && (int)mod4_empty.size() == 1);
}

// 4-periodic complex (L0, L1, K0, K1) in Boozer Fig. 1 smoothing order
struct SqCorner {
    PlanarWeb graph;
    TaitData td;
    map<int, GF2Basis> s;
    string kind;
    int T() const { return (int)td.cols.size(); }
    int dim() const { return compute_lq_rq(s, td).l_val; }
    bool fill_reduction(PlanarWeb g) {
        graph = std::move(g);
        int id = 400;
        if (!is_reducible(graph, id)) return false;
        auto b = reduce_web_basis(graph, id);
        assert(b.ok);
        td = std::move(b.K_data);
        for (size_t i = 0; i < b.vecs.size(); ++i) s[b.degs[i]].add(b.vecs[i]);
        assert(dim() == T());
        kind = "reduction";
        return true;
    }
    void fill_primary(PlanarWeb g) {
        graph = std::move(g);
        td = enumerate_tait(graph);
        for (auto const& kv : graph.edges) {
            auto [ok, m] = ih_move(graph, kv.first);
            if (!ok) continue;
            int id = 400;
            if (!is_reducible(m.first, id)) continue;
            auto b = reduce_web_basis(m.first, id);
            assert(b.ok);
            auto op = build_ih_transfer(b.K_data, td, m.second);
            auto y = apply_sparse_transfer(b.vecs, b.degs, op, 1);
            for (size_t i = 0; i < y.first.size(); ++i) s[y.second[i]].add(y.first[i]);
        }
        kind = "primary";
    }
};

struct SqLocal {
    int e, u, v, a, b, c, d;
    explicit SqLocal(const PlanarWeb& g, int edge) : e(edge) {
        tie(u, v) = g.edges.at(e);
        auto leg = [&](int w, int k) {
            auto row = g.adj.at(w);
            int i = (int)(find(row.begin(), row.end(), e) - row.begin());
            return row[(i + k) % 3];
        };
        a = leg(u, 1); b = leg(u, 2); c = leg(v, 1); d = leg(v, 2);
    }
    PlanarWeb smooth(PlanarWeb g, bool first) const {
        auto join = [&](int s_e, int t_e) {
            int x = g.other(s_e, (g.edges.at(s_e).first == u || g.edges.at(s_e).second == u) ? u : v);
            int y = g.other(t_e, (g.edges.at(t_e).first == u || g.edges.at(t_e).second == u) ? u : v);
            assert(x != y);
            g.edges.erase(t_e); g.edges[s_e] = {x, y};
            for (int& j : g.adj.at(y)) if (j == t_e) j = s_e;
        };
        if (first) { join(a, b); join(c, d); }
        else       { join(a, d); join(c, b); }
        g.adj.erase(u); g.adj.erase(v); g.edges.erase(e);
        return g;
    }
    ColKey outside(const TaitData& t, int i, int j) const {
        ColKey k;
        for (int f : t.edge_list) if (f != e) k.set(f, t.cols[i].get(t.e_to_pos.at(f)));
        if (j == 2) { k.set(b, k.get(a)); k.set(d, k.get(c)); }
        if (j == 3) { k.set(b, k.get(c)); k.set(d, k.get(a)); }
        return k;
    }
};

static vector<pair<int, F4Vec>> sq_minimal_basis(const SqCorner& x) {
    vector<pair<int, F4Vec>> res;
    array<GF2Basis, 6> old;
    for (const auto& [d, bas] : x.s)
        for (const auto& v : bas.kept)
            if (old[(d % 6 + 6) % 6].add_only_piv(v)) res.emplace_back(d, v);
    assert((int)res.size() == x.T());
    int sum = 0;
    for (const auto& z : res) sum += z.first;
    assert(sum == 0 && x.dim() == x.T());
    return res;
}

static string sq_smith(const SqCorner& from, const SqCorner& to, const TransferOp& op, int j, int r, int rz) {
    (void)r; (void)rz;
    auto a = sq_minimal_basis(from), b = sq_minimal_basis(to);
    int n = (int)a.size(), m = (int)b.size(), shift = (j == 2 ? 2 : 1);
    vector<F4Vec> mat(n, F4Vec((m + 63) / 64));
    for (int i = 0; i < n; ++i) {
        auto v = apply_sparse_transfer({a[i].second}, {a[i].first}, op, shift).first.front();
        for (int k = 0; k < m; ++k) {
            int d = a[i].first + b[k].first + shift; (void)d;
            if (f4_weighted_dot(v, b[k].second, to.td.weights)) {
                assert(d >= 0 && d % 6 == 0);
                mat[i].set(k, 1);
            }
        }
    }
    int units = 0, rank = 0;
    vector<array<int, 3>> piv;
    while (true) {
        int low = 100000, ii = -1, kk = -1;
        for (int i = 0; i < n; ++i) {
            if (a[i].first + b.front().first + shift >= low) break;
            for (int w = 0; w < (int)mat[i].lo.size(); ++w) {
                uint64_t bits = mat[i].lo[w];
                if (!bits) continue;
                int k = 64 * w + __builtin_ctzll(bits);
                int d = a[i].first + b[k].first + shift; (void)d;
                if (d < low) { low = d; ii = i; kk = k; }
                break;
            }
            if (low == 0) break;
        }
        if (ii < 0) break;
        assert(low >= 0 && low % 6 == 0);
        ++rank;
        if (low) piv.push_back({a[ii].first, -b[kk].first, low / 6});
        else ++units;
        for (int i = 0; i < n; ++i) if (i != ii && mat[i].get(kk)) mat[i].xor_with(mat[ii]);
        mat[ii].xor_with(mat[ii]);
    }
    assert(rank == r && units == rz);
    sort(piv.begin(), piv.end());
    string out = "[";
    for (auto p : piv) out += "(" + to_string(p[0]) + "," + to_string(p[1]) + "," + to_string(p[2]) + ")";
    return out + "]";
}

struct SqRanks { int generic = 0, zero = 0; string sig; };
static SqRanks sq_diff(const SqCorner& from, const SqCorner& to, const SqLocal& loc, int j, bool do_snf = false) {
    unordered_map<ColKey, int, ColKeyHash> rows;
    for (int i = 0; i < from.T(); ++i) {
        bool inserted = rows.emplace(loc.outside(from.td, i, j), i).second;
        assert(inserted);
        (void)inserted;
    }
    SqRanks res;
    auto op = build_single_transfer(from.td, to.td, [&](int i, const ColKey&) {
        ColKey z = loc.outside(to.td, i, (j + 1) % 4);
        auto p = rows.find(z);
        if (p == rows.end()) return make_tuple(false, ColKey{}, 0, 0, 0, 0);
        ++res.generic;
        int mask = 0;
        for (int f : {loc.a, loc.b, loc.c, loc.d}) mask |= 1 << z.get(f);
        assert(__builtin_popcount(mask) == (j == 2 ? 1 : 2));
        auto chi = [&](int pair_m) { return -int(j == 2 ? (mask & pair_m) != 0 : pair_m == mask); };
        return make_tuple(true, from.td.cols[p->second], chi(3), chi(5), 0, 0);
    });
    int shift = (j == 2 ? 2 : 1);
    for (auto const& [d, bas] : from.s) {
        auto q = to.s.find(-d - shift);
        if (q == to.s.end()) continue;
        auto const& target = q->second.kept;
        auto imgs = apply_sparse_transfer(bas.kept, vector<int>(bas.kept.size(), d), op, shift);
        GF2Basis rk;
        for (auto const& x : imgs.first) {
            F4Vec row((int)(target.size() + 63) / 64);
            for (int b = 0; b < (int)target.size(); ++b)
                if (f4_weighted_dot(x, target[b], to.td.weights)) row.set(b, 1);
            rk.add_only_piv(row);
        }
        res.zero += (int)rk.piv.size();
    }
    if (do_snf) res.sig = sq_smith(from, to, op, j, res.generic, res.zero);
    return res;
}

static bool sq_fill(SqCorner& x, const PlanarWeb& g, bool extend) {
    if (x.fill_reduction(g)) return true;
    if (!extend) return false;
    x.fill_primary(g);
    return x.dim() == x.T();
}

static void run_square_for_graph(const string& label, const AdjCCW& a, int nmax, bool extend) {
    SqCorner L;
    L.fill_primary(make_web_from_ccw(a));
    int tried = 0, count = 0;
    set<int> seen;
    auto aut = get_planar_aut_plus(L.graph);
    int ldim = L.dim();
    cout << "SQUARE " << label << " T=" << L.T() << " one_step_dim=" << ldim << "\n";
    for (auto kv : L.graph.edges) {
        int e = kv.first;
        if (seen.count(e)) continue;
        for (auto const& m : aut) seen.insert(m.at(e));
        auto [ok, mv] = ih_move(L.graph, e); assert(ok);
        SqLocal loc(L.graph, e);
        SqCorner B, C, D;
        ++tried;
        if (!sq_fill(B, mv.first, extend) || !sq_fill(C, loc.smooth(L.graph, true), extend) || !sq_fill(D, loc.smooth(L.graph, false), extend)) {
            continue;
        }
        array<const SqCorner*, 4> z{&L, &B, &C, &D};
        unordered_map<ColKey, int, ColKeyHash> masks;
        for (int i = 0; i < 4; ++i) for (int k = 0; k < z[i]->T(); ++k)
            masks[loc.outside(z[i]->td, k, i)] |= 1 << i;
        for (const auto& p : masks) { (void)p;
            assert(p.second == 3 || p.second == 6 || p.second == 12 || p.second == 9); }
        int r[4], t[4];
        string pivots;
        for (int i = 0; i < 4; ++i) {
            auto h = sq_diff(*z[i], *z[(i + 1) % 4], loc, i, ldim == L.T());
            pivots += h.sig;
            r[i] = h.zero; t[i] = h.generic;
        }
        cout << "  edge=" << e << " (" << kv.second.first << "," << kv.second.second << ")"
             << " T=(" << z[0]->T() << "," << z[1]->T() << "," << z[2]->T() << "," << z[3]->T() << ")"
             << " gen=(" << t[0] << "," << t[1] << "," << t[2] << "," << t[3] << ")"
             << " E0=(" << r[0] << "," << r[1] << "," << r[2] << "," << r[3] << ")";
        if (!pivots.empty()) cout << " piv=" << pivots;
        cout << (ldim == L.T() ? " H=(" : " restr_expr=(");
        for (int i = 0; i < 4; ++i) {
            assert(t[i] + t[(i + 3) % 4] == z[i]->T());
            int h = (i ? z[i]->T() : ldim) - r[i] - r[(i + 3) % 4];
            assert(h >= 0);
            if (i) cout << ",";
            cout << h;
        }
        cout << ")\n";
        if (a.size() == 20) {
            map<array<int, 30>, vector<int>> orb;
            for (int i = 0; i < L.T(); ++i) {
                auto s = L.td.cols[i];
                array<int, 30> w{};
                int ren[3];
                for (int j = 0; j < 3; ++j) ren[s.get(L.graph.adj.at(0)[j])] = j;
                for (int k = 0; k < 30; ++k) w[k] = ren[s.get(k)];
                orb[w].push_back(i);
            }
            assert(orb.size() == 10);
            SqCorner U = L;
            F4Vec cone(L.td.words);
            for (int i : orb.begin()->second) cone.set(i, 2);
            U.s[-3].add(cone);
            int r0u = sq_diff(U, B, loc, 0).zero, r3u = sq_diff(D, U, loc, 3).zero;
            cout << "  C20+1cone: dim=" << U.dim() << " r0=" << r0u << " r3=" << r3u
                 << " H=(" << (60 - r0u - r3u) << "," << (72 - r[1] - r0u) << ","
                 << (48 - r[2] - r[1]) << "," << (36 - r3u - r[2]) << ")\n";
        }
        if (++count == nmax) break;
    }
    cout << "  resolved=" << count << "/" << tried << " Aut+-orbits\n";
}

static AdjCCW find_fullerene_by_NT(int n, int target_T) {
    vector<uint8_t> mask(n / 2 + 2, 1);
    fill_n(mask.begin(), 12, 0);
    set<vector<int>> iso;
    do {
        AdjCCW g;
        if (!fast_spiral_fullerene(n, mask, g) || !iso.insert(canonical_sig(g)).second) continue;
        if ((int)enumerate_tait(make_web_from_ccw(g)).cols.size() == target_T) return g;
    } while (next_permutation(mask.begin(), mask.end()));
    cerr << "Fullerene C" << n << " T=" << target_T << " not found\n";
    exit(3);
}

static void run_extra107() {
    map<pair<int, int>, AdjCCW> sel;
    vector<pair<string, AdjCCW>> batch;
    for (int n : {26, 28, 30, 32, 34, 36}) {
        vector<uint8_t> mask(n / 2 + 2, 1);
        fill_n(mask.begin(), 12, 0);
        set<vector<int>> seen, sw;
        do {
            AdjCCW g;
            if (!fast_spiral_fullerene(n, mask, g) || !seen.insert(canonical_sig(g)).second) continue;
            auto w = make_web_from_ccw(g);
            int T = (int)enumerate_tait(w).cols.size();
            sel[{n, T}] = g;
            if (n < 32) continue;
            for (auto const& kv : w.edges) {
                auto [ok, m] = ih_move(w, kv.first);
                if (!ok) continue;
                auto& h = m.first;
                map<int, int> faces;
                for (auto& f : h.faces()) faces[(int)f.size()]++;
                if (faces.size() != 3 || faces[5] < 13 || faces[7] < 1 || faces[6] < 1) continue;
                AdjCCW z(n);
                for (int i = 0; i < n; ++i) for (int k = 0; k < 3; ++k) z[i][k] = h.other(h.adj.at(i)[k], i);
                if (!sw.insert(canonical_sig(z)).second) continue;
                int t = (int)enumerate_tait(h).cols.size();
                if ((n == 32 && t == 288 && faces[7] == 1) || (n == 34 && t == 390 && faces[7] == 1) ||
                    (n == 36 && ((t == 588 && faces[7] == 1) || (t == 552 && faces[7] == 2)))) {
                    // Certify exact girth 5 via BFS after deleting each edge
                    int min_cyc = 999;
                    for (int u0 = 0; u0 < n; ++u0) for (int v0 : z[u0]) if (u0 < v0) {
                        vector<int> dist(n, -1);
                        vector<int> q{u0};
                        dist[u0] = 0;
                        for (size_t qi = 0; qi < q.size(); ++qi) {
                            int x = q[qi];
                            for (int y : z[x]) {
                                if ((x == u0 && y == v0) || (x == v0 && y == u0)) continue;
                                if (dist[y] == -1) { dist[y] = dist[x] + 1; q.push_back(y); }
                            }
                        }
                        if (dist[v0] != -1) min_cyc = min(min_cyc, dist[v0] + 1);
                    }
                    assert(min_cyc == 5);
                    batch.emplace_back("G" + to_string(n) + "_" + to_string(t) + "_s" + to_string(seen.size()) + "e" + to_string(kv.first), z);
                }
            }
        } while (next_permutation(mask.begin(), mask.end()));
    }
    auto c20 = make_nanotube(5, 2), c24 = make_nanotube(6, 2);
    batch.emplace_back("C20#_3C20", connected_sum_3(c20, c20));
    batch.emplace_back("C20#_2C20", connected_sum_2(c20, c20));
    batch.emplace_back("C20#_3C24", connected_sum_3(c20, c24));
    batch.emplace_back("C20#_2C24", connected_sum_2(c20, c24));
    batch.emplace_back("C20#_3C28_D2", connected_sum_3(c20, sel.at({28, 162})));
    batch.emplace_back("C20#_3C26_D3h", connected_sum_3(c20, sel.at({26, 192})));
    batch.emplace_back("C20#_3C28_Td", connected_sum_3(c20, sel.at({28, 180})));
    batch.emplace_back("C20#_3C30_1", connected_sum_3(c20, sel.at({30, 96})));
    batch.emplace_back("C20#_2C30_1", connected_sum_2(c20, sel.at({30, 96})));
    batch.emplace_back("C20#_3C34_4", connected_sum_3(c20, sel.at({34, 384})));
    for (auto const& [name, g] : batch) analyze_web(name, g, 15);
}

static void run_export_basis(int argc, char** argv) {
    if (argc == 4) {
        auto g = find_fullerene_by_NT(atoi(argv[2]), atoi(argv[3]));
        for (auto row : g) cout << row[0] << " " << row[1] << " " << row[2] << "\n";
        return;
    }
    int n;
    if (!(cin >> n)) exit(2);
    AdjCCW g(n);
    for (int i = 0; i < n; ++i) cin >> g[i][0] >> g[i][1] >> g[i][2];
    SqCorner x;
    if (!x.fill_reduction(make_web_from_ccw(g))) x.fill_primary(make_web_from_ccw(g));
    auto b = sq_minimal_basis(x);
    cout << x.T() << " " << x.kind << "\n";
    for (int i = 0; i < x.T(); ++i) {
        for (int e : x.td.edge_list) cout << (int)x.td.cols[i].get(x.td.e_to_pos.at(e));
        cout << "\n";
    }
    for (const auto& [d, v] : b) {
        cout << d << " ";
        for (int i = 0; i < x.T(); ++i) cout << (int)v.get(i);
        cout << "\n";
    }
}

// An independent check of the seam obstruction in the I-H coordinates.
// Z is a diagonal rescaling of Y. The annihilating functional and the
// vector representing it in the weighted pairing have the same support.
static void run_w4_stars() {
    SqCorner x;
    x.fill_primary(make_web_from_ccw(find_fullerene_by_NT(28, 180)));
    const int n = x.T();
    assert(n == 180 && x.dim() == 178);
    using Row = vector<uint8_t>;
    vector<Row> piv(n);
    int rank = 0;
    auto add = [&](const F4Vec& v) {
        Row r(n);
        for (int i = 0; i < n; ++i) r[i] = v.get(i);
        for (int i = 0; i < n; ++i) if (r[i]) {
            if (piv[i].empty()) {
                uint8_t inv = MUL_F4[r[i]][r[i]];
                for (int j = i; j < n; ++j) r[j] = MUL_F4[inv][r[j]];
                piv[i] = std::move(r);
                ++rank;
                return;
            }
            uint8_t scale = r[i];
            for (int j = i; j < n; ++j) r[j] ^= MUL_F4[scale][piv[i][j]];
        }
    };
    for (const auto& [d, basis] : x.s)
        if (d < 5 || (d - 5) % 6) for (const auto& v : basis.kept) add(v);
    assert(rank == 179);
    Row dual(n);
    for (int i = n - 1; i >= 0; --i) {
        if (piv[i].empty()) dual[i] = 1;
        else for (int j = i + 1; j < n; ++j) dual[i] ^= MUL_F4[piv[i][j]][dual[j]];
    }
    vector<int> supp;
    for (int i = 0; i < n; ++i) {
        const auto& d = x.td.d_counts[i];
        assert((dual[i] != 0) == (d[0] + d[1] + d[2] == 5));
        if (dual[i]) supp.push_back(i);
    }
    assert(supp.size() == 54);
    for (const auto& [d, basis] : x.s) for (const auto& v : basis.kept) {
        uint8_t dot = 0;
        for (int i = 0; i < n; ++i) dot ^= MUL_F4[dual[i]][v.get(i)];
        assert(!dot || (d >= 5 && (d - 5) % 6 == 0));
        add(v);
    }
    assert(rank == 180);
    for (int a : supp) for (int b : supp) if (a < b) for (int c : supp) if (b < c) {
        vector<int> common;
        for (const auto& [u, edges] : x.graph.adj) {
            bool ok = true;
            for (int e : edges) {
                int i = x.td.e_to_pos.at(e);
                auto color = x.td.cols[a].get(i);
                if (color != x.td.cols[b].get(i) || color != x.td.cols[c].get(i)) ok = false;
            }
            if (ok) common.push_back(u);
        }
        if (common.size() == 1) {
            cout << "W4 I-H ranks 179/180, support 54, engine colorings "
                 << a << " " << b << " " << c << ", unique common star "
                 << common.front() << "\n";
            return;
        }
    }
    cerr << "No triple with a unique common star\n";
    exit(3);
}

// Both boundary collars of a short disk. Work through all edges even
// though rotations are transitive. The two coordinates of F4 stay binary.
static void run_c20_collars() {
    SqCorner x;
    x.fill_primary(make_web_from_ccw(make_nanotube(5, 2)));
    assert(x.T() == 60 && x.dim() == 58 && x.graph.edges.size() == 30);
    for (const auto& d : x.td.d_counts) {
        (void)d;
        assert(d[0] == 1 && d[1] == 1 && d[2] == 1);
    }
    array<map<int, GF2Basis>, 3> spaces;
    array<map<int,int>, 2> counts;
    for (auto [e, ends] : x.graph.edges) {
        (void)ends;
        SqLocal loc(x.graph, e);
        auto [ok, flip] = ih_move(x.graph, e);
        if (!ok) throw logic_error("C20 edge flip");
        for (int j = 0; j < 2; ++j) {
            SqCorner src;
            if (!src.fill_reduction(j ? loc.smooth(x.graph, false) : flip.first))
                throw logic_error("C20 collar source");
            assert(src.T() == (j ? 36 : 72));
            unordered_map<ColKey, int, ColKeyHash> lookup;
            for (int i = 0; i < src.T(); ++i)
                lookup.emplace(loc.outside(src.td, i, j ? 3 : 1), i);
            assert((int)lookup.size() == src.T());
            int hits = 0;
            auto op = build_single_transfer(src.td, x.td, [&](int i, const ColKey&) {
                auto z = loc.outside(x.td, i, 0);
                auto p = lookup.find(z);
                if (p == lookup.end()) return make_tuple(false, ColKey{}, 0, 0, 0, 0);
                ++hits;
                int mask = (1 << z.get(loc.a)) | (1 << z.get(loc.b));
                return make_tuple(true, src.td.cols[p->second], -int(mask == 3), -int(mask == 5), 0, 0);
            });
            assert(hits == (j ? 24 : 36));
            for (const auto& [d, basis] : src.s) {
                if (d + 1 >= 0) continue;
                assert(d == -4 || d == -2);
                auto img = apply_sparse_transfer(basis.kept, vector<int>(basis.kept.size(), d), op, 1);
                for (const auto& v : img.first) {
                    ++counts[j][d+1];
                    spaces[j][d+1].add(v);
                    spaces[2][d+1].add(v);
                }
            }
        }
    }
    assert(counts[0][-3] == 180 && counts[0][-1] == 540);
    assert(counts[1][-3] == 90 && counts[1][-1] == 270);
    for (auto& s : spaces) {
        (void)s;
        assert(s.size() == 2 && s[-3].kept.size() == 9 && s[-1].kept.size() == 20);
    }
    for (int d : {-3,-1}) {
        GF2Basis rows;
        const auto& pos = x.s.at(-d).kept;
        for (const auto& v : spaces[2][d].kept) {
            F4Vec row((int)(pos.size()+63)/64);
            for (int j = 0; j < (int)pos.size(); ++j)
                row.set(j, f4_weighted_dot(v, pos[j], x.td.weights));
            rows.add(row);
        }
        assert(rows.kept.size() == spaces[2][d].kept.size());
        cout << "C20 d=" << d << " IH=" << counts[0][d] << " zip=" << counts[1][d]
             << " binary=" << spaces[2][d].kept.size() << " paired=" << rows.kept.size() << "\n";
    }
}

int main(int argc, char** argv) {
    if (argc < 2) {
        cerr << "Usage:\n  jflat verify | sweep <N> <expected> <max_k2> | c40_big <max_k2> <ranks...> | tube <p> <k> <max_k2>\n  jflat extra107 | kempe | torus | w4_stars | c20_collars | squares <N> <T> <max_edges> [extend] | squares all [extend] | export_basis [N T]\n";
        return 1;
    }
    string mode = argv[1];
    if (mode == "c20_collars") {
        run_c20_collars();
    } else if (mode == "w4_stars") {
        run_w4_stars();
    } else if (mode == "verify") {
        analyze_web("C20(Ih)", make_nanotube(5, 2), 99);
        analyze_web("C24(D6d)", make_nanotube(6, 2), 99);
        analyze_web("C30(D5h)", make_nanotube(5, 3), 99);
        analyze_web("C36(D6h)", make_nanotube(6, 3), 99);
        // Also test C20 #_3 C28(Td) (T=1800) and C20 #_3 C30#1(T=96) (T=960) and C20 #_2 C30#1 (T=1920)
        // Find C28(Td) (T=180) and C30#1 (T=96) via spiral
        auto get_isomer = [](int N, int target_T) {
            int F = N / 2 + 2, n_hex = F - 12;
            vector<uint8_t> mask(F, 0);
            fill(mask.end() - n_hex, mask.end(), 1);
            do {
                vector<array<int, 3>> adj;
                if (!fast_spiral_fullerene(N, mask, adj)) continue;
                if ((int)enumerate_tait(make_web_from_ccw(adj)).cols.size() == target_T) return adj;
            } while (next_permutation(mask.begin(), mask.end()));
            exit(3);
        };
        auto c20_t = make_nanotube(5, 2);
        auto c28td = get_isomer(28, 180);
        auto c30_96 = get_isomer(30, 96);
        auto c34_384 = get_isomer(34, 384); // has {0:1, 6:1}!
        analyze_web("C20#_3C28Td", connected_sum_3(c20_t, c28td), 15);
        analyze_web("C20#_3C30_96", connected_sum_3(c20_t, c30_96), 15);
        analyze_web("C20#_2C30_96", connected_sum_2(c20_t, c30_96), 15);
        analyze_web("C20#_3C34_06", connected_sum_3(c20_t, c34_384), 10);
    } else if (mode == "sweep") {
        int N = atoi(argv[2]), exp_cnt = atoi(argv[3]), max_k2 = atoi(argv[4]);
        sweep_fullerenes(N, exp_cnt, max_k2);
    } else if (mode == "c40_big") {
        // Run 2-step IH->IH on C40 isomers with rank in argv[2..] (1-indexed by Tait order)
        int max_k2 = atoi(argv[2]);
        set<int> want;
        for (int i = 3; i < argc; ++i) want.insert(atoi(argv[i]));
        int F = 22, n_hex = 10;
        vector<uint8_t> mask(F, 0);
        fill(mask.end() - n_hex, mask.end(), 1);
        set<vector<int>> seen;
        vector<vector<array<int, 3>>> isomers;
        do {
            vector<array<int, 3>> adj;
            if (!fast_spiral_fullerene(40, mask, adj)) continue;
            auto sig = canonical_sig(adj);
            if (seen.insert(sig).second) {
                isomers.push_back(std::move(adj));
                if ((int)isomers.size() == 40) break;
            }
        } while (next_permutation(mask.begin(), mask.end()));
        vector<pair<int, int>> order;
        for (int i = 0; i < (int)isomers.size(); ++i)
            order.emplace_back((int)enumerate_tait(make_web_from_ccw(isomers[i])).cols.size(), i);
        sort(order.begin(), order.end());
        for (int rank = 0; rank < (int)order.size(); ++rank) {
            if (want.count(rank + 1))
                analyze_web("C40#" + to_string(rank + 1), isomers[order[rank].second], max_k2);
        }
    } else if (mode == "torsion_test") {
        auto c20 = make_nanotube(5, 2);
        auto c20_s2 = connected_sum_2(c20, c20);
        auto w2 = make_web_from_ccw(c20_s2);
        cerr << "C20#_2C20 planar check V-E+F=" << ((int)w2.adj.size() - (int)w2.edges.size() + (int)w2.faces().size()) << "\n";
        analyze_web("C20#_2C20", c20_s2, 15);
        auto c20_s4 = connected_sum_4(c20, c20);
        auto w4 = make_web_from_ccw(c20_s4);
        cerr << "C20#_4C20 planar check V-E+F=" << ((int)w4.adj.size() - (int)w4.edges.size() + (int)w4.faces().size()) << "\n";
        analyze_web("C20#_4C20", c20_s4, 15);
        analyze_web("C36(D6h)", make_nanotube(6, 3), 99);
        // Also test C20 #_3 C28(Td) (T=1800) and C20 #_3 C30#1(T=96) (T=960) and C20 #_2 C30#1 (T=1920)
        // Find C28(Td) (T=180) and C30#1 (T=96) via spiral
        auto get_isomer = [](int N, int target_T) {
            int F = N / 2 + 2, n_hex = F - 12;
            vector<uint8_t> mask(F, 0);
            fill(mask.end() - n_hex, mask.end(), 1);
            do {
                vector<array<int, 3>> adj;
                if (!fast_spiral_fullerene(N, mask, adj)) continue;
                if ((int)enumerate_tait(make_web_from_ccw(adj)).cols.size() == target_T) return adj;
            } while (next_permutation(mask.begin(), mask.end()));
            exit(3);
        };
        auto c20_t = make_nanotube(5, 2);
        auto c28td = get_isomer(28, 180);
        auto c30_96 = get_isomer(30, 96);
        auto c34_384 = get_isomer(34, 384); // has {0:1, 6:1}!
        analyze_web("C20#_3C28Td", connected_sum_3(c20_t, c28td), 15);
        analyze_web("C20#_3C30_96", connected_sum_3(c20_t, c30_96), 15);
        analyze_web("C20#_2C30_96", connected_sum_2(c20_t, c30_96), 15);
        analyze_web("C20#_3C34_06", connected_sum_3(c20_t, c34_384), 10);
    } else if (mode == "batch_file") {
        ifstream fin(argv[2]);
        int n_g; fin >> n_g;
        for (int gi = 0; gi < n_g; ++gi) {
            string name; int V; fin >> name >> V;
            vector<array<int, 3>> adj(V);
            for (int u = 0; u < V; ++u) fin >> adj[u][0] >> adj[u][1] >> adj[u][2];
            analyze_web(name, adj, 10);
        }
    } else if (mode == "tube") {
        int p = atoi(argv[2]), k = atoi(argv[3]), max_k2 = atoi(argv[4]);
        analyze_web("Tube(" + to_string(p) + "," + to_string(k) + ")", make_nanotube(p, k), max_k2);
    } else if (mode == "kempe") {
        run_kempe_census();
    } else if (mode == "torus") {
        run_torus_census();
    } else if (mode == "extra107") {
        run_extra107();
    } else if (mode == "export_basis") {
        run_export_basis(argc, argv);
    } else if (mode == "squares") {
        if (argc >= 3 && string(argv[2]) == "all") {
            bool ext = (argc >= 4 && string(argv[3]) == "extend");
            vector<tuple<string, int, int>> targets = {
                {"C20#1", 20, 60}, {"C24#1", 24, 120}, {"C28#1", 28, 162}, {"C28#2", 28, 180},
                {"C30#2", 30, 132}, {"C36#3", 36, 402}, {"C36#6", 36, 432},
                {"C36#7", 36, 456}, {"C36#8", 36, 462}, {"C36#12", 36, 564},
                {"C36#14", 36, 888}
            };
            for (auto const& [lbl, n, T] : targets)
                run_square_for_graph(lbl, find_fullerene_by_NT(n, T), 999, ext);
        } else if (argc >= 4) {
            int n = atoi(argv[2]), T = atoi(argv[3]);
            int nmax = (argc >= 5 ? atoi(argv[4]) : 1);
            bool ext = (argc >= 6 && string(argv[5]) == "extend");
            run_square_for_graph("C" + to_string(n) + "(T=" + to_string(T) + ")", find_fullerene_by_NT(n, T), nmax, ext);
        } else {
            cerr << "Usage: jflat squares <N> <T> <max_edges> [extend] | jflat squares all [extend]\n";
            return 2;
        }
    }
    return 0;
}
