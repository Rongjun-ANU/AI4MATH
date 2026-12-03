// toroidal_beta_solver.cpp
// Authors: Gemini 4 Neon, GPT 6.2 Astra and Igniz
// Exact ray-backtracking solver for the minimum branching escape threshold
// beta(c_lat; T(a, b)) of the canonical 3-direction lattice Tait coloring c_lat
// on equilateral chiral toroidal fullerenes T(a, b) = H(1, a^2+ab+b^2, a*b^-1 mod k)
// for coprime a > b >= 1.
//
// Compile: g++ -O3 -std=c++17 -Wall -Wextra toroidal_beta_solver.cpp -o toroidal_beta_solver
// Run:     ./toroidal_beta_solver          (30 exact escape costs)
//          ./toroidal_beta_solver --deep   (all 35 exact escape costs in Table 2)

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

using namespace std;

static constexpr int MAXN = 1024;
static constexpr int WORDS = MAXN / 64;

struct Bitset {
    uint64_t w[WORDS];
    Bitset() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void or_with(const Bitset& o) {
        for (int i = 0; i < WORDS; ++i) w[i] |= o.w[i];
    }
};

struct Solver {
    int k = 0, tw = 0, n = 0;
    int nbr[MAXN][4];
    int branch_type[MAXN]; // 0 = non-branching, +1 or -1 = derangement type
    int num_branch = 0;
    int limit_n3 = 0;

    struct Port {
        int v;
        int c;
    };
    struct RayRec {
        int u, v, d, len;
    };
    vector<RayRec> witness_rays;
    bool record_witness = true;
    long long nodes_visited = 0;

    static inline int get_type(int c_edge, int d) {
        return (d == (c_edge % 3) + 1) ? 1 : -1;
    }
    static inline int get_d(int c_edge, int t) {
        return (t == 1) ? ((c_edge % 3) + 1) : (((c_edge + 1) % 3) + 1);
    }

    void init(int k_, int tw_) {
        if (k_ <= 0 || k_ > MAXN / 2 || tw_ < 0 || tw_ >= k_)
            throw invalid_argument("period or twist outside the solver's supported range");
        k = k_;
        tw = tw_;
        n = 2 * k;
        for (int c = 0; c < k; ++c) {
            int a = 2 * c;
            int b = 2 * c + 1;
            nbr[a][1] = b; nbr[b][1] = a;
            int a_next = 2 * ((c + 1) % k);
            nbr[b][2] = a_next; nbr[a_next][2] = b;
            int b_tw = 2 * ((c + tw) % k) + 1;
            nbr[a][3] = b_tw; nbr[b_tw][3] = a;
        }
    }

    // Each letter encodes the three colors at an A vertex as base-three digits
    // (colors 1,2,3 are digits 0,1,2). Recover the B rows from the same edges.
    bool verifies_coloring(string_view word, int cost) const {
        if (word.size() != static_cast<size_t>(k) || cost <= 0 || cost >= n) return false;
        vector<array<int, 4>> rows(n);
        for (int i = 0; i < k; ++i) {
            int code = word[i] - 'A';
            if (code < 0 || code >= 27) return false;
            int a = 2 * i;
            for (int d = 3; d >= 1; --d) {
                int color = code % 3 + 1;
                code /= 3;
                rows[a][d] = rows[nbr[a][d]][d] = color;
            }
        }
        int branches = 0;
        for (const auto& row : rows) {
            int mask = (1 << row[1]) | (1 << row[2]) | (1 << row[3]);
            if (mask != 0b1110) return false;
            if (row[1] != 1 && row[2] != 2 && row[3] != 3) ++branches;
        }
        return branches == cost;
    }

    bool check_deterministic_closure(const vector<Port>& open_ports, Bitset used_internal) {
        int m = static_cast<int>(open_ports.size());
        if (m == 0) return true;
        vector<bool> matched(m, false);
        vector<RayRec> local_rays;

        for (int i = 0; i < m; ++i) {
            if (matched[i]) continue;
            int v = open_ports[i].v;
            int c_start = open_ports[i].c;
            int d = get_d(c_start, branch_type[v]);
            int curr = v, c_edge = c_start;
            int steps = 0;
            bool closed = false;
            Bitset path_mask;

            while (steps < n) {
                steps++;
                int u = nbr[curr][c_edge];
                if (branch_type[u] != 0) {
                    if (get_d(c_edge, branch_type[u]) == d) {
                        int partner = -1;
                        for (int j = i + 1; j < m; ++j) {
                            if (!matched[j] && open_ports[j].v == u && open_ports[j].c == c_edge) {
                                partner = j;
                                break;
                            }
                        }
                        if (partner != -1) {
                            matched[i] = matched[partner] = true;
                            used_internal.or_with(path_mask);
                            if (record_witness) local_rays.push_back({v, u, d, steps});
                            closed = true;
                        }
                    }
                    break;
                }
                if (used_internal.test(u) || path_mask.test(u)) break;
                path_mask.set(u);
                curr = u;
                c_edge = 6 - d - c_edge;
            }
            if (!closed) return false;
        }
        if (record_witness) {
            for (const auto& r : local_rays) witness_rays.push_back(r);
        }
        return true;
    }

    bool backtrack(const vector<Port>& open_ports, const Bitset& used_internal) {
        nodes_visited++;
        if (open_ports.empty()) return true;
        if (num_branch == limit_n3) {
            return check_deterministic_closure(open_ports, used_internal);
        }

        int best_idx = -1;
        int best_opts = 1000000;
        int m = static_cast<int>(open_ports.size());

        for (int i = 0; i < m; ++i) {
            int v = open_ports[i].v;
            int c_start = open_ports[i].c;
            int d = get_d(c_start, branch_type[v]);
            int curr = v, c_edge = c_start;
            int opts = 0, steps = 0;
            while (steps < n) {
                steps++;
                int u = nbr[curr][c_edge];
                if (branch_type[u] != 0) {
                    if (get_d(c_edge, branch_type[u]) == d) {
                        for (int j = 0; j < m; ++j) {
                            if (j != i && open_ports[j].v == u && open_ports[j].c == c_edge) {
                                opts++;
                                break;
                            }
                        }
                    }
                    break;
                }
                if (used_internal.test(u)) break;
                opts++;
                if (opts >= best_opts) break;
                curr = u;
                c_edge = 6 - d - c_edge;
            }
            if (opts == 0) return false;
            if (opts < best_opts) {
                best_opts = opts;
                best_idx = i;
                if (best_opts == 1) break;
            }
        }

        int v = open_ports[best_idx].v;
        int c_start = open_ports[best_idx].c;
        int d = get_d(c_start, branch_type[v]);

        vector<Port> base_open;
        base_open.reserve(m + 2);
        for (int i = 0; i < m; ++i) {
            if (i != best_idx) base_open.push_back(open_ports[i]);
        }

        int curr = v, c_edge = c_start, steps = 0;
        Bitset path_mask;

        while (steps < n) {
            steps++;
            int u = nbr[curr][c_edge];
            if (branch_type[u] != 0) {
                if (get_d(c_edge, branch_type[u]) == d) {
                    int partner = -1;
                    for (int j = 0; j < static_cast<int>(base_open.size()); ++j) {
                        if (base_open[j].v == u && base_open[j].c == c_edge) {
                            partner = j;
                            break;
                        }
                    }
                    if (partner != -1) {
                        vector<Port> next_open = base_open;
                        next_open.erase(next_open.begin() + partner);
                        Bitset next_used = used_internal;
                        next_used.or_with(path_mask);
                        if (record_witness) witness_rays.push_back({v, u, d, steps});
                        if (backtrack(next_open, next_used)) return true;
                        if (record_witness) witness_rays.pop_back();
                    }
                }
                break;
            }
            if (used_internal.test(u) || path_mask.test(u)) break;

            int tu = get_type(c_edge, d);
            branch_type[u] = tu;
            num_branch++;
            vector<Port> next_open = base_open;
            for (int c = 1; c <= 3; ++c) {
                if (c != c_edge) next_open.push_back({u, c});
            }
            Bitset next_used = used_internal;
            next_used.or_with(path_mask);
            if (record_witness) witness_rays.push_back({v, u, d, steps});
            if (backtrack(next_open, next_used)) return true;
            if (record_witness) witness_rays.pop_back();
            num_branch--;
            branch_type[u] = 0;

            path_mask.set(u);
            curr = u;
            c_edge = 6 - d - c_edge;
        }
        return false;
    }

    bool solve(int target_n3, bool want_witness = true) {
        limit_n3 = target_n3;
        record_witness = want_witness;
        witness_rays.clear();
        nodes_visited = 0;

        for (int t0 : {1, -1}) {
            memset(branch_type, 0, sizeof(branch_type));
            branch_type[0] = t0;
            num_branch = 1;
            vector<Port> open_ports = {{0, 1}, {0, 2}, {0, 3}};
            Bitset used_internal;
            witness_rays.clear();
            if (backtrack(open_ports, used_internal)) return true;
        }
        return false;
    }
};

static long long mod_inv(long long a, long long m) {
    long long t = 0, newt = 1, r = m, newr = a % m;
    while (newr != 0) {
        long long q = r / newr;
        long long tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += m;
    return t;
}

int main(int argc, char** argv) {
    bool deep = (argc > 1 && string(argv[1]) == "--deep");
    Solver solver;

    cout << "=== Exact Toroidal Fullerene Escape Solver: beta(c_lat; T(a, b)) ===" << endl;
    cout << "Mode: " << (deep ? "DEEP (all 35 instances including T(13,2), T(15,2), T(11,7), T(13,8))"
                              : "STANDARD (30 fast instances; pass --deep for the 5 longest searches)")
         << endl;

    struct CensusCase {
        int a, b, limit, expected;
        string_view certificate{};
    };
    vector<CensusCase> tests = {
        {2, 1, 6, 2},   {3, 1, 6, 4},   {4, 1, 6, 4},   {5, 1, 6, 6},
        {6, 1, 6, 6},   {7, 1, 6, 6},   {8, 1, 6, 6},   {9, 1, 6, 6},
        {10, 1, 6, 6},  {11, 1, 6, 6},  {12, 1, 6, 6},
        {3, 2, 6, 2},   {5, 2, 6, 4},   {7, 2, 6, 6},   {9, 2, 6, 6},
        {11, 2, 8, 8},
        {4, 3, 6, 2},   {5, 3, 6, 4},   {7, 3, 6, 4},   {8, 3, 6, 4},
        {10, 3, 6, 6},  {11, 3, 6, 6},  {13, 3, 8, 8},  {14, 3, 8, 8},
        {5, 4, 6, 2},   {7, 4, 6, 4},   {9, 4, 6, 4},   {11, 4, 6, 6},
        {13, 4, 6, 6},  {15, 4, 6, 6},
    };
    if (deep) {
        // These explicit colorings also appear in Toroidal/Census.lean.
        tests.push_back({13, 2, 8, 10,
            "TLLTLLTLLTLLHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHF"
            "FHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFVFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHF"
            "FHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFHFFPL"
        });
        tests.push_back({15, 2, 8, 10,
            "TLLTLLTLLTLLTFFFFHFFHFFHFFHFFHFFFFHFFHFFHFFHFFHFFFFHFFHFFHFFHFFHFFFF"
            "HFFHFFHFFHFFHFFFFHFFHFFHFFHFFHFFFFHFFHFFHFFHFFHFFFFHFFHFFHFFHFFHFFVF"
            "FFHFFHFFHFFHFFHFFFFHFFHFFHFFHFFHFFFFHFFHFFHFFHFFHFFFFHFFHFFHFFHFFHFF"
            "FFHFFHFFHFFHFFHFFFFHFFHFFHFFHFFHFFFFHFFHFFHFFHFFHFFFVLL"
        });
        tests.push_back({16, 3, 8, 8});
        tests.push_back({11, 7, 8, 8});  // r = 5: exceeds 2*ceil(11/8) = 4
        tests.push_back({13, 8, 8, 8});  // r = 5: exceeds 2*ceil(13/9) = 4
    }

    int failures = 0;
    for (const auto& tc : tests) {
        int a = tc.a, b = tc.b, max_n3 = tc.limit, expected = tc.expected;
        int k = a * a + a * b + b * b;
        int tw = static_cast<int>((a * mod_inv(b, k)) % k);
        solver.init(k, tw);

        auto t0 = chrono::steady_clock::now();
        int ans = -1;
        for (int lim = 2; lim <= max_n3; lim += 2) {
            if (solver.solve(lim, true)) {
                ans = lim;
                break;
            }
        }
        auto t1 = chrono::steady_clock::now();
        double dt = chrono::duration<double>(t1 - t0).count();

        // Branch counts are even. Exclusion through the preceding even cost
        // and a proper coloring at the next cost determine the exact minimum.
        bool certified = !tc.certificate.empty() && ans == -1 && expected == max_n3 + 2 &&
                         solver.verifies_coloring(tc.certificate, expected);
        bool ok = (ans == expected) || certified;
        if (!ok) failures++;

        cout << "T(" << a << "," << b << ") k=" << k << " (n=" << 2 * k << ", tw=" << tw << "): ";
        if (ans != -1) {
            vector<int> lens;
            int tot_e = 0;
            for (const auto& r : solver.witness_rays) {
                tot_e += r.len;
                lens.push_back(r.len);
            }
            sort(lens.begin(), lens.end());
            cout << "beta(c_lat)=" << ans << " |E|=" << tot_e << " lens=[";
            for (size_t i = 0; i < lens.size(); ++i) cout << (i ? "," : "") << lens[i];
            cout << "] (" << dt << "s, nodes=" << solver.nodes_visited << ") "
                 << (ok ? "[OK]" : "[MISMATCH]") << endl;
        } else if (certified) {
            cout << "beta(c_lat)=" << expected << " (excluded through " << max_n3
                 << ", coloring certificate checked, nodes=" << solver.nodes_visited << ") [OK]" << endl;
        } else {
            cout << "beta(c_lat) > " << max_n3 << " (" << dt << "s, nodes=" << solver.nodes_visited
                 << ") " << (ok ? "[OK]" : "[MISMATCH]") << endl;
        }
    }

    cout << "\nSummary: " << (tests.size() - failures) << "/" << tests.size()
         << " exact assertions passed." << endl;
    return failures == 0 ? 0 : 1;
}
