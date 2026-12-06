// SPDX-License-Identifier: MIT
// Exact C++17 OpenMP enumeration for:
//   (1) Concentric-Free Noncrossing Matchings a(1..24), p(1..24), and midpoint-set injectivity check
//   (2) Unlabeled Tree Game Coloring col_g(T)=4 (n=1..18) and Game Chromatic chi_g(T)=4 (n=1..16)
// Usage:
//   g++ -O3 -fopenmp -std=c++17 tools/konu12_cfdyck_and_tree_game_solver.cpp -o cfdyck_tree_solver
//   ./cfdyck_tree_solver --cf-max 24 --tree-max 18 --chi-max 16

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <functional>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>

static void run_cfdyck(int max_n) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::vector<uint64_t>> F(max_n + 1);
    F[0] = {0ULL};
    for (int n = 1; n <= max_n; ++n) {
        std::vector<uint64_t> cur;
        uint64_t p_n = 0;
        size_t est = (n >= 2) ? F[n - 1].size() * 23 / 10 + 16 : 4;
        cur.reserve(est);
        for (int k = 1; k <= n; ++k) {
            uint64_t arch_bit = 1ULL << (k - 1);
            std::vector<uint64_t> valid_in;
            valid_in.reserve(F[k - 1].size());
            for (uint64_t m_in : F[k - 1]) {
                uint64_t sm = m_in << 1;
                if ((sm & arch_bit) == 0) {
                    valid_in.push_back(sm | arch_bit);
                }
            }
            if (k == n) p_n = valid_in.size();
            int sh = 2 * k;
            const auto& out_vec = F[n - k];
            for (uint64_t sm : valid_in) {
                for (uint64_t m_out : out_vec) {
                    cur.push_back(sm | (m_out << sh));
                }
            }
        }
        uint64_t total = cur.size();
        std::sort(cur.begin(), cur.end());
        cur.erase(std::unique(cur.begin(), cur.end()), cur.end());
        uint64_t distinct = cur.size();
        assert(total == distinct);
        F[n] = std::move(cur);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "CFDYCK n=" << n << " a=" << total << " p=" << p_n
                  << " collisions=" << (total - distinct) << " dt=" << dt << "s" << std::endl;
    }
}


#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <functional>
#include <chrono>
#include <cassert>
#include <omp.h>

struct RootedPool {
    std::vector<std::vector<int>> children;
    std::vector<int> sz;
    std::vector<std::vector<int>> by_size;
    void init(int max_n) {
        by_size.resize(max_n + 1);
        children.push_back({}); sz.push_back(1); by_size[1].push_back(0);
        for (int n = 2; n <= max_n; ++n) {
            std::vector<int> cur;
            std::function<void(int, int, int)> dfs = [&](int rem, int max_s, int min_idx) {
                if (rem == 0) {
                    int id = children.size();
                    children.push_back(cur); sz.push_back(n); by_size[n].push_back(id);
                    return;
                }
                for (int s = std::min(rem, max_s); s >= 1; --s) {
                    const auto& list = by_size[s];
                    int st = (s == max_s) ? min_idx : 0;
                    for (int i = st; i < (int)list.size(); ++i) {
                        cur.push_back(list[i]);
                        dfs(rem - s, s, i);
                        cur.pop_back();
                    }
                }
            };
            dfs(n - 1, n - 1, 0);
        }
    }
    void build_adj(int id, int& nxt, std::vector<std::vector<int>>& adj) const {
        int u = nxt++;
        for (int cid : children[id]) {
            int v = nxt; build_adj(cid, nxt, adj);
            adj[u].push_back(v); adj[v].push_back(u);
        }
    }
    std::vector<std::vector<std::vector<int>>> free_trees(int n) const {
        std::vector<std::vector<std::vector<int>>> res;
        int half = (n - 1) / 2;
        for (int id : by_size[n]) {
            bool ok = true;
            for (int cid : children[id]) if (sz[cid] > half) { ok = false; break; }
            if (ok) {
                std::vector<std::vector<int>> adj(n); int nxt = 0;
                build_adj(id, nxt, adj); res.push_back(std::move(adj));
            }
        }
        if (n % 2 == 0) {
            const auto& hl = by_size[n / 2];
            for (int i = 0; i < (int)hl.size(); ++i) {
                for (int j = i; j < (int)hl.size(); ++j) {
                    std::vector<std::vector<int>> adj(n); int nxt = 0;
                    int r1 = nxt; build_adj(hl[i], nxt, adj);
                    int r2 = nxt; build_adj(hl[j], nxt, adj);
                    adj[r1].push_back(r2); adj[r2].push_back(r1);
                    res.push_back(std::move(adj));
                }
            }
        }
        return res;
    }
};

struct TreeInfo {
    int n, max_d;
    uint32_t nbr[20];
    int deg[20];
    int leaf_parent[20];
    std::vector<int> leaf_groups[20];
    std::vector<std::vector<int>> adj;
};

// Flat zero-malloc open-addressing hash table with generation counter!
template<size_t BITS>
struct FlatTT {
    static constexpr size_t SZ = 1ULL << BITS;
    std::vector<uint64_t> keys;
    std::vector<uint32_t> gens;
    std::vector<uint8_t> vals;
    uint32_t cur_gen = 1;
    FlatTT() : keys(SZ, 0), gens(SZ, 0), vals(SZ, 0) {}
    void next_gen() { ++cur_gen; }
    inline uint8_t get(uint64_t k) const {
        size_t h = (k * 11400714819323198485ULL) >> (64 - BITS);
        for (int p = 0; p < 32; ++p) {
            if (gens[h] != cur_gen) return 0;
            if (keys[h] == k) return vals[h];
            h = (h + 1) & (SZ - 1);
        }
        return 0;
    }
    inline void put(uint64_t k, uint8_t v) {
        size_t h = (k * 11400714819323198485ULL) >> (64 - BITS);
        for (int p = 0; p < 32; ++p) {
            if (gens[h] != cur_gen || keys[h] == k) {
                keys[h] = k; gens[h] = cur_gen; vals[h] = v;
                return;
            }
            h = (h + 1) & (SZ - 1);
        }
        keys[h] = k; gens[h] = cur_gen; vals[h] = v;
    }
};

// Unpruned reference marking solver for cross-check on n<=11
bool solve_mark3_unpruned(const TreeInfo& T, uint32_t mask, int turn, uint32_t full, FlatTT<16>& tt) {
    if (mask == full) return true;
    uint64_t key = ((uint64_t)mask << 1) | turn;
    uint8_t m = tt.get(key);
    if (m) return m == 1;
    uint32_t um = full ^ mask;
    uint32_t tmp = um;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (T.deg[v] >= 3 && __builtin_popcount(T.nbr[v] & mask) >= 3) { tt.put(key, 2); return false; }
    }
    tmp = um;
    if (turn == 0) {
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (solve_mark3_unpruned(T, mask | (1u << v), 1, full, tt)) { tt.put(key, 1); return true; }
        }
        tt.put(key, 2); return false;
    } else {
        while (tmp) {
            int v = __builtin_ctz(tmp); tmp &= tmp - 1;
            if (!solve_mark3_unpruned(T, mask | (1u << v), 0, full, tt)) { tt.put(key, 2); return false; }
        }
        tt.put(key, 1); return true;
    }
}

bool solve_mark3(const TreeInfo& T, uint32_t mask, int turn, uint32_t full, FlatTT<18>& tt) {
    if (mask == full) return true;
    uint32_t cmask = mask;
    for (int p = 0; p < T.n; ++p) {
        const auto& lg = T.leaf_groups[p];
        if (lg.size() >= 2) {
            int cnt = 0;
            for (int u : lg) { if ((cmask >> u) & 1) ++cnt; cmask &= ~(1u << u); }
            for (int j = 0; j < cnt; ++j) cmask |= (1u << lg[j]);
        }
    }
    uint64_t key = ((uint64_t)cmask << 1) | turn;
    uint8_t m = tt.get(key);
    if (m) return m == 1;

    uint32_t um = full ^ cmask;
    uint32_t tmp = um;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        if (T.deg[v] >= 3 && __builtin_popcount(T.nbr[v] & cmask) >= 3) { tt.put(key, 2); return false; }
    }
    uint32_t seen_p = 0; bool seen_pass = false;
    int cand[20]; int cc = 0;
    tmp = um;
    while (tmp) {
        int v = __builtin_ctz(tmp); tmp &= tmp - 1;
        int p = T.leaf_parent[v];
        if (p >= 0) {
            if ((cmask >> p) & 1) { if (seen_pass) continue; seen_pass = true; }
            else { if ((seen_p >> p) & 1) continue; seen_p |= (1u << p); }
        }
        cand[cc++] = v;
    }
    if (turn == 1) {
        for (int i = 0; i < cc; ++i) {
            int v = cand[i]; uint32_t nm = cmask | (1u << v);
            uint32_t nb = T.nbr[v] & (full ^ nm);
            while (nb) {
                int u = __builtin_ctz(nb); nb &= nb - 1;
                if (T.deg[u] >= 3 && __builtin_popcount(T.nbr[u] & nm) >= 3) { tt.put(key, 2); return false; }
            }
        }
        std::sort(cand, cand + cc, [&](int a, int b) { return T.deg[a] > T.deg[b]; });
        for (int i = 0; i < cc; ++i) {
            if (!solve_mark3(T, cmask | (1u << cand[i]), 0, full, tt)) { tt.put(key, 2); return false; }
        }
        tt.put(key, 1); return true;
    } else {
        std::pair<int,int> moves[20];
        for (int i = 0; i < cc; ++i) {
            int v = cand[i];
            int mc = (T.deg[v] >= 3) ? __builtin_popcount(T.nbr[v] & cmask) : -1;
            moves[i] = {-(mc * 32 + T.deg[v]), v};
        }
        std::sort(moves, moves + cc);
        for (int i = 0; i < cc; ++i) {
            if (solve_mark3(T, cmask | (1u << moves[i].second), 1, full, tt)) { tt.put(key, 1); return true; }
        }
        tt.put(key, 2); return false;
    }
}

bool solve_col3_bnd(const TreeInfo& T, int* colors, int colored_cnt, int turn, FlatTT<20>& tt) {
    int n = T.n;
    if (colored_cnt == n) return true;
    uint32_t umask = 0;
    for (int v = 0; v < n; ++v) if (!colors[v]) umask |= (1u << v);

    int avail[20];
    for (int v = 0; v < n; ++v) if (!colors[v]) {
        int u_m = 0;
        for (int u : T.adj[v]) if (colors[u]) u_m |= (1 << (colors[u] - 1));
        int av = 7 ^ u_m;
        if (av == 0) return false;
        avail[v] = av;
    }

    int bcol[20];
    int used_bnd = 0;
    for (int v = 0; v < n; ++v) {
        if (!colors[v]) bcol[v] = 0;
        else if (T.nbr[v] & umask) { bcol[v] = colors[v]; used_bnd |= (1 << (colors[v] - 1)); }
        else bcol[v] = 4;
    }
    for (int p = 0; p < n; ++p) {
        const auto& lg = T.leaf_groups[p];
        if (lg.size() >= 2) {
            int lc[20];
            for (size_t j = 0; j < lg.size(); ++j) lc[j] = bcol[lg[j]];
            std::sort(lc, lc + lg.size());
            for (size_t j = 0; j < lg.size(); ++j) bcol[lg[j]] = lc[j];
        }
    }
    int mp[4] = {0, 0, 0, 0}; int nxt = 1;
    uint64_t code = 0;
    for (int v = 0; v < n; ++v) {
        int c = bcol[v];
        int enc = 0;
        if (c == 4) enc = 4;
        else if (c >= 1) {
            int mc = mp[c];
            if (!mc) { mc = nxt++; mp[c] = mc; }
            enc = mc;
        }
        code = (code << 3) | enc;
    }
    uint64_t key = (code << 1) | turn;
    uint8_t m = tt.get(key);
    if (m) return m == 1;

    uint32_t seen_p = 0; bool seen_pass = false;
    int cand_v[20]; int vc = 0;
    for (int v = 0; v < n; ++v) if (!colors[v]) {
        int p = T.leaf_parent[v];
        if (p >= 0) {
            if (colors[p]) { if (seen_pass) continue; seen_pass = true; }
            else { if ((seen_p >> p) & 1) continue; seen_p |= (1u << p); }
        }
        cand_v[vc++] = v;
    }

    if (turn == 1) {
        struct Move { int score, v, c; };
        Move moves[60]; int mc = 0;
        for (int idx = 0; idx < vc; ++idx) {
            int v = cand_v[idx];
            int av = avail[v];
            bool no_uncol_nbr = ((T.nbr[v] & umask) == 0);
            bool tried_fresh = false, tried_dead = false;
            for (int ci = 0; ci < 3; ++ci) {
                int bit = 1 << ci;
                if (av & bit) {
                    if (no_uncol_nbr) { if (tried_dead) continue; tried_dead = true; }
                    else if (!(used_bnd & bit)) { if (tried_fresh) continue; tried_fresh = true; }
                    int threat = 0;
                    for (int u : T.adj[v]) if (!colors[u]) {
                        int nav = avail[u] & (~bit);
                        if (nav == 0) { tt.put(key, 2); return false; }
                        int pc = __builtin_popcount(nav);
                        if (pc == 1) threat += 4;
                        else if (pc == 2) threat += 1;
                    }
                    moves[mc++] = {-(threat * 32 + T.deg[v]), v, ci + 1};
                }
            }
        }
        std::sort(moves, moves + mc, [](const Move& a, const Move& b) { return a.score < b.score; });
        for (int i = 0; i < mc; ++i) {
            colors[moves[i].v] = moves[i].c;
            bool ok = solve_col3_bnd(T, colors, colored_cnt + 1, 0, tt);
            colors[moves[i].v] = 0;
            if (!ok) { tt.put(key, 2); return false; }
        }
        tt.put(key, 1); return true;
    } else {
        std::sort(cand_v, cand_v + vc, [&](int a, int b) {
            int pa = __builtin_popcount(avail[a]), pb = __builtin_popcount(avail[b]);
            if (pa != pb) return pa < pb;
            return T.deg[a] > T.deg[b];
        });
        for (int idx = 0; idx < vc; ++idx) {
            int v = cand_v[idx];
            int av = avail[v];
            bool no_uncol_nbr = ((T.nbr[v] & umask) == 0);
            bool tried_fresh = false, tried_dead = false;
            for (int ci = 0; ci < 3; ++ci) {
                int bit = 1 << ci;
                if (av & bit) {
                    if (no_uncol_nbr) { if (tried_dead) continue; tried_dead = true; }
                    else if (!(used_bnd & bit)) { if (tried_fresh) continue; tried_fresh = true; }
                    colors[v] = ci + 1;
                    bool ok = solve_col3_bnd(T, colors, colored_cnt + 1, 1, tt);
                    colors[v] = 0;
                    if (ok) { tt.put(key, 1); return true; }
                }
            }
        }
        tt.put(key, 2); return false;
    }
}

static void run_trees(int max_n, int chi_max) {
    auto t0 = std::chrono::steady_clock::now();
    const int MAX_N = max_n;
    RootedPool pool; pool.init(MAX_N);
    for (int n = 1; n <= MAX_N; ++n) {
        auto trees = pool.free_trees(n);
        int c4 = 0, g4 = 0, g4_deg3 = 0, g4_deg4 = 0, g4_deg5p = 0;
        bool do_chi = (n <= chi_max); // exact chi_g up to n=16, exact col_g up to n=18
        #pragma omp parallel reduction(+:c4,g4,g4_deg3,g4_deg4,g4_deg5p)
        {
            FlatTT<18> mtt;
            FlatTT<16> mtt_ref;
            FlatTT<20> ctt;
            #pragma omp for schedule(dynamic, 2)
            for (int ti = 0; ti < (int)trees.size(); ++ti) {
                if (n <= 3) continue;
                TreeInfo T; T.n = n; T.max_d = 0; T.adj = trees[ti];
                for (int u = 0; u < n; ++u) {
                    T.nbr[u] = 0; T.deg[u] = T.adj[u].size();
                    if (T.deg[u] > T.max_d) T.max_d = T.deg[u];
                    for (int v : T.adj[u]) T.nbr[u] |= (1u << v);
                    T.leaf_parent[u] = (T.deg[u] == 1) ? T.adj[u][0] : -1;
                    if (T.leaf_parent[u] >= 0) T.leaf_groups[T.leaf_parent[u]].push_back(u);
                }
                if (T.max_d < 3) continue;
                mtt.next_gen();
                bool w3 = solve_mark3(T, 0u, 0, (1u << n) - 1u, mtt);
                if (n <= 11) {
                    mtt_ref.next_gen();
                    bool w3_ref = solve_mark3_unpruned(T, 0u, 0, (1u << n) - 1u, mtt_ref);
                    if (w3 != w3_ref) std::abort();
                }
                if (!w3) {
                    c4 += 1;
                    if (do_chi) {
                        ctt.next_gen();
                        int colors[20] = {0};
                        bool cw3 = solve_col3_bnd(T, colors, 0, 0, ctt);
                        if (!cw3) {
                            g4 += 1;
                            if (T.max_d == 3) g4_deg3 += 1;
                            else if (T.max_d == 4) g4_deg4 += 1;
                            else g4_deg5p += 1;
                        }
                    }
                }
            }
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "n=" << n << " A000055=" << trees.size() << " col_g4=" << c4;
        if (do_chi) {
            std::cout << " chi_g4=" << g4 << " (d3=" << g4_deg3 << ",d4=" << g4_deg4 << ",d5+=" << g4_deg5p << ")"
                      << " gap=" << (c4 - g4);
        }
        std::cout << " dt=" << dt << "s" << std::endl;
    }
    }

int main(int argc, char** argv) {
    int cf_max = 20;
    int tree_max = 14;
    int chi_max = 14;
    for (int i = 1; i + 1 < argc; ++i) {
        if (std::strcmp(argv[i], "--cf-max") == 0) cf_max = std::stoi(argv[++i]);
        else if (std::strcmp(argv[i], "--tree-max") == 0) tree_max = std::stoi(argv[++i]);
        else if (std::strcmp(argv[i], "--chi-max") == 0) chi_max = std::stoi(argv[++i]);
    }
    if (cf_max > 0) run_cfdyck(cf_max);
    if (tree_max > 0) run_trees(tree_max, chi_max);
    return 0;
}
