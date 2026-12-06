// SPDX-License-Identifier: MIT
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <string>
#include <vector>
#include <omp.h>

struct RootedTree {
    int size;
    int root_deg;
    int max_total_deg_if_parent;
    std::vector<std::pair<int, int>> edges;
};

struct CentroidTreeGen {
    int max_s;
    std::vector<std::vector<RootedTree>> R;

    void init(int max_subtree_size, int max_delta = 99) {
        max_s = max_subtree_size;
        R.assign(max_s + 1, {});
        R[1].push_back({1, 0, 1, {}});
        for (int s = 2; s <= max_s; ++s) {
            int max_children = (max_delta < 99) ? (max_delta - 1) : (s - 1);
            std::vector<std::pair<int, int>> chosen;
            std::function<void(int, int, int)> gen = [&](int rem, int max_c, int min_idx_if_eq) {
                if (rem == 0) {
                    RootedTree rt{s, (int)chosen.size(), (int)chosen.size() + 1, {}};
                    int cur_v = 1;
                    for (auto [cs, cidx] : chosen) {
                        const auto& sub = R[cs][cidx];
                        if (sub.max_total_deg_if_parent > rt.max_total_deg_if_parent)
                            rt.max_total_deg_if_parent = sub.max_total_deg_if_parent;
                        rt.edges.push_back({0, cur_v});
                        for (auto [u, v] : sub.edges) rt.edges.push_back({u + cur_v, v + cur_v});
                        cur_v += cs;
                    }
                    R[s].push_back(std::move(rt));
                    return;
                }
                if ((int)chosen.size() >= max_children) return;
                int lim = std::min(rem, max_c);
                for (int cs = lim; cs >= 1; --cs) {
                    int start_idx = (cs == max_c) ? min_idx_if_eq : 0;
                    for (int idx = start_idx; idx < (int)R[cs].size(); ++idx) {
                        chosen.push_back({cs, idx});
                        gen(rem - cs, cs, idx);
                        chosen.pop_back();
                    }
                }
            };
            gen(s - 1, s - 1, 0);
        }
    }

    std::vector<std::vector<std::pair<int, int>>> generate_free_trees(int n, int max_delta = 99) const {
        std::vector<std::vector<std::pair<int, int>>> res;
        if (n == 1) { res.push_back({}); return res; }
        if (n == 2) { if (max_delta >= 1) res.push_back({{0, 1}}); return res; }
        int half_strict = (n - 1) / 2;
        assert(half_strict <= max_s);

        std::vector<std::pair<int, int>> chosen;
        std::function<void(int, int, int)> gen_uni = [&](int rem, int max_c, int min_idx_if_eq) {
            if (rem == 0) {
                if ((int)chosen.size() > max_delta) return;
                std::vector<std::pair<int, int>> edges;
                edges.reserve(n - 1);
                int cur_v = 1;
                for (auto [cs, cidx] : chosen) {
                    const auto& sub = R[cs][cidx];
                    if (sub.max_total_deg_if_parent > max_delta) return;
                    edges.push_back({0, cur_v});
                    for (auto [u, v] : sub.edges) edges.push_back({u + cur_v, v + cur_v});
                    cur_v += cs;
                }
                res.push_back(std::move(edges));
                return;
            }
            if ((int)chosen.size() >= max_delta) return;
            int lim = std::min(rem, max_c);
            for (int cs = lim; cs >= 1; --cs) {
                int start_idx = (cs == max_c) ? min_idx_if_eq : 0;
                for (int idx = start_idx; idx < (int)R[cs].size(); ++idx) {
                    if (R[cs][idx].max_total_deg_if_parent > max_delta) continue;
                    chosen.push_back({cs, idx});
                    gen_uni(rem - cs, cs, idx);
                    chosen.pop_back();
                }
            }
        };
        gen_uni(n - 1, half_strict, 0);

        if (n % 2 == 0) {
            int hs = n / 2;
            assert(hs <= max_s);
            for (int i = 0; i < (int)R[hs].size(); ++i) {
                if (R[hs][i].max_total_deg_if_parent > max_delta) continue;
                for (int j = i; j < (int)R[hs].size(); ++j) {
                    if (R[hs][j].max_total_deg_if_parent > max_delta) continue;
                    std::vector<std::pair<int, int>> edges;
                    edges.reserve(n - 1);
                    edges.push_back({0, hs});
                    for (auto [u, v] : R[hs][i].edges) edges.push_back({u, v});
                    for (auto [u, v] : R[hs][j].edges) edges.push_back({u + hs, v + hs});
                    res.push_back(std::move(edges));
                }
            }
        }
        return res;
    }
};

struct Graph64 {
    int n;
    int max_deg;
    uint64_t adj[64];
    int deg[64];
    uint64_t high_deg_mask;
    int twin_rep[64];
    int num_twin_groups;
    uint64_t twin_groups[32];

    void build(int n_, const std::vector<std::pair<int, int>>& edges) {
        n = n_;
        max_deg = 0;
        high_deg_mask = 0;
        num_twin_groups = 0;
        for (int i = 0; i < n; ++i) { adj[i] = 0; deg[i] = 0; twin_rep[i] = -1; }
        for (auto [u, v] : edges) {
            adj[u] |= (1ULL << v); adj[v] |= (1ULL << u);
            deg[u]++; deg[v]++;
        }
        for (int i = 0; i < n; ++i) {
            if (deg[i] > max_deg) max_deg = deg[i];
            if (deg[i] >= 3) high_deg_mask |= (1ULL << i);
        }
        for (int p = 0; p < n; ++p) {
            int first_leaf = -1;
            uint64_t mask = 0;
            for (int v = 0; v < n; ++v) {
                if (deg[v] == 1 && (adj[p] & (1ULL << v))) {
                    if (first_leaf == -1) first_leaf = v;
                    mask |= (1ULL << v);
                }
            }
            if (first_leaf != -1 && (mask & (mask - 1))) {
                twin_groups[num_twin_groups++] = mask;
                for (int v = 0; v < n; ++v) if (mask & (1ULL << v)) twin_rep[v] = first_leaf;
            }
        }
    }
};

template <int BITS>
struct FlatTT64 {
    static constexpr size_t SIZE = 1ULL << BITS;
    static constexpr size_t MASK = SIZE - 1;
    struct Entry { uint64_t key; uint32_t gen; uint8_t val; };
    std::vector<Entry> tab;
    uint32_t cur_gen = 1;
    FlatTT64() : tab(SIZE, {0, 0, 0}) {}
    void reset() { if (++cur_gen == 0) { std::memset(tab.data(), 0, SIZE * sizeof(Entry)); cur_gen = 1; } }
    inline uint8_t get(uint64_t key) const {
        size_t idx = (key * 0x9E3779B97F4A7C15ULL) >> (64 - BITS);
        for (int p = 0; p < 4; ++p) {
            const auto& e = tab[(idx + p) & MASK];
            if (e.gen != cur_gen) return 0;
            if (e.key == key) return e.val;
        }
        return 0;
    }
    inline void put(uint64_t key, uint8_t val) {
        size_t idx = (key * 0x9E3779B97F4A7C15ULL) >> (64 - BITS);
        for (int p = 0; p < 4; ++p) {
            auto& e = tab[(idx + p) & MASK];
            if (e.gen != cur_gen || e.key == key) { e.key = key; e.gen = cur_gen; e.val = val; return; }
        }
        tab[idx] = {key, cur_gen, val};
    }
};

template <int BITS>
struct TT192 {
    static constexpr size_t SIZE = 1ULL << BITS;
    static constexpr size_t MASK = SIZE - 1;
    struct Entry { uint64_t k0, k1, k2; uint32_t gen; uint8_t val; };
    std::vector<Entry> tab;
    uint32_t cur_gen = 1;
    TT192() : tab(SIZE, {0, 0, 0, 0, 0}) {}
    void reset() { if (++cur_gen == 0) { std::memset(tab.data(), 0, SIZE * sizeof(Entry)); cur_gen = 1; } }
    inline uint64_t hash(uint64_t k0, uint64_t k1, uint64_t k2) const {
        uint64_t h = k0 ^ (k1 * 0x9E3779B97F4A7C15ULL) ^ (k2 * 0xBF58476D1CE4E5B9ULL);
        return (h ^ (h >> 30)) * 0x94D049BB133111EBULL;
    }
    inline uint8_t get(uint64_t k0, uint64_t k1, uint64_t k2) const {
        size_t idx = hash(k0, k1, k2) >> (64 - BITS);
        for (int p = 0; p < 4; ++p) {
            const auto& e = tab[(idx + p) & MASK];
            if (e.gen != cur_gen) return 0;
            if (e.k0 == k0 && e.k1 == k1 && e.k2 == k2) return e.val;
        }
        return 0;
    }
    inline void put(uint64_t k0, uint64_t k1, uint64_t k2, uint8_t val) {
        size_t idx = hash(k0, k1, k2) >> (64 - BITS);
        for (int p = 0; p < 4; ++p) {
            auto& e = tab[(idx + p) & MASK];
            if (e.gen != cur_gen || (e.k0 == k0 && e.k1 == k1 && e.k2 == k2)) {
                e.k0 = k0; e.k1 = k1; e.k2 = k2; e.gen = cur_gen; e.val = val; return;
            }
        }
        tab[idx] = {k0, k1, k2, cur_gen, val};
    }
};

// Marking game with Even-Slack Cancellation (slack_par in {0, 1})
bool solve_mark3_v3(const Graph64& G, uint64_t active, int slack_par, int turn, FlatTT64<18>& tt) {
    uint64_t rem_high = G.high_deg_mask & active;
    if (rem_high == 0) return true;

    int crit_cnt = 0, crit_v = -1;
    uint64_t tmp = rem_high;
    while (tmp) {
        int v = __builtin_ctzll(tmp); tmp &= tmp - 1;
        int mk_nb = __builtin_popcountll(G.adj[v] & ~active);
        if (mk_nb >= 3) return false;
        if (mk_nb == 2) {
            if (turn == 1) return false;
            crit_cnt++; crit_v = v;
            if (crit_cnt >= 2) return false;
        }
    }

    auto play_vertex = [&](uint64_t cur_act, int cur_sp, int v, int next_turn) -> bool {
        uint64_t next_unm = cur_act ^ (1ULL << v);
        uint64_t next_act = G.high_deg_mask & next_unm;
        if (next_act == 0) return true;
        while (true) {
            uint64_t exp = 0, c = next_act;
            while (c) { int u = __builtin_ctzll(c); c &= c - 1; exp |= (G.adj[u] & next_unm); }
            uint64_t na = next_act | exp;
            if (na == next_act) break;
            next_act = na;
        }
        int new_sp = (cur_sp ^ (__builtin_popcountll(next_unm ^ next_act) & 1));
        return solve_mark3_v3(G, next_act, new_sp, next_turn, tt);
    };

    if (turn == 0 && crit_cnt == 1) return play_vertex(active, slack_par, crit_v, 1);

    uint64_t c_act = active;
    for (int g = 0; g < G.num_twin_groups; ++g) {
        uint64_t tm = G.twin_groups[g];
        int k = __builtin_popcountll(c_act & tm);
        c_act &= ~tm;
        uint64_t x = tm;
        for (int i = 0; i < k; ++i) { uint64_t lsb = x & -x; c_act |= lsb; x ^= lsb; }
    }

    uint64_t key = (c_act << 2) | (uint64_t(slack_par) << 1) | uint64_t(turn);
    uint8_t cached = tt.get(key);
    if (cached) return cached == 1;

    int moves[64], mcnt = 0;
    uint64_t seen_twin = 0, cand = c_act;
    while (cand) {
        int v = __builtin_ctzll(cand); cand &= cand - 1;
        int tr = G.twin_rep[v];
        if (tr != -1) { if (seen_twin & (1ULL << tr)) continue; seen_twin |= (1ULL << tr); }
        moves[mcnt++] = v;
    }
    std::sort(moves, moves + mcnt, [&](int a, int b) {
        int sa = __builtin_popcountll(G.adj[a] & ~c_act) * 8 + G.deg[a];
        int sb = __builtin_popcountll(G.adj[b] & ~c_act) * 8 + G.deg[b];
        return sa > sb;
    });

    if (turn == 0) {
        for (int i = 0; i < mcnt; ++i) {
            if (play_vertex(c_act, slack_par, moves[i], 1)) { tt.put(key, 1); return true; }
        }
        if (slack_par && solve_mark3_v3(G, c_act, 0, 1, tt)) { tt.put(key, 1); return true; }
        tt.put(key, 2); return false;
    } else {
        for (int i = 0; i < mcnt; ++i) {
            if (!play_vertex(c_act, slack_par, moves[i], 0)) { tt.put(key, 2); return false; }
        }
        if (slack_par && !solve_mark3_v3(G, c_act, 0, 0, tt)) { tt.put(key, 2); return false; }
        tt.put(key, 1); return true;
    }
}

bool solve_mark3_entry_v3(const Graph64& G, FlatTT64<18>& tt) {
    if (G.high_deg_mask == 0) return true;
    tt.reset();
    uint64_t all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
    return solve_mark3_v3(G, all, 0, 0, tt);
}

// Check if a SINGLE connected component `comp_unm` of G[uncolored] satisfies Dunn Lemma 17!
inline bool component_satisfies_lemma17(const Graph64& G, uint64_t comp_unm, const uint8_t* bcol) {
    uint64_t rem_high = G.high_deg_mask & comp_unm;
    if (rem_high == 0) return true;

    uint8_t nmask[64];
    uint64_t t = rem_high;
    while (t) {
        int u = __builtin_ctzll(t); t &= t - 1;
        uint8_t m = 0;
        uint64_t nb = G.adj[u] & ~comp_unm; // colored neighbors of u!
        while (nb) { int w = __builtin_ctzll(nb); nb &= nb - 1; if (bcol[w]) m |= (1u << (bcol[w] - 1)); }
        if (m == 7) return false;
        nmask[u] = m;
    }

    uint64_t unvis = rem_high;
    while (unvis) {
        uint64_t seed = unvis & -unvis;
        uint64_t rcomp = seed;
        unvis ^= seed;
        uint64_t frontier = seed;
        while (frontier) {
            uint64_t next_f = 0, cur = frontier;
            while (cur) {
                int u = __builtin_ctzll(cur); cur &= cur - 1;
                uint64_t d1 = G.adj[u] & unvis;
                next_f |= d1; unvis ^= d1;
                uint64_t mid = G.adj[u] & comp_unm & ~G.high_deg_mask;
                while (mid) {
                    int w = __builtin_ctzll(mid); mid &= mid - 1;
                    uint64_t d2 = G.adj[w] & unvis;
                    next_f |= d2; unvis ^= d2;
                }
            }
            rcomp |= next_f;
            frontier = next_f;
        }
        int col_leaves = 0, heavy_edges = 0;
        uint64_t tmp = rcomp;
        while (tmp) {
            int u = __builtin_ctzll(tmp); tmp &= tmp - 1;
            col_leaves += __builtin_popcount(nmask[u]);
            if (col_leaves >= 2) return false;
            heavy_edges += __builtin_popcountll(G.adj[u] & rcomp);
        }
        heavy_edges >>= 1;
        if (col_leaves == 1) {
            if (heavy_edges > 0) return false;
        } else {
            if (heavy_edges > 0) {
                bool covered = false;
                uint64_t t2 = rcomp;
                while (t2) {
                    int v = __builtin_ctzll(t2); t2 &= t2 - 1;
                    if (__builtin_popcountll(G.adj[v] & rcomp) == heavy_edges) { covered = true; break; }
                }
                if (!covered) return false;
            }
        }
    }
    return true;
}

// Reduce uncolored mask: absorb ANY connected component of G[unm] that satisfies Lemma 17 into slack_par!
template <bool COMP_ABSORB>
inline void reduce_components(const Graph64& G, uint64_t unm, const uint8_t* col_in, uint64_t& out_act, uint8_t* out_bcol, int& io_slack_par) {
    if constexpr (!COMP_ABSORB) {
        uint64_t next_act = G.high_deg_mask & unm;
        if (next_act == 0) { out_act = 0; return; }
        while (true) {
            uint64_t exp = 0, cur = next_act;
            while (cur) { int u = __builtin_ctzll(cur); cur &= cur - 1; exp |= (G.adj[u] & unm); }
            uint64_t na = next_act | exp;
            if (na == next_act) break;
            next_act = na;
        }
        io_slack_par ^= (__builtin_popcountll(unm ^ next_act) & 1);
        out_act = next_act;
    } else {
        uint64_t keep = 0;
        uint64_t rem = unm;
        while (rem) {
            uint64_t seed = rem & -rem;
            uint64_t comp = seed;
            rem ^= seed;
            uint64_t front = seed;
            while (front) {
                uint64_t nf = 0, c = front;
                while (c) {
                    int u = __builtin_ctzll(c); c &= c - 1;
                    uint64_t nb = G.adj[u] & rem;
                    nf |= nb; rem ^= nb;
                }
                comp |= nf;
                front = nf;
            }
            if (component_satisfies_lemma17(G, comp, col_in)) {
                io_slack_par ^= (__builtin_popcountll(comp) & 1);
            } else {
                keep |= comp;
            }
        }
        out_act = keep;
    }
    if (out_act != 0) {
        for (int i = 0; i < G.n; ++i) {
            if (col_in[i] != 0 && (G.adj[i] & out_act)) out_bcol[i] = col_in[i];
            else out_bcol[i] = 0;
        }
    }
}

template <bool COMP_ABSORB>
bool solve_col3_v3(const Graph64& G, uint64_t active, const uint8_t* bcol, int slack_par, int turn, TT192<18>& tt) {
    uint64_t rem_high = G.high_deg_mask & active;
    if (rem_high == 0) return true;

    uint8_t nmask[64];
    uint64_t cand = active;
    while (cand) {
        int v = __builtin_ctzll(cand); cand &= cand - 1;
        uint8_t m = 0;
        uint64_t nb = G.adj[v] & ~active;
        while (nb) { int u = __builtin_ctzll(nb); nb &= nb - 1; if (bcol[u]) m |= (1u << (bcol[u] - 1)); }
        if (m == 7) return false;
        nmask[v] = m;
    }

    if constexpr (!COMP_ABSORB) {
        if (component_satisfies_lemma17(G, active, bcol)) return true;
    }

    bool has_threat = false;
    uint64_t allow_w[3] = {~0ULL, ~0ULL, ~0ULL}; // up to 192 (v,c) pairs -> supports n <= 64!
    uint64_t ht = rem_high;
    while (ht) {
        int v = __builtin_ctzll(ht); ht &= ht - 1;
        uint8_t m = nmask[v];
        if (__builtin_popcount(m) == 2) {
            int c3 = __builtin_ctz((~m) & 7) + 1;
            uint8_t c3_bit = 1u << (c3 - 1);
            uint64_t unm_nb = G.adj[v] & active;
            while (unm_nb) {
                int u = __builtin_ctzll(unm_nb); unm_nb &= unm_nb - 1;
                if ((nmask[u] & c3_bit) == 0) {
                    if (turn == 1) return false;
                    has_threat = true;
                    uint64_t cw[3] = {0, 0, 0};
                    auto set_bit = [&](int idx) { cw[idx >> 6] |= (1ULL << (idx & 63)); };
                    set_bit(v * 3 + (c3 - 1));
                    for (int c = 1; c <= 3; ++c) {
                        if (!(nmask[u] & (1u << (c - 1)))) set_bit(u * 3 + (c - 1));
                    }
                    uint64_t w_nb = G.adj[u] & active;
                    while (w_nb) {
                        int w = __builtin_ctzll(w_nb); w_nb &= w_nb - 1;
                        if (!(nmask[w] & c3_bit)) set_bit(w * 3 + (c3 - 1));
                    }
                    allow_w[0] &= cw[0]; allow_w[1] &= cw[1]; allow_w[2] &= cw[2];
                    if ((allow_w[0] | allow_w[1] | allow_w[2]) == 0) return false;
                }
            }
        }
    }

    static const uint8_t perms[6][4] = {
        {0,1,2,3},{0,1,3,2},{0,2,1,3},{0,2,3,1},{0,3,1,2},{0,3,2,1}
    };
    uint64_t bmask = 0;
    for (int i = 0; i < G.n; ++i) if (bcol[i]) bmask |= (1ULL << i);
    int num_perms = (bmask == 0) ? 1 : 6;

    uint64_t bk0 = ~0ULL, bk1 = ~0ULL, bk2 = ~0ULL;
    for (int pi = 0; pi < num_perms; ++pi) {
        const uint8_t* pm = perms[pi];
        uint64_t ta = active;
        uint8_t tb[64];
        for (int i = 0; i < G.n; ++i) tb[i] = pm[bcol[i]];
        for (int g = 0; g < G.num_twin_groups; ++g) {
            uint64_t tm = G.twin_groups[g];
            if ((ta & tm) == 0 && (bmask & tm) == 0) continue;
            int cnts[5] = {0,0,0,0,0};
            uint64_t x = tm;
            while (x) {
                int v = __builtin_ctzll(x); x &= x - 1;
                if (ta & (1ULL << v)) cnts[0]++;
                else if (tb[v]) cnts[tb[v]]++;
                else cnts[4]++;
            }
            ta &= ~tm; x = tm;
            for (int st : {3, 2, 1, 0, 4}) {
                for (int k = 0; k < cnts[st]; ++k) {
                    int v = __builtin_ctzll(x); x &= x - 1;
                    if (st == 0) { ta |= (1ULL << v); tb[v] = 0; }
                    else if (st == 4) { tb[v] = 0; }
                    else { tb[v] = (uint8_t)st; }
                }
            }
        }
        uint64_t c_lo = 0, c_hi = 0;
        int lim0 = std::min(G.n, 32);
        for (int i = 0; i < lim0; ++i) c_lo |= (uint64_t(tb[i]) << (2 * i));
        for (int i = 32; i < G.n; ++i) c_hi |= (uint64_t(tb[i]) << (2 * (i - 32)));
        uint64_t k2 = (ta << 2) | (uint64_t(slack_par) << 1) | uint64_t(turn);
        if (k2 < bk2 || (k2 == bk2 && (c_hi < bk1 || (c_hi == bk1 && c_lo < bk0)))) {
            bk2 = k2; bk1 = c_hi; bk0 = c_lo;
        }
    }

    uint8_t cached = tt.get(bk0, bk1, bk2);
    if (cached) return cached == 1;

    uint8_t used_global = 0;
    for (int i = 0; i < G.n; ++i) if (bcol[i]) used_global |= (1u << (bcol[i] - 1));

    struct Move { uint8_t v, c; int prio; };
    Move moves[192]; int mcnt = 0;
    uint64_t seen_twin = 0, mcand = active;
    while (mcand) {
        int v = __builtin_ctzll(mcand); mcand &= mcand - 1;
        int tr = G.twin_rep[v];
        if (tr != -1 && !has_threat) {
            if (seen_twin & (1ULL << tr)) continue;
            seen_twin |= (1ULL << tr);
        }
        uint8_t forbid = nmask[v];
        bool tried_fresh = false;
        for (int c = 1; c <= 3; ++c) {
            uint8_t bit = 1u << (c - 1);
            if (forbid & bit) continue;
            if (has_threat) {
                int idx = v * 3 + (c - 1);
                if (!((allow_w[idx >> 6] >> (idx & 63)) & 1ULL)) continue;
            } else {
                if (!(used_global & bit)) {
                    if (tried_fresh) continue;
                    tried_fresh = true;
                }
            }
            int prio = __builtin_popcount(forbid) * 16 + G.deg[v] * 4;
            moves[mcnt++] = {(uint8_t)v, (uint8_t)c, prio};
        }
    }
    std::sort(moves, moves + mcnt, [](const Move& a, const Move& b) { return a.prio > b.prio; });

    auto apply_and_recurse = [&](int v, uint8_t c, int next_turn) -> bool {
        uint64_t next_unm = active ^ (1ULL << v);
        uint8_t tmp_col[64];
        std::memcpy(tmp_col, bcol, G.n);
        tmp_col[v] = c;
        uint64_t next_act = 0;
        uint8_t nbcol[64];
        int next_sp = slack_par;
        reduce_components<COMP_ABSORB>(G, next_unm, tmp_col, next_act, nbcol, next_sp);
        if (next_act == 0) return true;
        return solve_col3_v3<COMP_ABSORB>(G, next_act, nbcol, next_sp, next_turn, tt);
    };

    if (turn == 0) {
        for (int i = 0; i < mcnt; ++i) {
            if (apply_and_recurse(moves[i].v, moves[i].c, 1)) { tt.put(bk0, bk1, bk2, 1); return true; }
        }
        if (!has_threat && slack_par && solve_col3_v3<COMP_ABSORB>(G, active, bcol, 0, 1, tt)) {
            tt.put(bk0, bk1, bk2, 1); return true;
        }
        tt.put(bk0, bk1, bk2, 2); return false;
    } else {
        for (int i = 0; i < mcnt; ++i) {
            if (!apply_and_recurse(moves[i].v, moves[i].c, 0)) { tt.put(bk0, bk1, bk2, 2); return false; }
        }
        if (slack_par && !solve_col3_v3<COMP_ABSORB>(G, active, bcol, 0, 0, tt)) {
            tt.put(bk0, bk1, bk2, 2); return false;
        }
        tt.put(bk0, bk1, bk2, 1); return true;
    }
}

template <bool COMP_ABSORB>
bool solve_col3_entry_v3(const Graph64& G, TT192<18>& tt) {
    if (G.high_deg_mask == 0) return true;
    tt.reset();
    uint64_t all = (G.n == 64) ? ~0ULL : ((1ULL << G.n) - 1ULL);
    uint8_t zero_col[64] = {0};
    uint64_t init_act = 0;
    uint8_t init_bcol[64] = {0};
    int sp = 0;
    reduce_components<COMP_ABSORB>(G, all, zero_col, init_act, init_bcol, sp);
    if (init_act == 0) return true;
    return solve_col3_v3<COMP_ABSORB>(G, init_act, init_bcol, sp, 0, tt);
}

int main(int argc, char** argv) {
    std::string mode = (argc > 1) ? argv[1] : "test16";
    auto t0 = std::chrono::steady_clock::now();

    if (mode == "test16") {
        CentroidTreeGen gen; gen.init(9, 99);
        for (int n = 1; n <= 16; ++n) {
            auto trees = gen.generate_free_trees(n, 99);
            int c4 = 0, g4_abs = 0, g4_noabs = 0;
            #pragma omp parallel reduction(+:c4,g4_abs,g4_noabs)
            {
                static thread_local FlatTT64<18> lmtt;
                static thread_local TT192<18> tt_a, tt_b;
                #pragma omp for schedule(dynamic, 4)
                for (int ti = 0; ti < (int)trees.size(); ++ti) {
                    Graph64 G; G.build(n, trees[ti]);
                    if (G.max_deg < 3) continue;
                    if (!solve_mark3_entry_v3(G, lmtt)) {
                        c4++;
                        bool wa = solve_col3_entry_v3<true>(G, tt_a);
                        bool wb = solve_col3_entry_v3<false>(G, tt_b);
                        if (wa != wb) {
                            #pragma omp critical
                            {
                                std::cerr << "ABSORB_MISMATCH n=" << n << " ti=" << ti << " wa=" << wa << " wb=" << wb << std::endl;
                                std::abort();
                            }
                        }
                        if (!wa) g4_abs++;
                        if (!wb) g4_noabs++;
                    }
                }
            }
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "V3_CHECK n=" << n << " c4=" << c4 << " g4=" << g4_abs << " dt=" << dt << "s" << std::endl;
        }
    } else if (mode == "subcubic") {
        int min_n = (argc > 2) ? std::stoi(argv[2]) : 17;
        int max_n = (argc > 3) ? std::stoi(argv[3]) : 24;
        CentroidTreeGen sub; sub.init((max_n / 2) + 1, 3);
        for (int n = min_n; n <= max_n; ++n) {
            auto trees = sub.generate_free_trees(n, 3);
            int c4 = 0, g4 = 0;
            #pragma omp parallel reduction(+:c4,g4)
            {
                static thread_local FlatTT64<18> lmtt;
                static thread_local TT192<18> lctt;
                #pragma omp for schedule(dynamic, 4)
                for (int ti = 0; ti < (int)trees.size(); ++ti) {
                    Graph64 G; G.build(n, trees[ti]);
                    if (G.max_deg < 3) continue;
                    if (!solve_mark3_entry_v3(G, lmtt)) {
                        c4++;
                        if (!solve_col3_entry_v3<true>(G, lctt)) {
                            g4++;
                            #pragma omp critical
                            {
                                std::cout << "SUBCUBIC_WITNESS n=" << n << " ti=" << ti << " edges:";
                                for (auto [u, v] : trees[ti]) std::cout << " (" << u << "," << v << ")";
                                std::cout << std::endl;
                            }
                        }
                    }
                }
            }
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::cout << "SUB_V3 n=" << n << " total_d<=3=" << trees.size() << " col_g4=" << c4 << " chi_g4=" << g4 << " dt=" << dt << "s" << std::endl;
            if (g4 > 0) break;
        }
    }
    return 0;
}
