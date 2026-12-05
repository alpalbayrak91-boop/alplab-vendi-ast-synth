// SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
// SPDX-License-Identifier: MIT
// Self-contained C++17 OpenMP Solver for Subgraph Centrality SC(i) = (exp(A))_{i,i}:
//   - OEIS-10252-9B9CF3-1 a_crown(4..18)
//   - OEIS-10252-9B9CF3-2 a_overtake(4..18)
//   - OEIS-22124-6A253E-1 u_leader(4..20)
//   - New candidate a_ep_rev(4..20) via 2-Vector Symmetric-Norm Propagation

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

struct RootedTree {
    int size;
    std::vector<std::pair<int, int>> edges;
};

static std::vector<std::vector<RootedTree>> rooted_by_size;

static void gen_multiset_partitions(
    int rem_size, int max_part_size, int max_sub_idx,
    std::vector<int>& current_ids,
    std::vector<std::vector<int>>& out
) {
    if (rem_size == 0) {
        out.push_back(current_ids);
        return;
    }
    int lim_s = std::min(rem_size, max_part_size);
    for (int s = lim_s; s >= 1; --s) {
        int id_start = (s == max_part_size) ? std::min((int)rooted_by_size[s].size() - 1, max_sub_idx)
                                            : (int)rooted_by_size[s].size() - 1;
        for (int idx = id_start; idx >= 0; --idx) {
            int packed = (s << 16) | idx;
            current_ids.push_back(packed);
            gen_multiset_partitions(rem_size - s, s, idx, current_ids, out);
            current_ids.pop_back();
        }
    }
}

static void build_rooted_up_to(int max_m) {
    rooted_by_size.assign(max_m + 1, {});
    rooted_by_size[1].push_back({1, {}});
    for (int m = 2; m <= max_m; ++m) {
        std::vector<std::vector<int>> parts;
        std::vector<int> cur;
        gen_multiset_partitions(m - 1, m - 1, 1000000, cur, parts);
        for (const auto& p : parts) {
            RootedTree rt;
            rt.size = m;
            int offset = 1;
            for (int packed : p) {
                int s = packed >> 16;
                int idx = packed & 0xFFFF;
                const auto& sub = rooted_by_size[s][idx];
                rt.edges.push_back({0, offset});
                for (auto [u, v] : sub.edges) rt.edges.push_back({u + offset, v + offset});
                offset += s;
            }
            rooted_by_size[m].push_back(std::move(rt));
        }
    }
}

static constexpr int MAXN = 21;

struct FreeTreeSym {
    int n;
    std::vector<std::pair<int, int>> edges;
    int branch_type[MAXN];
    int copy_idx[MAXN];
};

static std::vector<FreeTreeSym> generate_free_trees_sym(int n) {
    std::vector<FreeTreeSym> trees;
    int max_sub = (n - 1) / 2;
    std::vector<std::vector<int>> parts;
    std::vector<int> cur;
    gen_multiset_partitions(n - 1, max_sub, 1000000, cur, parts);
    for (const auto& p : parts) {
        FreeTreeSym ft;
        ft.n = n;
        ft.branch_type[0] = -1;
        ft.copy_idx[0] = 0;
        int offset = 1;
        int prev_packed = -999;
        int c_idx = 0;
        for (int packed : p) {
            if (packed == prev_packed) c_idx++;
            else { prev_packed = packed; c_idx = 0; }
            int s = packed >> 16;
            int idx = packed & 0xFFFF;
            const auto& sub = rooted_by_size[s][idx];
            ft.edges.push_back({0, offset});
            for (auto [u, v] : sub.edges) ft.edges.push_back({u + offset, v + offset});
            for (int lp = 0; lp < s; ++lp) {
                ft.branch_type[offset + lp] = packed;
                ft.copy_idx[offset + lp] = c_idx;
            }
            offset += s;
        }
        trees.push_back(std::move(ft));
    }
    if (n % 2 == 0) {
        int m = n / 2;
        int cnt = (int)rooted_by_size[m].size();
        for (int i = 0; i < cnt; ++i) {
            for (int j = i; j < cnt; ++j) {
                FreeTreeSym ft;
                ft.n = n;
                const auto& rA = rooted_by_size[m][i];
                const auto& rB = rooted_by_size[m][j];
                ft.edges.push_back({0, m});
                for (auto [u, v] : rA.edges) ft.edges.push_back({u, v});
                for (auto [u, v] : rB.edges) ft.edges.push_back({u + m, v + m});
                int btA = (m << 16) | i;
                int btB = (m << 16) | j;
                for (int lp = 0; lp < m; ++lp) {
                    ft.branch_type[lp] = btA;
                    ft.copy_idx[lp] = 0;
                    ft.branch_type[m + lp] = btB;
                    ft.copy_idx[m + lp] = (i == j) ? 1 : 0;
                }
                trees.push_back(std::move(ft));
            }
        }
    }
    return trees;
}

struct GraphAdj {
    int n;
    int deg[MAXN];
    int nbr[MAXN][MAXN];
    uint32_t adj_mask[MAXN];
};

static void build_adj(int n, const std::vector<std::pair<int, int>>& edges, GraphAdj& g) {
    g.n = n;
    for (int i = 0; i < n; ++i) { g.deg[i] = 0; g.adj_mask[i] = 0; }
    for (auto [u, v] : edges) {
        g.nbr[u][g.deg[u]++] = v;
        g.nbr[v][g.deg[v]++] = u;
        g.adj_mask[u] |= (1u << v);
        g.adj_mask[v] |= (1u << u);
    }
}

static double INV_FACT[46];
static void init_inv_fact() {
    INV_FACT[0] = 1.0;
    for (int k = 1; k < 46; ++k) INV_FACT[k] = INV_FACT[k - 1] / (double)k;
}

static void compute_sc_all_symnorm(const GraphAdj& g, double sc[MAXN]) {
    int n = g.n;
    constexpr int M = 20;
    double cur[MAXN][MAXN] = {};
    double nxt[MAXN][MAXN] = {};
    for (int i = 0; i < n; ++i) {
        cur[i][i] = 1.0;
        sc[i] = 1.0 + 0.5 * (double)g.deg[i];
        for (int d = 0; d < g.deg[i]; ++d) nxt[i][g.nbr[i][d]] = 1.0;
    }
    for (int m = 1; m < M; ++m) {
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                cur[i][j] = nxt[i][j];
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) nxt[i][j] = 0.0;
            for (int d = 0; d < g.deg[i]; ++d) {
                int y = g.nbr[i][d];
                for (int j = 0; j < n; ++j) nxt[i][j] += cur[y][j];
            }
        }
        double w_odd = INV_FACT[2 * m + 1];
        double w_even = INV_FACT[2 * m + 2];
        for (int i = 0; i < n; ++i) {
            double s_odd = 0.0, s_even = 0.0;
            for (int j = 0; j < n; ++j) {
                s_odd += cur[i][j] * nxt[i][j];
                s_even += nxt[i][j] * nxt[i][j];
            }
            sc[i] += s_odd * w_odd + s_even * w_even;
        }
    }
}

static double compute_sc_chord_uv_diff_double(const GraphAdj& gT, int u, int v) {
    int n = gT.n;
    constexpr int M = 20;
    double cu[MAXN] = {}, cv[MAXN] = {};
    double nu[MAXN] = {}, nv[MAXN] = {};
    for (int d = 0; d < gT.deg[u]; ++d) nu[gT.nbr[u][d]] = 1.0;
    nu[v] = 1.0;
    for (int d = 0; d < gT.deg[v]; ++d) nv[gT.nbr[v][d]] = 1.0;
    nv[u] = 1.0;

    double diff = 0.5 * (double)(gT.deg[u] - gT.deg[v]);
    for (int m = 1; m < M; ++m) {
        for (int i = 0; i < n; ++i) { cu[i] = nu[i]; cv[i] = nv[i]; }
        for (int i = 0; i < n; ++i) {
            double su = 0.0, sv = 0.0;
            int dg = gT.deg[i];
            for (int d = 0; d < dg; ++d) {
                int y = gT.nbr[i][d];
                su += cu[y];
                sv += cv[y];
            }
            if (i == u) { su += cu[v]; sv += cv[v]; }
            else if (i == v) { su += cu[u]; sv += cv[u]; }
            nu[i] = su;
            nv[i] = sv;
        }
        double odd_u = 0.0, odd_v = 0.0, even_u = 0.0, even_v = 0.0;
        for (int i = 0; i < n; ++i) {
            odd_u += cu[i] * nu[i];
            odd_v += cv[i] * nv[i];
            even_u += nu[i] * nu[i];
            even_v += nv[i] * nv[i];
        }
        diff += (odd_u - odd_v) * INV_FACT[2 * m + 1] + (even_u - even_v) * INV_FACT[2 * m + 2];
    }
    return diff;
}

static int certified_sign_pair(const GraphAdj& g, int a, int b) {
    if (a == b) return 0;
    int n = g.n;
    __int128 ca[MAXN] = {}, cb[MAXN] = {}, na[MAXN] = {}, nb[MAXN] = {};
    ca[a] = 1; cb[b] = 1;
    bool all_eq = true;
    for (int k = 1; k < n; ++k) {
        for (int i = 0; i < n; ++i) {
            __int128 sa = 0, sb = 0;
            for (int d = 0; d < g.deg[i]; ++d) {
                int y = g.nbr[i][d];
                sa += ca[y]; sb += cb[y];
            }
            na[i] = sa; nb[i] = sb;
        }
        for (int i = 0; i < n; ++i) { ca[i] = na[i]; cb[i] = nb[i]; }
        if (ca[a] != cb[b]) all_eq = false;
    }
    if (all_eq) return 0;
    __float128 qa[MAXN] = {}, qb[MAXN] = {}, qna[MAXN] = {}, qnb[MAXN] = {};
    qa[a] = 1.0Q; qb[b] = 1.0Q;
    __float128 diff = 0.0Q, inv_f = 1.0Q;
    for (int k = 1; k <= 70; ++k) {
        inv_f /= (__float128)k;
        for (int i = 0; i < n; ++i) {
            __float128 sa = 0.0Q, sb = 0.0Q;
            for (int d = 0; d < g.deg[i]; ++d) {
                int y = g.nbr[i][d];
                sa += qa[y]; sb += qb[y];
            }
            qna[i] = sa; qnb[i] = sb;
        }
        for (int i = 0; i < n; ++i) { qa[i] = qna[i]; qb[i] = qnb[i]; }
        diff += (qa[a] - qb[b]) * inv_f;
    }
    return (diff > 0.0Q) ? 1 : -1;
}

static inline bool is_canonical_chord_clone(const FreeTreeSym& ft, int u, int v) {
    int bt_u = ft.branch_type[u], bt_v = ft.branch_type[v];
    int c_u = ft.copy_idx[u], c_v = ft.copy_idx[v];
    if (bt_u >= 0) {
        if (bt_u != bt_v) {
            if (c_u != 0) return false;
        } else {
            if (c_u == c_v) { if (c_u != 0) return false; }
            else {
                if (std::min(c_u, c_v) != 0 || std::max(c_u, c_v) != 1) return false;
            }
        }
    }
    if (bt_v >= 0 && bt_v != bt_u) {
        if (c_v != 0) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    init_inv_fact();
    int min_n = (argc > 1) ? std::stoi(argv[1]) : 4;
    int max_n = (argc > 2) ? std::stoi(argv[2]) : 18;
    bool ep_only = (argc > 3) && (std::string(argv[3]) == "--ep-only");
    build_rooted_up_to(max_n / 2 + 1);

    std::cout << "n,trees,u_leader,a_crown,a_overtake,a_ep_rev,ms\n";
    for (int n = min_n; n <= max_n; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        auto trees = generate_free_trees_sym(n);
        long long ul = 0, cr = 0, ov = 0, ep = 0;
        #pragma omp parallel for schedule(dynamic, 32) reduction(+:ul,cr,ov,ep)
        for (size_t ti = 0; ti < trees.size(); ++ti) {
            const auto& ft = trees[ti];
            GraphAdj gT;
            build_adj(n, ft.edges, gT);
            double scT[MAXN];
            compute_sc_all_symnorm(gT, scT);

            int w = 0;
            for (int i = 1; i < n; ++i) {
                double df = scT[i] - scT[w];
                int s = (std::abs(df) <= 1e-9) ? certified_sign_pair(gT, i, w) : ((df > 0.0) ? 1 : -1);
                if (s > 0) w = i;
            }
            bool unique_w = true;
            for (int i = 0; i < n; ++i) {
                if (i == w) continue;
                double df = scT[w] - scT[i];
                int s = (std::abs(df) <= 1e-9) ? certified_sign_pair(gT, w, i) : ((df > 0.0) ? 1 : -1);
                if (s <= 0) { unique_w = false; break; }
            }
            if (unique_w) ul++;

            bool has_cr = false, has_ov = false, has_ep = false;
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    if (gT.adj_mask[u] & (1u << v)) continue;
                    if (!is_canonical_chord_clone(ft, u, v)) continue;
                    bool need_by = !ep_only && unique_w && u != w && v != w && (!has_cr || !has_ov);
                    if (!need_by && has_ep) continue;

                    if (!has_ep) {
                        double d0 = scT[u] - scT[v];
                        int s0 = (std::abs(d0) <= 1e-9) ? certified_sign_pair(gT, u, v) : ((d0 > 0.0) ? 1 : -1);
                        if (s0 != 0) {
                            double d1 = compute_sc_chord_uv_diff_double(gT, u, v);
                            int s1 = 0;
                            if (std::abs(d1) <= 1e-9) {
                                GraphAdj gP = gT;
                                gP.nbr[u][gP.deg[u]++] = v; gP.nbr[v][gP.deg[v]++] = u;
                                s1 = certified_sign_pair(gP, u, v);
                            } else {
                                s1 = (d1 > 0.0) ? 1 : -1;
                            }
                            if (s0 * s1 < 0) has_ep = true;
                        }
                    }
                    if (need_by) {
                        GraphAdj gP = gT;
                        gP.nbr[u][gP.deg[u]++] = v; gP.nbr[v][gP.deg[v]++] = u;
                        double scP[MAXN];
                        compute_sc_all_symnorm(gP, scP);
                        if (!has_ov) {
                            for (int z = 0; z < n; ++z) {
                                if (z == u || z == v || z == w) continue;
                                double dz = scP[z] - scP[w];
                                int sz = (std::abs(dz) <= 1e-9) ? certified_sign_pair(gP, z, w) : ((dz > 0.0) ? 1 : -1);
                                if (sz > 0) { has_ov = true; break; }
                            }
                        }
                        if (!has_cr) {
                            int best = 0;
                            for (int i = 1; i < n; ++i) {
                                double db = scP[i] - scP[best];
                                int sb = (std::abs(db) <= 1e-9) ? certified_sign_pair(gP, i, best) : ((db > 0.0) ? 1 : -1);
                                if (sb > 0) best = i;
                            }
                            if (best != u && best != v && best != w) {
                                bool u_best = true;
                                for (int i = 0; i < n; ++i) {
                                    if (i == best) continue;
                                    double db = scP[best] - scP[i];
                                    int sb = (std::abs(db) <= 1e-9) ? certified_sign_pair(gP, best, i) : ((db > 0.0) ? 1 : -1);
                                    if (sb <= 0) { u_best = false; break; }
                                }
                                if (u_best) has_cr = true;
                            }
                        }
                    }
                }
            }
            if (has_cr) cr++;
            if (has_ov) ov++;
            if (has_ep) ep++;
        }
        auto t1 = std::chrono::steady_clock::now();
        long long ms = std::chrono::duration_cast<std::chrono::milliseconds>(t1 - t0).count();
        std::cout << n << "," << trees.size() << "," << ul << "," << cr << "," << ov << "," << ep << "," << ms << std::endl;
    }
    return 0;
}
