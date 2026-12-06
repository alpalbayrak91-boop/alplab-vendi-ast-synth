// SPDX-License-Identifier: MIT
// Exact Half-Diameter Reflection + {2,3,4,5}-Anchor OpenMP Solver for k = 2..8 Stubborn Sidon Sets
// Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
// Build: g++ -O3 -mpopcnt -fopenmp tools/konu12_stubborn_sidon_dmax_k8_solver.cpp -o /tmp/stubborn_sidon_k8

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <omp.h>
#include <vector>

using namespace std;

struct SideSet {
    int max_x;
    int second_x;
    vector<int> elems;
    __uint128_t diff_lo, diff_hi;
    __uint128_t psum_lo, psum_hi;
};

static inline bool has_bit(__uint128_t lo, __uint128_t hi, int b) {
    return (b < 128) ? ((lo >> b) & 1) : ((hi >> (b - 128)) & 1);
}

static inline void add_bit(__uint128_t& lo, __uint128_t& hi, int b) {
    if (b < 128) lo |= ((__uint128_t)1 << b);
    else if (b < 256) hi |= ((__uint128_t)1 << (b - 128));
}

static void gen_sides(
    int target_sz, int max_elem, int idx, int min_v,
    vector<int>& cur, __uint128_t dlo, __uint128_t dhi, vector<SideSet>& out
) {
    if (idx == target_sz) {
        __uint128_t slo = 0, shi = 0;
        for (int i = 0; i < target_sz; ++i)
            for (int j = i; j < target_sz; ++j)
                add_bit(slo, shi, cur[i] + cur[j]);
        out.push_back({cur.back(), target_sz > 1 ? cur[1] : 999, cur, dlo, dhi, slo, shi});
        return;
    }
    int rem = target_sz - idx;
    for (int x = min_v; x <= max_elem - rem + 1; ++x) {
        __uint128_t nlo = dlo, nhi = dhi;
        bool ok = true;
        for (int i = 0; i < idx; ++i) {
            int df = x - cur[i];
            if (has_bit(nlo, nhi, df)) { ok = false; break; }
            add_bit(nlo, nhi, df);
        }
        if (!ok) continue;
        cur[idx] = x;
        gen_sides(target_sz, max_elem, idx + 1, x + 1, cur, nlo, nhi, out);
    }
}

static bool full_check(const vector<int>& A, int D) {
    int k = static_cast<int>(A.size());
    uint64_t seen[7] = {0};
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            int df = A[j] - A[i];
            if (df <= 0 || ((seen[df >> 6] >> (df & 63)) & 1ULL)) return false;
            seen[df >> 6] |= (1ULL << (df & 63));
        }
    }
    int S[64], ns = 0;
    for (int i = 0; i < k; ++i)
        for (int j = i; j < k; ++j)
            S[ns++] = A[i] + A[j];
    uint64_t pdiff[10] = {0};
    for (int i = 0; i < ns; ++i) {
        for (int j = i + 1; j < ns; ++j) {
            int d = S[i] > S[j] ? S[i] - S[j] : S[j] - S[i];
            pdiff[d >> 6] |= (1ULL << (d & 63));
        }
    }
    for (int m = D + 1; m <= 2 * D; ++m)
        if (!((pdiff[m >> 6] >> (m & 63)) & 1ULL)) return false;
    for (int m = 1; m <= D; ++m) {
        bool hit = false;
        for (int d = m; d <= 2 * D; d += m) {
            if ((pdiff[d >> 6] >> (d & 63)) & 1ULL) { hit = true; break; }
        }
        if (!hit) return false;
    }
    return true;
}

static void dfs_small_d(int k, int d, int idx, int min_v, vector<int>& cur, map<int, long long>& cnt, map<int, vector<int>>& wit) {
    if (idx == k - 1) {
        cur[k - 1] = d;
        if (full_check(cur, d)) {
            cnt[d]++;
            if (!wit.count(d) || cur < wit[d]) wit[d] = cur;
        }
        return;
    }
    int rem = (k - 1) - idx;
    for (int x = min_v; x <= d - rem; ++x) {
        cur[idx] = x;
        dfs_small_d(k, d, idx + 1, x + 1, cur, cnt, wit);
    }
}

int main() {
    for (int k = 2; k <= 8; ++k) {
        auto t0 = chrono::steady_clock::now();
        map<int, long long> count_by_D;
        map<int, vector<int>> witness_by_D;
        int max_M = 0;
        for (int kL = 1; kL < k; ++kL) {
            int kR = k - kL;
            int b = (kL * (kL + 1) / 2) * (kR * (kR + 1) / 2) - 1;
            if (b > max_M) max_M = b;
        }
        int D_ub = 2 * max_M + 1;
        for (int d = k - 1; d <= min(9, D_ub); ++d) {
            vector<int> cur(k, 0);
            dfs_small_d(k, d, 1, 1, cur, count_by_D, witness_by_D);
        }
        if (D_ub >= 10) {
            for (int kL = 2; kL <= k - 2; ++kL) {
                int kR = k - kL;
                int pair_M_ub = (kL * (kL + 1) / 2) * (kR * (kR + 1) / 2) - 1;
                int pair_D_ub = 2 * pair_M_ub + 1;
                if (pair_D_ub < 10) continue;
                vector<SideSet> Ls, Rs;
                vector<int> curL(kL, 0); curL[1] = 1;
                gen_sides(kL, pair_M_ub, 2, 3, curL, (__uint128_t)2, 0, Ls);
                for (int r1 = 2; r1 <= 5; ++r1) {
                    if (r1 > pair_M_ub - (kR - 2)) continue;
                    vector<int> curR(kR, 0); curR[1] = r1;
                    gen_sides(kR, pair_M_ub, 2, r1 + 1, curR, ((__uint128_t)1 << r1), 0, Rs);
                }
                #pragma omp parallel
                {
                    map<int, long long> loc_cnt;
                    map<int, vector<int>> loc_wit;
                    #pragma omp for schedule(dynamic, 32)
                    for (size_t i = 0; i < Ls.size(); ++i) {
                        const auto& L = Ls[i];
                        bool has_L3 = (L.elems.size() >= 3 && L.elems[2] == 3);
                        for (size_t j = 0; j < Rs.size(); ++j) {
                            const auto& R = Rs[j];
                            if (R.second_x >= 4 && !has_L3) continue;
                            if ((L.diff_lo & R.diff_lo) || (L.diff_hi & R.diff_hi)) continue;
                            int d_min = max({10, 2 * L.max_x + 1, 2 * R.max_x + 1});
                            if (d_min > pair_D_ub) continue;
                            __uint128_t cov = 0, tmp = R.psum_lo;
                            while (tmp) {
                                int sh = (uint64_t)tmp ? __builtin_ctzll((uint64_t)tmp) : (64 + __builtin_ctzll((uint64_t)(tmp >> 64)));
                                if (sh <= pair_M_ub) cov |= (L.psum_lo << sh);
                                tmp &= (tmp - 1);
                            }
                            __uint128_t inv = ~cov;
                            int first_zero = (uint64_t)inv ? __builtin_ctzll((uint64_t)inv) : (64 + __builtin_ctzll((uint64_t)(inv >> 64)));
                            int max_valid_M = min(pair_M_ub, first_zero - 1);
                            int d_max_here = min(pair_D_ub, 2 * max_valid_M + 1);
                            if (d_min > d_max_here) continue;
                            vector<int> A(k), B(k);
                            for (int idx = 0; idx < kL; ++idx) A[idx] = L.elems[idx];
                            for (int d = d_min; d <= d_max_here; ++d) {
                                for (int idx = 0; idx < kR; ++idx) A[kL + idx] = d - R.elems[kR - 1 - idx];
                                if (full_check(A, d)) {
                                    loc_cnt[d] += 2;
                                    for (int idx = 0; idx < k; ++idx) B[idx] = d - A[k - 1 - idx];
                                    const auto& best = (A < B) ? A : B;
                                    if (!loc_wit.count(d) || best < loc_wit[d]) loc_wit[d] = best;
                                }
                            }
                        }
                    }
                    #pragma omp critical
                    {
                        for (auto& kv : loc_cnt) count_by_D[kv.first] += kv.second;
                        for (auto& kv : loc_wit) if (!witness_by_D.count(kv.first) || kv.second < witness_by_D[kv.first]) witness_by_D[kv.first] = kv.second;
                    }
                }
            }
        }
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        long long tot = 0; int dmin = count_by_D.begin()->first, dmax = count_by_D.rbegin()->first;
        for (auto& kv : count_by_D) tot += kv.second;
        vector<int> holes;
        for (int d = dmin; d <= dmax; ++d) if (!count_by_D.count(d)) holes.push_back(d);
        cout << "k=" << k << " D_min=" << dmin << " D_max=" << dmax << " D_ub=" << D_ub
             << " W_stub=" << tot << " U_stub=" << (k == 2 ? tot : tot / 2)
             << " holes=[";
        for (size_t i = 0; i < holes.size(); ++i) cout << (i ? "," : "") << holes[i];
        cout << "] witness=[";
        for (size_t i = 0; i < witness_by_D[dmax].size(); ++i) cout << (i ? "," : "") << witness_by_D[dmax][i];
        cout << "] time=" << fixed << setprecision(3) << sec << "s\n";
    }
    return 0;
}
