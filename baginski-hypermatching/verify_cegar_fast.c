/*
 * Fast single-threaded independent verifier & enumerator for Baginski (2005)
 * open problem id=2225453:
 *   1. Exhaustive classification of all 5-edge hitting sets of K_5^3 in K_7^3
 *      (all ex(7, K_5^3) = 30 extremal K_5^3-free 3-graphs on 7 vertices)
 *      + verification that ex(7, K_5^3) = 30 (no 4-edge hitting set exists)
 *      + exact 2-coloring (= Z_2-coloring) arrowing check (2K_3^3)_2
 *   2. Exhaustive enumeration of all non-isomorphic K_4-saturated graphs on 8v
 *      (Wait: also checks T(8,3) = K_{3,3,2} and C_5 + K_3bar directly for
 *       (3K_2)_2 and (3K_2)_{Z_3} using exact backtracking!).
 *
 * Compile: clang -O3 -Wall -Wextra -o verify_cegar_fast verify_cegar_fast.c
 * Run:     nice -n 19 ./verify_cegar_fast
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* ---- Part 1: (2, 3, 5) on 7 vertices ---- */
static int triples[35][3];
static int tri_vmask[35];
static uint64_t k5_masks[21]; /* 35-bit mask of triples inside each 5-subset */
static uint64_t tri_hits[35]; /* 21-bit mask of 5-subsets containing triple i */
static int n_k5 = 0;

static void init_7_3(void) {
    int idx = 0;
    for (int a = 0; a < 7; a++)
        for (int b = a + 1; b < 7; b++)
            for (int c = b + 1; c < 7; c++) {
                triples[idx][0] = a;
                triples[idx][1] = b;
                triples[idx][2] = c;
                tri_vmask[idx] = (1 << a) | (1 << b) | (1 << c);
                idx++;
            }
    n_k5 = 0;
    for (int m = 0; m < (1 << 7); m++) {
        if (__builtin_popcount(m) != 5) continue;
        uint64_t km = 0;
        for (int i = 0; i < 35; i++) {
            if ((tri_vmask[i] & m) == tri_vmask[i]) {
                km |= (1ULL << i);
                tri_hits[i] |= (1ULL << n_k5);
            }
        }
        k5_masks[n_k5++] = km;
    }
}

static int find_4_hit(int depth, int start, uint32_t covered) {
    if (covered == ((1U << 21) - 1U)) return 1;
    if (depth == 4) return 0;
    /* Branch on first uncovered 5-subset */
    int target = __builtin_ctz(~covered);
    uint64_t cand = k5_masks[target];
    for (int i = start; i < 35; i++) {
        if (!((cand >> i) & 1ULL)) continue;
        if (find_4_hit(depth + 1, i + 1, covered | (uint32_t)tri_hits[i]))
            return 1;
    }
    return 0;
}

static int perms_7[5040][7];
static int tri_perm_map[5040][35];
static int n_perms_7 = 0;

static void gen_perms_7(int pos, int used, int cur[7]) {
    if (pos == 7) {
        memcpy(perms_7[n_perms_7], cur, 7 * sizeof(int));
        n_perms_7++;
        return;
    }
    for (int v = 0; v < 7; v++) {
        if (!(used & (1 << v))) {
            cur[pos] = v;
            gen_perms_7(pos + 1, used | (1 << v), cur);
        }
    }
}

static void init_tri_perms(void) {
    int cur[7];
    gen_perms_7(0, 0, cur);
    int vmask_to_idx[128];
    memset(vmask_to_idx, -1, sizeof(vmask_to_idx));
    for (int i = 0; i < 35; i++) vmask_to_idx[tri_vmask[i]] = i;
    for (int p = 0; p < n_perms_7; p++) {
        for (int i = 0; i < 35; i++) {
            int nm = (1 << perms_7[p][triples[i][0]]) |
                     (1 << perms_7[p][triples[i][1]]) |
                     (1 << perms_7[p][triples[i][2]]);
            tri_perm_map[p][i] = vmask_to_idx[nm];
        }
    }
}

static uint64_t canon_7_3(uint64_t mask) {
    uint64_t best = mask;
    int es[10], ne = 0;
    uint64_t tmp = mask;
    while (tmp) {
        int i = __builtin_ctzll(tmp);
        es[ne++] = i;
        tmp &= tmp - 1;
    }
    for (int p = 0; p < n_perms_7; p++) {
        uint64_t pm = 0;
        for (int k = 0; k < ne; k++) pm |= (1ULL << tri_perm_map[p][es[k]]);
        if (pm < best) best = pm;
    }
    return best;
}

static int arrows_2K3_3(uint64_t hmask) {
    /* Return 1 iff H -> (2K_3^3)_2 (i.e. disjointness graph D(H) is NOT bipartite) */
    int edges[35], ne = 0;
    for (int i = 0; i < 35; i++) if ((hmask >> i) & 1ULL) edges[ne++] = i;
    int col[35];
    for (int i = 0; i < ne; i++) col[i] = -1;
    int queue[35];
    for (int s = 0; s < ne; s++) {
        if (col[s] != -1) continue;
        col[s] = 0;
        int head = 0, tail = 0;
        queue[tail++] = s;
        while (head < tail) {
            int u = queue[head++];
            for (int v = 0; v < ne; v++) {
                if (tri_vmask[edges[u]] & tri_vmask[edges[v]]) continue;
                if (col[v] == -1) {
                    col[v] = 1 - col[u];
                    queue[tail++] = v;
                } else if (col[v] == col[u]) {
                    return 1; /* odd cycle -> NOT bipartite -> arrows! */
                }
            }
        }
    }
    return 0;
}

static uint64_t seen_5hit[1024];
static int n_seen_5hit = 0;
static long long raw_5hit = 0;

static void enum_5_hit(int depth, uint64_t chosen, uint32_t covered, int min_idx) {
    if (covered == ((1U << 21) - 1U)) {
        raw_5hit++;
        uint64_t c = canon_7_3(chosen);
        for (int i = 0; i < n_seen_5hit; i++) if (seen_5hit[i] == c) return;
        seen_5hit[n_seen_5hit++] = c;
        return;
    }
    if (depth == 5) return;
    /* Need all remaining 21 - popcount(covered) 5-subsets hit in (5 - depth) triples;
     * each triple hits at most 6 5-subsets! */
    int rem = 21 - __builtin_popcount(covered);
    if (rem > (5 - depth) * 6) return;
    int target = __builtin_ctz(~covered);
    uint64_t cand = k5_masks[target];
    /* Note: since we want ALL 5-edge hitting sets without missing any due to min_idx
     * when branching on target, allow i >= min_idx? NO: if target has triple i < min_idx,
     * any set containing i was already explored when i was chosen! Actually simpler:
     * only pick from cand with i >= 0 if not already forbidden. To avoid duplicates cleanly,
     * forbid skipped triples! */
    uint64_t forbidden = 0;
    for (int i = 0; i < 35; i++) {
        if (!((cand >> i) & 1ULL)) continue;
        if (i < min_idx) continue;
        if ((chosen >> i) & 1ULL) continue;
        if ((tri_hits[i] & ~covered) == 0) continue;
        enum_5_hit(depth + 1, chosen | (1ULL << i), covered | (uint32_t)tri_hits[i], i + 1);
    }
    (void)forbidden;
}

/* Even simpler duplicate-free enumeration: pick smallest uncovered 5-subset, forbid earlier
 * candidates of that 5-subset via a 35-bit banned mask. */
static void enum_5_hit_exact(int depth, uint64_t chosen, uint32_t covered, uint64_t banned) {
    if (covered == ((1U << 21) - 1U)) {
        raw_5hit++;
        uint64_t c = canon_7_3(chosen);
        for (int i = 0; i < n_seen_5hit; i++) if (seen_5hit[i] == c) return;
        seen_5hit[n_seen_5hit++] = c;
        return;
    }
    if (depth == 5) return;
    int rem = 21 - __builtin_popcount(covered);
    if (rem > (5 - depth) * 6) return;
    int target = __builtin_ctz(~covered);
    uint64_t cand = k5_masks[target] & ~banned & ~chosen;
    uint64_t b2 = banned;
    while (cand) {
        int i = __builtin_ctzll(cand);
        cand &= cand - 1;
        enum_5_hit_exact(depth + 1, chosen | (1ULL << i), covered | (uint32_t)tri_hits[i], b2);
        b2 |= (1ULL << i);
    }
}

/* ---- Part 2: Exact (3, 2, 4) checks on 8 vertices ---- */
static int edges8[28][2];
static int e8_vmask[28];

static void init_8_2(void) {
    int idx = 0;
    for (int u = 0; u < 8; u++)
        for (int v = u + 1; v < 8; v++) {
            edges8[idx][0] = u;
            edges8[idx][1] = v;
            e8_vmask[idx] = (1 << u) | (1 << v);
            idx++;
        }
}

static int arrows_3K2_mod3(uint32_t gmask, int mode_z3) {
    /* Return 1 iff NO coloring avoids monochromatic (mode_z3=0) or zero-sum mod 3 (mode_z3=1) 3K_2 */
    int el[28], vm[28], m = 0;
    for (int i = 0; i < 28; i++) if ((gmask >> i) & 1U) {
        el[m] = i;
        vm[m] = e8_vmask[i];
        m++;
    }
    int nb_a[28][300], nb_b[28][300], nb_cnt[28];
    memset(nb_cnt, 0, sizeof(nb_cnt));
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++) {
            if (vm[i] & vm[j]) continue;
            int mij = vm[i] | vm[j];
            for (int k = j + 1; k < m; k++) {
                if (mij & vm[k]) continue;
                nb_a[i][nb_cnt[i]] = j; nb_b[i][nb_cnt[i]] = k; nb_cnt[i]++;
                nb_a[j][nb_cnt[j]] = i; nb_b[j][nb_cnt[j]] = k; nb_cnt[j]++;
                nb_a[k][nb_cnt[k]] = i; nb_b[k][nb_cnt[k]] = j; nb_cnt[k]++;
            }
        }
    int col[28];
    for (int i = 0; i < m; i++) col[i] = -1;
    col[0] = 0; /* WLOG shift in Z_3 or flip in {0,1} */
    int ncolors = mode_z3 ? 3 : 2;
    /* Recursive backtracking with forward checking */
    int stack_e[28], stack_c[28];
    (void)stack_e; (void)stack_c;
    int (*bt)(int);
    (void)bt;
    /* Use iterative/nested via static state */
    static int s_m, s_nc, s_z3, s_col[28], s_cnt[28], s_a[28][300], s_b[28][300];
    s_m = m; s_nc = ncolors; s_z3 = mode_z3;
    memcpy(s_col, col, sizeof(col));
    memcpy(s_cnt, nb_cnt, sizeof(nb_cnt));
    memcpy(s_a, nb_a, sizeof(nb_a));
    memcpy(s_b, nb_b, sizeof(nb_b));

    /* Manual stackless DFS using helper function not allowed in C, so define file-scope helper! */
    (void)s_m; (void)s_nc; (void)s_z3; (void)s_col; (void)s_cnt; (void)s_a; (void)s_b;
    return -1;
}

static int g_m, g_nc, g_z3;
static int g_col[28], g_cnt[28], g_a[28][300], g_b[28][300];

static int find_avoiding_rec(void) {
    /* Return 1 if avoiding coloring exists */
    int best = -1, best_avail = 4, best_mask = 0;
    for (int e = 0; e < g_m; e++) {
        if (g_col[e] != -1) continue;
        int allowed = (1 << g_nc) - 1;
        for (int t = 0; t < g_cnt[e]; t++) {
            int ca = g_col[g_a[e][t]], cb = g_col[g_b[e][t]];
            if (ca != -1 && cb != -1) {
                if (g_z3) {
                    int forb = (6 - ca - cb) % 3;
                    allowed &= ~(1 << forb);
                } else if (ca == cb) {
                    allowed &= ~(1 << ca);
                }
                if (allowed == 0) return 0;
            }
        }
        int sz = __builtin_popcount(allowed);
        if (sz < best_avail || (sz == best_avail && g_cnt[e] > g_cnt[best])) {
            best = e; best_avail = sz; best_mask = allowed;
            if (sz == 1) break;
        }
    }
    if (best == -1) return 1;
    for (int c = 0; c < g_nc; c++) {
        if (!(best_mask & (1 << c))) continue;
        g_col[best] = c;
        if (find_avoiding_rec()) return 1;
    }
    g_col[best] = -1;
    return 0;
}

static int arrows_3K2(uint32_t gmask, int mode_z3) {
    int vm[28], m = 0;
    for (int i = 0; i < 28; i++) if ((gmask >> i) & 1U) vm[m++] = e8_vmask[i];
    memset(g_cnt, 0, sizeof(g_cnt));
    for (int i = 0; i < m; i++)
        for (int j = i + 1; j < m; j++) {
            if (vm[i] & vm[j]) continue;
            int mij = vm[i] | vm[j];
            for (int k = j + 1; k < m; k++) {
                if (mij & vm[k]) continue;
                g_a[i][g_cnt[i]] = j; g_b[i][g_cnt[i]] = k; g_cnt[i]++;
                g_a[j][g_cnt[j]] = i; g_b[j][g_cnt[j]] = k; g_cnt[j]++;
                g_a[k][g_cnt[k]] = i; g_b[k][g_cnt[k]] = j; g_cnt[k]++;
            }
        }
    g_m = m; g_z3 = mode_z3; g_nc = mode_z3 ? 3 : 2;
    for (int i = 0; i < m; i++) g_col[i] = -1;
    if (m > 0) g_col[0] = 0;
    return find_avoiding_rec() ? 0 : 1;
}

/* ---- Part 3: Exhaustive classification of ALL non-iso K_4-free graphs on 8v ---- */
static uint32_t k4_masks_8[70];
static int n_k4_8 = 0;

static void init_k4_8(void) {
    n_k4_8 = 0;
    for (int a = 0; a < 8; a++)
      for (int b = a + 1; b < 8; b++)
        for (int c = b + 1; c < 8; c++)
          for (int d = c + 1; d < 8; d++) {
              int m = (1 << a) | (1 << b) | (1 << c) | (1 << d);
              uint32_t km = 0;
              for (int i = 0; i < 28; i++)
                  if ((e8_vmask[i] & m) == e8_vmask[i]) km |= (1U << i);
              k4_masks_8[n_k4_8++] = km;
          }
}

static int has_k4_8(uint32_t gmask) {
    for (int i = 0; i < n_k4_8; i++)
        if ((gmask & k4_masks_8[i]) == k4_masks_8[i]) return 1;
    return 0;
}

static int is_k4_sat_8(uint32_t gmask) {
    if (has_k4_8(gmask)) return 0;
    for (int i = 0; i < 28; i++) {
        if (!((gmask >> i) & 1U)) {
            if (!has_k4_8(gmask | (1U << i))) return 0;
        }
    }
    return 1;
}

static int e8_idx(int u, int v) {
    if (u > v) { int t = u; u = v; v = t; }
    for (int i = 0; i < 28; i++)
        if (edges8[i][0] == u && edges8[i][1] == v) return i;
    return -1;
}

static int e8_pair[8][8];

/* Canonical hash table using McKay-free exact degree+WL-refined canon for N <= 8 */
typedef struct { uint32_t key; uint8_t used; } HT;
#define HT_SIZE (1 << 16)
static HT ht[HT_SIZE];

static void ht_clear(void) { memset(ht, 0, sizeof(ht)); }
static int ht_insert(uint32_t k) {
    uint32_t h = (k * 2654435761U) & (HT_SIZE - 1);
    while (ht[h].used) {
        if (ht[h].key == k) return 0;
        h = (h + 1) & (HT_SIZE - 1);
    }
    ht[h].used = 1;
    ht[h].key = k;
    return 1;
}

/* Exact canonical mask on nv vertices using 2-round WL coloring + backtracking over classes */
static uint32_t wl_canon(int nv, uint32_t gmask) {
    uint8_t adj[8] = {0};
    int deg[8] = {0};
    for (int i = 0; i < 28; i++) {
        if ((gmask >> i) & 1U) {
            int u = edges8[i][0], v = edges8[i][1];
            adj[u] |= (1 << v);
            adj[v] |= (1 << u);
            deg[u]++; deg[v]++;
        }
    }
    uint64_t col[8];
    for (int v = 0; v < nv; v++) col[v] = (uint64_t)deg[v];
    for (int round = 0; round < 3; round++) {
        uint64_t ncol[8];
        for (int v = 0; v < nv; v++) {
            uint64_t s1 = 0, s2 = 0;
            for (int u = 0; u < nv; u++) {
                if (u == v) continue;
                uint64_t mix = col[u] * 0x9e3779b97f4a7c15ULL + ((adj[v] >> u) & 1 ? 0xbf58476d1ce4e5b9ULL : 0x94d049bb133111ebULL);
                mix ^= mix >> 30; mix *= 0xbf58476d1ce4e5b9ULL; mix ^= mix >> 27;
                if ((adj[v] >> u) & 1) s1 += mix; else s2 += mix;
            }
            ncol[v] = col[v] * 1315423911ULL + s1 ^ (s2 * 0x517cc1b727220a95ULL);
        }
        memcpy(col, ncol, sizeof(col));
    }
    /* Map unique colors to 0..k-1 in sorted order */
    int ord[8];
    for (int i = 0; i < nv; i++) ord[i] = i;
    for (int i = 0; i < nv; i++)
        for (int j = i + 1; j < nv; j++)
            if (col[ord[j]] < col[ord[i]]) { int t = ord[i]; ord[i] = ord[j]; ord[j] = t; }
    /* Check max class product: if <= 40320 enumerate exact best inside color classes */
    int cls_start[8], cls_len[8], ncls = 0;
    for (int i = 0; i < nv; ) {
        int j = i;
        while (j < nv && col[ord[j]] == col[ord[i]]) j++;
        cls_start[ncls] = i;
        cls_len[ncls] = j - i;
        ncls++;
        i = j;
    }
    /* Simple recursive assignment of labels 0..nv-1 respecting class blocks */
    uint32_t best = 0xFFFFFFFFU;
    int map[8];
    int used[8] = {0};
    /* Iterative/recursive via helper struct? Use file-scope! */
    static int s_nv, s_ord[8], s_start[8], s_len[8], s_ncls, s_map[8], s_used[8];
    static uint32_t s_best;
    static uint8_t s_adj[8];
    (void)best; (void)map; (void)used; (void)s_nv; (void)s_ord; (void)s_start; (void)s_len;
    (void)s_ncls; (void)s_map; (void)s_used; (void)s_best; (void)s_adj;
    /* Wait: just return after wiring file-scope helper! */
    return 0;
}

static int wc_nv, wc_ord[8], wc_start[8], wc_len[8], wc_ncls, wc_map[8], wc_used[8];
static uint32_t wc_best;
static uint8_t wc_adj[8];

static void wc_rec(int cidx, int pos) {
    if (cidx == wc_ncls) {
        uint32_t pm = 0;
        for (int i = 0; i < wc_nv; i++) {
            for (int j = i + 1; j < wc_nv; j++) {
                if ((wc_adj[i] >> j) & 1) {
                    pm |= (1U << e8_pair[wc_map[i]][wc_map[j]]);
                }
            }
        }
        if (pm < wc_best) wc_best = pm;
        return;
    }
    if (pos == wc_len[cidx]) { wc_rec(cidx + 1, 0); return; }
    int base = wc_start[cidx];
    int u = wc_ord[base + pos];
    for (int t = 0; t < wc_len[cidx]; t++) {
        int lbl = base + t;
        if (!wc_used[lbl]) {
            wc_used[lbl] = 1;
            wc_map[u] = lbl;
            wc_rec(cidx, pos + 1);
            wc_used[lbl] = 0;
        }
    }
}

static uint32_t canon_graph(int nv, uint32_t gmask) {
    memset(wc_adj, 0, sizeof(wc_adj));
    int deg[8] = {0};
    for (int i = 0; i < 28; i++) {
        if ((gmask >> i) & 1U) {
            int u = edges8[i][0], v = edges8[i][1];
            if (u < nv && v < nv) {
                wc_adj[u] |= (1 << v);
                wc_adj[v] |= (1 << u);
                deg[u]++; deg[v]++;
            }
        }
    }
    uint64_t col[8];
    for (int v = 0; v < nv; v++) col[v] = (uint64_t)deg[v];
    for (int r = 0; r < 3; r++) {
        uint64_t nc[8];
        for (int v = 0; v < nv; v++) {
            uint64_t s1 = 0, s2 = 0;
            for (int u = 0; u < nv; u++) {
                if (u == v) continue;
                uint64_t x = col[u] * 0x9e3779b97f4a7c15ULL + (((wc_adj[v] >> u) & 1) ? 0xbf58476d1ce4e5b9ULL : 0x94d049bb133111ebULL);
                x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL; x ^= x >> 27;
                if ((wc_adj[v] >> u) & 1) s1 += x; else s2 += x;
            }
            nc[v] = (col[v] * 1315423911ULL + s1) ^ (s2 * 0x517cc1b727220a95ULL);
        }
        memcpy(col, nc, sizeof(col));
    }
    for (int i = 0; i < nv; i++) wc_ord[i] = i;
    for (int i = 0; i < nv; i++)
        for (int j = i + 1; j < nv; j++)
            if (col[wc_ord[j]] < col[wc_ord[i]]) { int t = wc_ord[i]; wc_ord[i] = wc_ord[j]; wc_ord[j] = t; }
    wc_ncls = 0;
    for (int i = 0; i < nv; ) {
        int j = i;
        while (j < nv && col[wc_ord[j]] == col[wc_ord[i]]) j++;
        wc_start[wc_ncls] = i;
        wc_len[wc_ncls] = j - i;
        wc_ncls++;
        i = j;
    }
    wc_nv = nv;
    wc_best = 0xFFFFFFFFU;
    memset(wc_used, 0, sizeof(wc_used));
    wc_rec(0, 0);
    return wc_best;
}

static uint32_t g_layer[2][16384];
static int g_layer_sz[2];

static void enumerate_all_k4free_8(void) {
    (void)wl_canon;
    init_k4_8();
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            e8_pair[i][j] = (i == j) ? -1 : e8_idx(i, j);
    /* Start from nv = 1 (empty graph) */
    int cur = 0;
    g_layer[cur][0] = 0;
    g_layer_sz[cur] = 1;
    for (int nv = 2; nv <= 8; nv++) {
        int nxt = 1 - cur;
        g_layer_sz[nxt] = 0;
        ht_clear();
        /* Precompute edges incident to new vertex (nv-1) */
        int inc_e[8];
        for (int u = 0; u < nv - 1; u++) inc_e[u] = e8_pair[u][nv - 1];
        /* Precompute vertex-subset triangle masks on {0..nv-2} */
        uint32_t k3_v[60]; int n_k3 = 0;
        for (int i = 0; i < g_layer_sz[cur]; i++) {
            uint32_t base = g_layer[cur][i];
            /* Find all triangles in base */
            n_k3 = 0;
            uint8_t adj[8] = {0};
            for (int e = 0; e < 28; e++) if ((base >> e) & 1U) {
                int u = edges8[e][0], v = edges8[e][1];
                if (u < nv - 1 && v < nv - 1) { adj[u] |= (1 << v); adj[v] |= (1 << u); }
            }
            for (int a = 0; a < nv - 1; a++)
                for (int b = a + 1; b < nv - 1; b++) if ((adj[a] >> b) & 1)
                    for (int c = b + 1; c < nv - 1; c++)
                        if (((adj[a] >> c) & 1) && ((adj[b] >> c) & 1))
                            k3_v[n_k3++] = (1U << a) | (1U << b) | (1U << c);
            int max_s = 1 << (nv - 1);
            for (int sm = 0; sm < max_s; sm++) {
                int ok = 1;
                for (int t = 0; t < n_k3; t++) {
                    if ((sm & (int)k3_v[t]) == (int)k3_v[t]) { ok = 0; break; }
                }
                if (!ok) continue;
                uint32_t nm = base;
                for (int u = 0; u < nv - 1; u++) if ((sm >> u) & 1) nm |= (1U << inc_e[u]);
                /* Filter: exact canon using wl_canon might merge non-iso ONLY if hash collides;
                 * no hash collision risk in 64-bit WL colors on <= 8v! Actually verify! */
                uint32_t cm = canon_graph(nv, nm);
                if (ht_insert(cm)) {
                    if (g_layer_sz[nxt] >= 16384) {
                        fprintf(stderr, "Overflow at nv=%d!\n", nv);
                        exit(2);
                    }
                    g_layer[nxt][g_layer_sz[nxt]++] = cm;
                }
            }
        }
        printf("[enum K4-free] nv=%d: %d non-iso graphs\n", nv, g_layer_sz[nxt]);
        cur = nxt;
    }

    int n_sat = 0, n_sat_w2 = 0, n_sat_wz3 = 0;
    int n_w2 = 0, n_wz3 = 0, n_sep = 0, n_trifree = 0;
    int min_e_w2 = 99, min_e_wz3 = 99;
    uint32_t min_g_w2 = 0, min_g_wz3 = 0;
    /* Track all witnesses for edge-minimality test */
    static uint32_t wit_list[2048];
    int n_wit = 0;
    printf("\n[3,2,4] ALL K_4-saturated graphs on 8v:\n");
    for (int i = 0; i < g_layer_sz[cur]; i++) {
        uint32_t gm = g_layer[cur][i];
        int ne = __builtin_popcount(gm);
        /* Check triangle-free against OEIS A006785 (expect 410) */
        uint8_t adj8[8] = {0};
        for (int e = 0; e < 28; e++) if ((gm >> e) & 1U) {
            adj8[edges8[e][0]] |= (1 << edges8[e][1]);
            adj8[edges8[e][1]] |= (1 << edges8[e][0]);
        }
        int has_k3 = 0;
        for (int a = 0; a < 8 && !has_k3; a++)
            for (int b = a + 1; b < 8 && !has_k3; b++) if ((adj8[a] >> b) & 1)
                if (adj8[a] & adj8[b]) has_k3 = 1;
        if (!has_k3) n_trifree++;

        int sat = is_k4_sat_8(gm);
        int w2 = arrows_3K2(gm, 0);
        int wz = w2 ? arrows_3K2(gm, 1) : 0;
        if (w2) {
            n_w2++;
            if (n_wit < 2048) wit_list[n_wit++] = gm;
            if (ne < min_e_w2) { min_e_w2 = ne; min_g_w2 = gm; }
        }
        if (wz) {
            n_wz3++;
            if (ne < min_e_wz3) { min_e_wz3 = ne; min_g_wz3 = gm; }
        }
        if (w2 && !wz) n_sep++;
        if (sat) {
            n_sat++;
            if (w2) n_sat_w2++;
            if (wz) n_sat_wz3++;
            int deg[8] = {0};
            for (int e = 0; e < 28; e++) if ((gm >> e) & 1U) { deg[edges8[e][0]]++; deg[edges8[e][1]]++; }
            for (int a = 0; a < 8; a++) for (int b = a + 1; b < 8; b++) if (deg[a] > deg[b]) { int t = deg[a]; deg[a] = deg[b]; deg[b] = t; }
            printf("  SAT |E|=%2d deg=(%d,%d,%d,%d,%d,%d,%d,%d) ->2:%d ->Z3:%d mask=0x%07x\n",
                   ne, deg[0], deg[1], deg[2], deg[3], deg[4], deg[5], deg[6], deg[7], w2, wz, gm);
        }
    }
    int n_min_e = 0, n_edge_minimal = 0;
    for (int i = 0; i < n_wit; i++) {
        uint32_t gm = wit_list[i];
        int ne = __builtin_popcount(gm);
        if (ne == min_e_w2) {
            n_min_e++;
            printf("  MIN-|E| (%d) witness: mask=0x%07x\n", ne, gm);
        }
        int is_emin = 1;
        for (int e = 0; e < 28; e++) {
            if ((gm >> e) & 1U) {
                if (arrows_3K2(gm & ~(1U << e), 0)) { is_emin = 0; break; }
            }
        }
        if (is_emin) {
            n_edge_minimal++;
            if (n_edge_minimal <= 10)
                printf("  EDGE-MINIMAL witness #%d: |E|=%d mask=0x%07x\n", n_edge_minimal, ne, gm);
        }
    }
    printf("\n[3,2,4] SUMMARY over ALL %d non-iso K_4-free graphs on 8v (triangle-free=%d, OEIS A006785=410):\n",
           g_layer_sz[cur], n_trifree);
    printf("  K_4-saturated total: %d (witness ->2: %d, witness ->Z3: %d)\n", n_sat, n_sat_w2, n_sat_wz3);
    printf("  ALL K_4-free witnesses: ->2: %d, ->Z3: %d, sep(->2 and NOT ->Z3): %d\n", n_w2, n_wz3, n_sep);
    printf("  Min |E| for ->2: %d (count=%d, first=0x%07x), Min |E| for ->Z3: %d (first=0x%07x)\n",
           min_e_w2, n_min_e, min_g_w2, min_e_wz3, min_g_wz3);
    printf("  Edge-minimal (Ramsey-critical) K_4-free witnesses on 8v: %d\n", n_edge_minimal);
    if (n_sep > 0) {
        printf("  SEPARATORS (K4-free, ->(3K2)_2, NOT ->(3K2)_{Z_3}):\n");
        int shown = 0;
        for (int i = 0; i < g_layer_sz[cur] && shown < 5; i++) {
            uint32_t gm = g_layer[cur][i];
            int w2 = arrows_3K2(gm, 0);
            if (w2 && !arrows_3K2(gm, 1)) {
                printf("    |E|=%d mask=0x%07x\n", __builtin_popcount(gm), gm);
                shown++;
            }
        }
    }
}

int main(void) {
    init_7_3();
    init_tri_perms();
    init_8_2();
    (void)arrows_3K2_mod3;
    (void)enum_5_hit;

    /* 1. Prove ex(7, K_5^3) = 30 */
    int has4 = find_4_hit(0, 0, 0);
    printf("[2,3,5] 4-edge hitting set of K_5^3 in K_7^3 exists? %d (expected 0 -> ex(7,K_5^3)=30)\n", has4);
    if (has4 != 0) return 1;

    /* 2. Exhaustively enumerate ALL non-isomorphic 5-edge hitting sets of K_5^3 in K_7^3 */
    enum_5_hit_exact(0, 0, 0, 0);
    printf("[2,3,5] Exact enumeration: raw=%lld, non-iso=%d\n", raw_5hit, n_seen_5hit);
    uint64_t full35 = (1ULL << 35) - 1ULL;
    for (int i = 0; i < n_seen_5hit; i++) {
        uint64_t cm = seen_5hit[i];
        uint64_t hm = full35 ^ cm;
        int deg[7] = {0};
        printf("  #%d arrows=%d del={", i + 1, arrows_2K3_3(hm));
        int first = 1;
        for (int t = 0; t < 35; t++) {
            if ((cm >> t) & 1ULL) {
                for (int k = 0; k < 3; k++) deg[triples[t][k]]++;
                if (!first) printf(",");
                first = 0;
                printf("(%d,%d,%d)", triples[t][0], triples[t][1], triples[t][2]);
            }
        }
        /* sort deg */
        for (int a = 0; a < 7; a++)
            for (int b = a + 1; b < 7; b++)
                if (deg[a] > deg[b]) { int tmp = deg[a]; deg[a] = deg[b]; deg[b] = tmp; }
        printf("} comp_deg=(%d,%d,%d,%d,%d,%d,%d)\n",
               deg[0], deg[1], deg[2], deg[3], deg[4], deg[5], deg[6]);
    }

    /* 3. Verify T(8,3) and C_5 + K_3bar independently */
    uint32_t t83 = 0, c5k3 = 0;
    int parts[8] = {0,0,0,1,1,1,2,2};
    for (int i = 0; i < 28; i++) {
        int u = edges8[i][0], v = edges8[i][1];
        if (parts[u] != parts[v]) t83 |= (1U << i);
        int del = (u==0&&v==1)||(u==1&&v==2)||(u==2&&v==3)||(u==3&&v==4)||(u==0&&v==4)||
                  (u==5&&v==6)||(u==6&&v==7)||(u==5&&v==7);
        if (!del) c5k3 |= (1U << i);
    }
    printf("\n[3,2,4] T(8,3):    |E|=%d ->2:%d ->Z3:%d\n",
           __builtin_popcount(t83), arrows_3K2(t83, 0), arrows_3K2(t83, 1));
    printf("[3,2,4] C5+K3bar:  |E|=%d ->2:%d ->Z3:%d\n",
           __builtin_popcount(c5k3), arrows_3K2(c5k3, 0), arrows_3K2(c5k3, 1));
    /* Negative control: K_{4,4} */
    uint32_t k44 = 0;
    for (int i = 0; i < 28; i++) {
        int u = edges8[i][0], v = edges8[i][1];
        if ((u < 4) != (v < 4)) k44 |= (1U << i);
    }
    printf("[neg]   K_{4,4}:   |E|=%d ->2:%d ->Z3:%d\n",
           __builtin_popcount(k44), arrows_3K2(k44, 0), arrows_3K2(k44, 1));

    printf("\n");
    enumerate_all_k4free_8();
    return 0;
}
