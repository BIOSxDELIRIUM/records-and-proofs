// small_cases.cpp: every graph on n vertices with few missing edges, up to isomorphism, and the least degree of its Hamiltonian path graph.
//   c++ -O2 -std=c++17 -o small small_cases.cpp && ./small 9 9     all graphs on 9 vertices with at least 36 - 9 = 27 edges
//   ./small 11 14                                                 the same for 11 vertices and at least 41 edges (minutes)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <array>
#include <vector>
#include <string>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <chrono>
#include <utility>
using namespace std;
typedef unsigned __int128 u128;
typedef uint64_t u64;
const int MAXN = 12;
typedef array<uint16_t, MAXN> Adj;
typedef array<uint8_t, MAXN> Perm;

struct H128 {
    size_t operator()(const u128 &x) const {
        u64 a = (u64)x, b = (u64)(x >> 64);
        u64 h = a * 0x9E3779B97F4A7C15ULL;
        h ^= b + 0x632BE59BD9B4E019ULL + (h << 6) + (h >> 2);
        h ^= h >> 31;
        h *= 0xBF58476D1CE4E5B9ULL;
        h ^= h >> 29;
        return (size_t)h;
    }
};
struct HV {
    size_t operator()(const vector<int> &v) const {
        size_t h = 1469598103934665603ULL;
        for (int x : v) { h ^= (size_t)x + 0x9e3779b9; h *= 1099511628211ULL; }
        return h;
    }
};

static string s128(u128 x) {
    if (x == 0) return "0";
    string s;
    while (x) { s.push_back('0' + (int)(x % 10)); x /= 10; }
    reverse(s.begin(), s.end());
    return s;
}
static inline int ctz128(u128 x) {
    u64 lo = (u64)x;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((u64)(x >> 64));
}

struct Env {
    int n, ne;
    uint8_t eidx[MAXN][MAXN];
    vector<pair<int, int>> ends;
    uint16_t full;
    Env(int n_) : n(n_) {
        memset(eidx, 255, sizeof eidx);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                eidx[i][j] = eidx[j][i] = (uint8_t)ends.size();
                ends.push_back({i, j});
            }
        ne = (int)ends.size();
        full = (uint16_t)((1u << n) - 1);
    }
    Adj adj_of(u128 m) const {
        Adj a{};
        while (m) {
            int k = ctz128(m);
            m &= m - 1;
            int i = ends[k].first, j = ends[k].second;
            a[i] |= (uint16_t)(1u << j);
            a[j] |= (uint16_t)(1u << i);
        }
        return a;
    }
    u128 mask_of(const Adj &a) const {
        u128 m = 0;
        for (int k = 0; k < ne; k++) {
            int i = ends[k].first, j = ends[k].second;
            if ((a[i] >> j) & 1) m |= (u128)1 << k;
        }
        return m;
    }
    Adj complement(const Adj &a) const {
        Adj c{};
        for (int i = 0; i < n; i++) c[i] = (uint16_t)(~(unsigned)a[i] & full & ~(1u << i));
        return c;
    }
    void pm_rec(const Adj &a, unsigned used, u128 mask, vector<u128> &out) const {
        if (used == full) { out.push_back(mask); return; }
        int u = __builtin_ctz(~used);
        unsigned cand = a[u] & ~used & full;
        while (cand) {
            int v = __builtin_ctz(cand);
            cand &= cand - 1;
            pm_rec(a, used | (1u << u) | (1u << v), mask | ((u128)1 << eidx[u][v]), out);
        }
    }
    vector<u128> pms(const Adj &a) const {
        vector<u128> out;
        pm_rec(a, 0, 0, out);
        return out;
    }
    vector<uint8_t> edge_perm(const Perm &p) const {
        vector<uint8_t> ep(ne);
        for (int k = 0; k < ne; k++) ep[k] = eidx[p[ends[k].first]][p[ends[k].second]];
        return ep;
    }
    u128 apply(const vector<uint8_t> &ep, u128 m) const {
        u128 r = 0;
        while (m) {
            int k = ctz128(m);
            m &= m - 1;
            r |= (u128)1 << ep[k];
        }
        return r;
    }
    bool degree_ok(const Adj &a, int r) const {
        for (int v = 0; v < n; v++)
            if (__builtin_popcount(a[v]) != r) return false;
        return true;
    }
};

static int initial_cells(const Env &env, const Adj &a, array<uint8_t, MAXN> &cell) {
    int n = env.n;
    u64 key[MAXN];
    for (int v = 0; v < n; v++) {
        u64 t = 0;
        unsigned nb = a[v];
        while (nb) {
            int w = __builtin_ctz(nb);
            nb &= nb - 1;
            t += __builtin_popcount(a[w] & a[v]);
        }
        key[v] = ((u64)__builtin_popcount(a[v]) << 32) | t;
    }
    vector<u64> vals(key, key + n);
    sort(vals.begin(), vals.end());
    vals.erase(unique(vals.begin(), vals.end()), vals.end());
    for (int v = 0; v < n; v++) cell[v] = (uint8_t)(lower_bound(vals.begin(), vals.end(), key[v]) - vals.begin());
    return (int)vals.size();
}

static int refine(const Env &env, const Adj &a, array<uint8_t, MAXN> &cell, int ncells) {
    int n = env.n;
    while (true) {
        u64 sig[MAXN];
        for (int v = 0; v < n; v++) {
            u64 cnt[MAXN] = {0};
            unsigned nb = a[v];
            while (nb) {
                int w = __builtin_ctz(nb);
                nb &= nb - 1;
                cnt[cell[w]]++;
            }
            u64 s = (u64)cell[v] << 48;
            for (int c = 0; c < ncells; c++) s |= cnt[c] << (44 - 4 * c);
            sig[v] = s;
        }
        vector<u64> vals(sig, sig + n);
        sort(vals.begin(), vals.end());
        vals.erase(unique(vals.begin(), vals.end()), vals.end());
        int nn = (int)vals.size();
        for (int v = 0; v < n; v++) cell[v] = (uint8_t)(lower_bound(vals.begin(), vals.end(), sig[v]) - vals.begin());
        if (nn == ncells) return nn;
        ncells = nn;
    }
}

static u128 cert_of(const Env &env, const Adj &a, const Perm &lab) {
    int n = env.n;
    uint8_t pos[MAXN];
    for (int p = 0; p < n; p++) pos[lab[p]] = (uint8_t)p;
    u128 c = 0;
    for (int p = 0; p < n; p++) {
        int v = lab[p];
        unsigned nb = a[v];
        while (nb) {
            int w = __builtin_ctz(nb);
            nb &= nb - 1;
            int q = pos[w];
            if (p < q) c |= (u128)1 << env.eidx[p][q];
        }
    }
    return c;
}

static Perm identity_perm() {
    Perm p;
    for (int i = 0; i < MAXN; i++) p[i] = (uint8_t)i;
    return p;
}

struct Canon {
    const Env &env;
    const Adj &a;
    u128 best = 0;
    bool has_best = false;
    Perm best_lab{};
    vector<Perm> gens;
    Canon(const Env &e, const Adj &aa) : env(e), a(aa) {}
    static int findp(uint8_t *par, int x) {
        while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; }
        return x;
    }
    void orbits_fixing(const vector<uint8_t> &path, uint8_t *root) {
        int n = env.n;
        uint8_t par[MAXN];
        for (int i = 0; i < MAXN; i++) par[i] = (uint8_t)i;
        for (auto &g : gens) {
            bool fix = true;
            for (auto p : path)
                if (g[p] != p) { fix = false; break; }
            if (!fix) continue;
            for (int x = 0; x < n; x++) {
                int ra = findp(par, x), rb = findp(par, g[x]);
                if (ra != rb) {
                    if (ra < rb) par[rb] = (uint8_t)ra; else par[ra] = (uint8_t)rb;
                }
            }
        }
        for (int x = 0; x < n; x++) root[x] = (uint8_t)findp(par, x);
    }
    void go(array<uint8_t, MAXN> cell, int ncells, vector<uint8_t> &path) {
        int n = env.n;
        if (ncells == n) {
            Perm lab = identity_perm();
            for (int v = 0; v < n; v++) lab[cell[v]] = (uint8_t)v;
            u128 c = cert_of(env, a, lab);
            if (!has_best || c < best) {
                best = c; best_lab = lab; has_best = true;
            } else if (c == best) {
                Perm g = identity_perm();
                for (int p = 0; p < n; p++) g[lab[p]] = best_lab[p];
                gens.push_back(g);
            }
            return;
        }
        int cnt[MAXN] = {0};
        for (int v = 0; v < n; v++) cnt[cell[v]]++;
        int t = 0;
        while (cnt[t] <= 1) t++;
        vector<int> members;
        for (int v = 0; v < n; v++)
            if (cell[v] == t) members.push_back(v);
        vector<int> explored;
        for (int v : members) {
            if (!explored.empty()) {
                uint8_t root[MAXN];
                orbits_fixing(path, root);
                bool skip = false;
                for (int u : explored)
                    if (root[u] == root[v]) { skip = true; break; }
                if (skip) continue;
            }
            array<uint8_t, MAXN> c2 = cell;
            int tt = cell[v];
            for (int w = 0; w < n; w++)
                if (c2[w] > tt || (c2[w] == tt && w != v)) c2[w]++;
            int n2 = refine(env, a, c2, ncells + 1);
            path.push_back((uint8_t)v);
            go(c2, n2, path);
            path.pop_back();
            explored.push_back(v);
        }
    }
};

static pair<u128, vector<Perm>> canon(const Env &env, const Adj &a) {
    array<uint8_t, MAXN> cell{};
    int nc0 = initial_cells(env, a, cell);
    int nc = refine(env, a, cell, nc0);
    Canon s(env, a);
    vector<uint8_t> path;
    s.go(cell, nc, path);
    return {s.best, s.gens};
}


// ---------------- Hendry brute force ----------------
// delta(H(G)) for G given by adjacency; hp[u] = set of v with a Hamiltonian u-v path
static int min_hp_deg(int n, const Adj &a, int *hpdeg) {
    static vector<uint16_t> dp;
    dp.assign((size_t)1 << n, 0);
    unsigned full = (1u << n) - 1;
    int best = 1 << 30;
    for (int u = 0; u < n; u++) {
        std::fill(dp.begin(), dp.end(), 0);
        dp[1u << u] = (uint16_t)(1u << u);
        for (unsigned S = 1; S <= full; S++) {
            uint16_t ends = dp[S];
            if (!ends || !((S >> u) & 1)) continue;
            unsigned rest = full & ~S;
            while (rest) {
                int w = __builtin_ctz(rest);
                rest &= rest - 1;
                if (a[w] & ends) dp[S | (1u << w)] |= (uint16_t)(1u << w);
            }
        }
        int d = __builtin_popcount(dp[full] & ~(1u << u));
        if (hpdeg) hpdeg[u] = d;
        best = std::min(best, d);
    }
    return best;
}

int main(int argc, char **argv) {
    int n = atoi(argv[1]);
    int maxce = argc > 2 ? atoi(argv[2]) : n * (n - 1) / 2;   // max complement edges
    Env env(n);
    int tot = n * (n - 1) / 2;
    // best[s] = max edges of G with delta(H(G)) = s among enumerated graphs
    vector<int> best(n, -1);
    vector<long long> cnt_at(n, 0);
    unordered_set<u128, H128> cur, nxt;
    cur.insert(0);  // complement graph with 0 edges -> G = K_n
    long long graphs = 0;
    for (int ce = 0; ce <= maxce; ce++) {
        for (u128 hc : cur) {
            Adj h = env.adj_of(hc);
            Adj g = env.complement(h);
            int d = min_hp_deg(n, g, nullptr);
            int eg = tot - ce;
            graphs++;
            if (d < n && eg > best[d]) best[d] = eg;
            if (d < n && eg == best[d]) cnt_at[d]++;  // rough
        }
        if (ce == maxce) break;
        nxt.clear();
        for (u128 hc : cur) {
            Adj h = env.adj_of(hc);
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++)
                    if (!((h[i] >> j) & 1)) {
                        Adj h2 = h;
                        h2[i] |= (uint16_t)(1u << j);
                        h2[j] |= (uint16_t)(1u << i);
                        nxt.insert(canon(env, h2).first);
                    }
        }
        printf("complement edges %d: %zu graphs\n", ce + 1, nxt.size());
        fflush(stdout);
        std::swap(cur, nxt);
    }
    printf("n=%d, enumerated all graphs with >= %d edges (%lld iso classes)\n", n, tot - maxce, graphs);
    for (int s = 0; s < n; s++) {
        auto C2 = [](int x) { return x * (x - 1) / 2; };
        int f1 = 2 * C2(s) + C2(n - s) + 2, f2 = C2(s) + 2 * C2(n - s) + s;
        printf("s=%2d  max edges found = %3d   F1=%3d F2=%3d  %s\n", s, best[s], f1, f2,
               best[s] >= tot - maxce ? "(exact: within enumerated range)" : "(below enumerated range: only lower bound)");
    }
    return 0;
}
