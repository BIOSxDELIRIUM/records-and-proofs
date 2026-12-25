// of_verify.cpp -- C++ port of of_verify.rs (same algorithm, written by the skeptic, no shared code
// with the package under review).  Forward DP over iso classes for N_lab, per-graph Burnside with
// backtracking-enumerated Aut(G) and exact-cover Fix_G(sigma), K_n by cycle types.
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

static bool is_aut(const Env &env, const Adj &a, const Perm &p) {
    int n = env.n;
    unsigned seen = 0;
    for (int v = 0; v < n; v++) {
        if (p[v] >= n) return false;
        seen |= 1u << p[v];
    }
    if (seen != env.full) return false;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (((a[i] >> j) & 1) != ((a[p[i]] >> p[j]) & 1)) return false;
    return true;
}

struct BT {
    const Env &env;
    const Adj &a;
    array<uint8_t, MAXN> cell;
    vector<int> order;
    Perm img;
    vector<Perm> out;
    BT(const Env &e, const Adj &aa) : env(e), a(aa) {}
    void rec(int k, unsigned used) {
        int n = env.n;
        if (k == n) {
            Perm p = identity_perm();
            for (int v = 0; v < n; v++) p[v] = img[v];
            out.push_back(p);
            return;
        }
        int v = order[k];
        for (int w = 0; w < n; w++) {
            if (((used >> w) & 1) || cell[w] != cell[v]) continue;
            bool ok = true;
            for (int j = 0; j < k; j++) {
                int u = order[j];
                if (((a[v] >> u) & 1) != ((a[w] >> img[u]) & 1)) { ok = false; break; }
            }
            if (ok) {
                img[v] = (uint8_t)w;
                rec(k + 1, used | (1u << w));
            }
        }
        img[v] = 255;
    }
};

static vector<Perm> auts_bt(const Env &env, const Adj &a) {
    int n = env.n;
    BT bt(env, a);
    int nc0 = initial_cells(env, a, bt.cell);
    refine(env, a, bt.cell, nc0);
    unsigned inord = 0;
    for (int s = 0; s < n; s++) {
        if ((inord >> s) & 1) continue;
        inord |= 1u << s;
        vector<int> q{s};
        size_t h = 0;
        while (h < q.size()) {
            int v = q[h++];
            bt.order.push_back(v);
            unsigned nb = a[v];
            while (nb) {
                int w = __builtin_ctz(nb);
                nb &= nb - 1;
                if (!((inord >> w) & 1)) { inord |= 1u << w; q.push_back(w); }
            }
        }
    }
    bt.img.fill(255);
    bt.rec(0, 0);
    return bt.out;
}

static u64 pack(const Perm &p) {
    u64 x = 0;
    for (int i = 0; i < MAXN; i++) x |= (u64)p[i] << (4 * i);
    return x;
}
static Perm compose(const Perm &g, const Perm &x) {
    Perm r;
    for (int v = 0; v < MAXN; v++) r[v] = g[x[v]];
    return r;
}
static Perm inverse_perm(const Perm &g) {
    Perm r;
    for (int v = 0; v < MAXN; v++) r[g[v]] = (uint8_t)v;
    return r;
}

static size_t closure_size(const vector<Perm> &gens, size_t limit) {
    unordered_set<u64> set;
    vector<Perm> list{identity_perm()};
    set.insert(pack(list[0]));
    size_t i = 0;
    while (i < list.size()) {
        Perm x = list[i++];
        for (auto &g : gens) {
            Perm y = compose(g, x);
            if (set.insert(pack(y)).second) {
                list.push_back(y);
                if (list.size() > limit) return list.size();
            }
        }
    }
    return list.size();
}

static vector<int> cycle_type(const Env &env, const Perm &p) {
    int n = env.n;
    unsigned seen = 0;
    vector<int> ct;
    for (int s = 0; s < n; s++) {
        if ((seen >> s) & 1) continue;
        int len = 0, x = s;
        while (!((seen >> x) & 1)) { seen |= 1u << x; x = p[x]; len++; }
        ct.push_back(len);
    }
    sort(ct.rbegin(), ct.rend());
    return ct;
}

static vector<pair<Perm, u128>> conj_classes(const vector<Perm> &elems, const vector<Perm> &gens) {
    unordered_set<u64> assigned;
    vector<Perm> ginv;
    for (auto &g : gens) ginv.push_back(inverse_perm(g));
    vector<pair<Perm, u128>> out;
    for (auto &x : elems) {
        if (assigned.count(pack(x))) continue;
        vector<Perm> cls{x};
        assigned.insert(pack(x));
        size_t h = 0;
        while (h < cls.size()) {
            Perm y = cls[h++];
            for (size_t i = 0; i < gens.size(); i++) {
                Perm z = compose(gens[i], compose(y, ginv[i]));
                if (assigned.insert(pack(z)).second) cls.push_back(z);
            }
        }
        out.push_back({x, (u128)cls.size()});
    }
    return out;
}

struct Cover {
    vector<vector<u128>> by_edge;
    unordered_map<u128, u128, H128> memo;
    u128 count(u128 r) {
        if (r == 0) return 1;
        auto it = memo.find(r);
        if (it != memo.end()) return it->second;
        int e = ctz128(r);
        u128 tot = 0;
        const vector<u128> &lst = by_edge[e];
        for (size_t i = 0; i < lst.size(); i++) {
            u128 o = lst[i];
            if ((o & ~r) == 0) tot += count(r & ~o);
        }
        memo.emplace(r, tot);
        return tot;
    }
};

static pair<u128, size_t> fix_count(const Env &env, u128 gmask, const vector<u128> &pms, const Perm &sigma) {
    vector<uint8_t> ep = env.edge_perm(sigma);
    unordered_map<u128, size_t, H128> index;
    index.reserve(pms.size() * 2);
    for (size_t i = 0; i < pms.size(); i++) index.emplace(pms[i], i);
    vector<char> seen(pms.size(), 0);
    Cover cv;
    cv.by_edge.assign(env.ne, {});
    for (size_t i = 0; i < pms.size(); i++) {
        if (seen[i]) continue;
        u128 start = pms[i], cur = start, uni = 0;
        bool valid = true;
        while (true) {
            auto it = index.find(cur);
            if (it == index.end()) { fprintf(stderr, "sigma not an automorphism\n"); exit(3); }
            seen[it->second] = 1;
            if (uni & cur) valid = false;
            uni |= cur;
            cur = env.apply(ep, cur);
            if (cur == start) break;
        }
        if (valid) {
            u128 mm = uni;
            while (mm) {
                int k = ctz128(mm);
                mm &= mm - 1;
                cv.by_edge[k].push_back(uni);
            }
        }
    }
    u128 c = cv.count(gmask);
    return {c, cv.memo.size()};
}

static u128 fact(int n) {
    u128 f = 1;
    for (int i = 2; i <= n; i++) f *= i;
    return f;
}
static void partitions(int n, int maxp, vector<int> &cur, vector<vector<int>> &out) {
    if (n == 0) { out.push_back(cur); return; }
    for (int x = min(n, maxp); x >= 1; x--) {
        cur.push_back(x);
        partitions(n - x, x, cur, out);
        cur.pop_back();
    }
}
static u128 zlambda(const vector<int> &pt) {
    int cnt[13] = {0};
    for (int x : pt) cnt[x]++;
    u128 z = 1;
    for (int k = 1; k <= 12; k++) {
        for (int i = 0; i < cnt[k]; i++) z *= k;
        z *= fact(cnt[k]);
    }
    return z;
}
static Perm perm_of_type(const vector<int> &pt) {
    Perm p = identity_perm();
    int off = 0;
    for (int len : pt) {
        for (int i = 0; i < len; i++) p[off + i] = (uint8_t)(off + (i + 1) % len);
        off += len;
    }
    return p;
}
static vector<int> parse_list(const char *s) {
    vector<int> v;
    if (!s) return v;
    string t(s);
    size_t i = 0;
    while (i < t.size()) {
        size_t j = t.find(',', i);
        if (j == string::npos) j = t.size();
        if (j > i) v.push_back(stoi(t.substr(i, j - i)));
        i = j + 1;
    }
    return v;
}
#define CHECK(cond, msg) do { if (!(cond)) { fprintf(stderr, "CHECK FAILED: %s\n", msg); exit(2); } } while (0)

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 12;
    vector<int> rs = parse_list(argc > 2 ? argv[2] : nullptr);
    vector<int> idcheck = parse_list(argc > 3 ? argv[3] : nullptr);
    Env env(n);
    u128 nf = fact(n);
    auto t0 = chrono::steady_clock::now();
    auto el = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    printf("n = %d, edges = %d\n", n, env.ne);
    fflush(stdout);
    int maxk = n - 1;
    vector<unordered_map<u128, u128, H128>> levels(maxk + 1);
    levels[0][0] = 1;
    vector<u128> nlab(maxk + 1, 0);
    nlab[0] = 1;
    for (int k = 0; k < maxk; k++) {
        unordered_map<u128, u128, H128> next;
        u64 transitions = 0;
        vector<pair<u128, u128>> cur(levels[k].begin(), levels[k].end());
        bool unique_next = (k + 1 == 1) || (k + 1 >= n - 2);
        bool have_unique = false;
        u128 unique_cert = 0;
        for (auto &cw : cur) {
            u128 c = cw.first, w = cw.second;
            Adj a = env.adj_of(c);
            Adj comp = env.complement(a);
            vector<u128> pm = env.pms(comp);
            for (u128 m : pm) {
                transitions++;
                u128 nm = c | m;
                u128 key;
                if (unique_next) {
                    if (!have_unique) { unique_cert = canon(env, env.adj_of(nm)).first; have_unique = true; }
                    key = unique_cert;
                } else {
                    key = canon(env, env.adj_of(nm)).first;
                }
                next[key] += w;
            }
        }
        u128 tot = 0;
        for (auto &kv : next) tot += kv.second;
        u128 kf = fact(k + 1);
        CHECK(tot % kf == 0, "W total not divisible by k!");
        nlab[k + 1] = tot / kf;
        printf("DP level %2d: classes %5zu  transitions %9llu  N_lab(n,%d) = %s   [%.1fs]\n", k + 1, next.size(),
               (unsigned long long)transitions, k + 1, s128(nlab[k + 1]).c_str(), el());
        fflush(stdout);
        levels[k + 1] = move(next);
    }

    vector<vector<int>> parts;
    {
        vector<int> cur;
        partitions(n, n, cur, parts);
    }
    for (int r : rs) {
        auto tr = chrono::steady_clock::now();
        unordered_map<vector<int>, u128, HV> s_lambda;
        u128 niso = 0;
        size_t graphs = 0, max_memo = 0;
        map<u128, size_t> aut_hist;
        if (r == n - 1) {
            Adj empty{};
            Adj a = env.complement(empty);
            u128 gm = env.mask_of(a);
            vector<u128> pm = env.pms(a);
            u128 num = 0;
            for (auto &pt : parts) {
                u128 z = zlambda(pt);
                bool is_id = all_of(pt.begin(), pt.end(), [](int x) { return x == 1; });
                u128 f;
                if (is_id) f = nlab[r];
                else {
                    auto res = fix_count(env, gm, pm, perm_of_type(pt));
                    f = res.first;
                    max_memo = max(max_memo, res.second);
                }
                num += (nf / z) * f;
                s_lambda[pt] += (nf / z) * f;
                printf("   [Kn] type done (%.1fs)\n", el());
                fflush(stdout);
            }
            CHECK(num % nf == 0, "K_n numerator not divisible by n!");
            niso = num / nf;
            graphs = 1;
        } else {
            vector<pair<u128, u128>> classes(levels[r].begin(), levels[r].end());
            sort(classes.begin(), classes.end());
            for (auto &cw : classes) {
                u128 c = cw.first, w = cw.second;
                Adj a = env.adj_of(c);
                CHECK(env.degree_ok(a, r), "degree");
                vector<Perm> elems = auts_bt(env, a);
                for (auto &p : elems) CHECK(is_aut(env, a, p), "bt non-automorphism");
                u128 aut = elems.size();
                vector<Perm> gens = canon(env, a).second;
                for (auto &g : gens) CHECK(is_aut(env, a, g), "canon non-automorphism");
                size_t cs = closure_size(gens, elems.size() + 1);
                CHECK((u128)cs == aut, "closure of canon generators != backtracking |Aut|");
                aut_hist[aut]++;
                u128 denom = nf * fact(r);
                u128 num1 = w * aut;
                CHECK(num1 % denom == 0, "W*|Aut| not divisible by n! r!");
                u128 of = num1 / denom;
                if (find(idcheck.begin(), idcheck.end(), r) != idcheck.end()) {
                    vector<u128> pm = env.pms(a);
                    auto res = fix_count(env, c, pm, identity_perm());
                    max_memo = max(max_memo, res.second);
                    CHECK(res.first == of, "identity exact cover != DP #1F(G)");
                }
                vector<pair<Perm, u128>> cc;
                if (aut > 1) cc = conj_classes(elems, gens);
                else cc.push_back({identity_perm(), 1});
                u128 tot_sz = 0;
                for (auto &x : cc) tot_sz += x.second;
                CHECK(tot_sz == aut, "class sizes");
                vector<u128> pm;
                if (aut > 1) pm = env.pms(a);
                u128 sumfix = 0, lab = nf / aut;
                for (auto &x : cc) {
                    const Perm &rep = x.first;
                    bool is_id = true;
                    for (int v = 0; v < n; v++)
                        if (rep[v] != v) is_id = false;
                    u128 f;
                    if (is_id) f = of;
                    else {
                        auto res = fix_count(env, c, pm, rep);
                        f = res.first;
                        max_memo = max(max_memo, res.second);
                    }
                    sumfix += x.second * f;
                    s_lambda[cycle_type(env, rep)] += lab * x.second * f;
                }
                CHECK(sumfix % aut == 0, "orbit count not integral");
                niso += sumfix / aut;
                graphs++;
            }
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - tr).count();
        printf("\n=== r = %d: graphs %zu, N_lab = %s, N_iso = %s   [%.1fs, max memo %zu]\n", r, graphs, s128(nlab[r]).c_str(),
               s128(niso).c_str(), dt, max_memo);
        printf("   |Aut| histogram: [");
        { bool first = true; for (auto &kv : aut_hist) { printf("%s(%s, %zu)", first ? "" : ", ", s128(kv.first).c_str(), kv.second); first = false; } }
        printf("]\n");
        u128 check_num = 0;
        for (auto &pt : parts) {
            u128 s = s_lambda.count(pt) ? s_lambda[pt] : 0;
            u128 z = zlambda(pt);
            CHECK((s * z) % nf == 0, "per-type Fix not integral");
            u128 f = s * z / nf;
            check_num += (nf / z) * f;
            if (f != 0) {
                printf("   FIX r=%d [", r);
                for (size_t i = 0; i < pt.size(); i++) printf("%s%d", i ? ", " : "", pt[i]);
                printf("] = %s\n", s128(f).c_str());
            }
        }
        CHECK(check_num % nf == 0, "cycle-type numerator");
        printf("   (cycle-type Burnside total) N_iso = %s\n", s128(check_num / nf).c_str());
        CHECK(check_num / nf == niso, "per-graph vs per-type mismatch");
        fflush(stdout);
    }
    printf("TOTAL %.1fs\n", el());
    return 0;
}
