// Complete search for sharply transitive sets in a permutation group G on 56 points.
//
// A sharply transitive set is a set of 56 permutations such that for all points x, y exactly one of them maps x to y. Equivalently: 56 permutations,
// no two of which agree at a point. For two elements g, h of such a set the quotient h g^-1 has no fixed point.
//
// usage: sharply_transitive generators.txt threads sample size:order [size:order ...]
//   The arguments size:order name conjugacy classes K1, K2, ... of fixed-point-free elements. For each Ki in turn the program looks for all sharply
//   transitive sets that contain two elements with quotient in Ki and no two elements with quotient in an earlier class. sample = 1 is the complete
//   search, sample = m visits only every m-th branch (for timing and for a quick look).
//
// Method. Fix r in K. Multiplying a set from the right by an element and conjugating, we may assume that it contains 1 and r.
//  * Branching: among all pairs (x, y) not yet covered take one with the fewest candidates. Some element of the set maps x to y.
//  * Symmetry: the maps  g -> a g a^-1,  a g^-1 a^-1 r  (a commutes with r)  and  g -> a g a^-1 r,  a g^-1 a^-1  (a inverts r by conjugation)
//    permute the sharply transitive sets that contain 1 and r. Number the orbits that meet the first branching pair in the order of the search.
//    The type of an element w with respect to an edge (u, v) of a set, v u^-1 in K, is the number of its orbit after the edge has been moved to (1, r),
//    and infinity if the orbit has no number. Choose edge and element of smallest type k in the whole set. After moving, the set contains 1, r and the
//    k-th representative, and no element has type below k with respect to any edge. So in the k-th branch such elements are discarded.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int N = 56, NONE = 1 << 30;
struct alignas(64) Perm { uint8_t a[64]; };

vector<Perm> el; vector<int> inv, cls, conjugator; int base[5], nbase = 0;
vector<uint32_t> keys; vector<int> vals; constexpr uint32_t MASK = (1u << 21) - 1;
uint32_t key(const uint8_t *a) { uint32_t k = 0; for (int i = 0; i < nbase; i++) k = k << 6 | a[base[i]]; return k; }
int find_element(uint32_t k) {
    for (uint32_t h = (k * 2654435761u) >> 11 & MASK;; h = (h + 1) & MASK) { if (vals[h] < 0) { puts("element not in the group"); exit(2); } if (keys[h] == k) return vals[h]; }
}
int mul(int p, int q) { uint32_t k = 0; const uint8_t *a = el[p].a, *b = el[q].a; for (int i = 0; i < nbase; i++) k = k << 6 | a[b[base[i]]]; return find_element(k); }   // first q, then p
bool disjoint(const uint8_t *a, const uint8_t *b) { uint8_t same = 0; for (int x = 0; x < N; x++) same |= a[x] == b[x]; return !same; }

vector<int> class_size, class_order, class_fixed; vector<char> allowed; bool all_allowed; int K, r; vector<int> type;
bool compatible(int g, int h) { return disjoint(el[g].a, el[h].a) && (all_allowed || allowed[cls[mul(h, inv[g])]]); }

struct Search {
    vector<int> D; uint64_t covered[N] = {}; long nodes[N + 1] = {}; int k = 0; atomic<long> *found;
    void push(int g) { for (int x = 0; x < N; x++) covered[x] ^= 1ull << el[g].a[x]; D.push_back(g); }
    void pop() { for (int x = 0; x < N; x++) covered[x] ^= 1ull << el[D.back()].a[x]; D.pop_back(); }
    // the uncovered pair with the fewest candidates; false if some pair has none
    bool best_pair(const vector<int> &C, int &bx, int &by) const {
        static thread_local uint16_t count[8][64]; int best = NONE;
        for (int x0 = 0; x0 < N; x0 += 8) {
            for (auto &row : count) fill(row, row + 64, 0);
            for (int g : C) for (int j = 0; j < 8; j++) count[j][el[g].a[x0 + j]]++;
            for (int j = 0; j < 8; j++) for (uint64_t m = ~covered[x0 + j] & ((1ull << N) - 1); m; m &= m - 1) {
                int y = __builtin_ctzll(m), c = count[j][y]; if (c < best) { best = c; bx = x0 + j; by = y; if (!c) return false; }
            }
        }
        return true;
    }
    // candidates left after g has been added (g is not yet in D)
    vector<int> after(const vector<int> &C, int g) const {
        vector<int> R; for (int h : C) if (compatible(g, h)) R.push_back(h);
        if (D.size() <= 5 && R.size() + D.size() + 1 >= N) for (int u : D) {
            int w = mul(g, inv[u]); if (cls[w] != K) continue;                       // the edge (u, g): h is moved to a h u^-1 a^-1, where a w a^-1 = r
            int a = conjugator[w], b = mul(inv[u], inv[a]); size_t n = 0; for (int h : R) if (type[mul(a, mul(h, b))] >= k) R[n++] = h; R.resize(n);
        }
        return R;
    }
    void run(const vector<int> &C) {
        nodes[D.size()]++;
        if (D.size() == N) { if (!found->fetch_add(1)) { string s = "sharply transitive set:"; for (int g : D) s += " " + to_string(g); puts(s.c_str()); } return; }
        int x, y; if (!best_pair(C, x, y)) return;
        for (int g : C) if (el[g].a[x] == y) { vector<int> R = after(C, g); if (R.size() + D.size() + 1 < N) continue; push(g); run(R); pop(); if (*found) return; }
    }
};

int main(int argc, char **argv) {
    if (argc < 5) { puts("usage: sharply_transitive generators.txt threads sample size:order ..."); return 2; }
    FILE *f = fopen(argv[1], "r"); int ngen; if (!f || fscanf(f, "%d", &ngen) != 1) return 2;
    vector<Perm> gen(ngen); for (auto &p : gen) for (int i = 0; i < 64; i++) { int v = 0; if (i < N && fscanf(f, "%d", &v) != 1) return 2; p.a[i] = v; }
    int threads = atoi(argv[2]), sample = atoi(argv[3]); auto text = [](const Perm &p) { return string((const char *)p.a, N); };
    { unordered_map<string, int> seen; Perm e{}; for (int i = 0; i < N; i++) e.a[i] = i; el.push_back(e); seen[text(e)] = 0;
      for (size_t i = 0; i < el.size(); i++) for (auto &g : gen) { Perm q{}; for (int x = 0; x < N; x++) q.a[x] = g.a[el[i].a[x]]; if (seen.emplace(text(q), 1).second) el.push_back(q); } }
    int n = el.size(); size_t separated = 1;
    for (int b = 0; b < N && separated < (size_t)n; b++) {
        if (nbase == 5) { puts("no base with five points found"); return 2; }
        base[nbase++] = b; unordered_map<uint32_t, int> t; for (auto &p : el) t.emplace(key(p.a), 0); if (t.size() > separated) separated = t.size(); else nbase--;
    }
    keys.assign(MASK + 1, 0); vals.assign(MASK + 1, -1);
    for (int i = 0; i < n; i++) { uint32_t k = key(el[i].a), h = (k * 2654435761u) >> 11 & MASK; while (vals[h] >= 0) h = (h + 1) & MASK; keys[h] = k; vals[h] = i; }
    inv.resize(n); for (int i = 0; i < n; i++) { Perm q{}; for (int x = 0; x < N; x++) q.a[el[i].a[x]] = x; inv[i] = find_element(key(q.a)); }
    vector<int> s, rep; for (auto &g : gen) s.push_back(find_element(key(g.a)));
    cls.assign(n, -1); conjugator.assign(n, 0);
    for (int i = 0; i < n; i++) if (cls[i] < 0) {
        int c = rep.size(); vector<int> L = {i}; cls[i] = c;
        for (size_t t = 0; t < L.size(); t++) for (int g : s) { int j = mul(mul(g, L[t]), inv[g]); if (cls[j] < 0) { cls[j] = c; conjugator[j] = mul(conjugator[L[t]], inv[g]); L.push_back(j); } }
        int fixed = 0, order = 1; for (int x = 0; x < N; x++) fixed += el[i].a[x] == x; for (int z = i; z; z = mul(z, i)) order++;
        rep.push_back(i); class_size.push_back(L.size()); class_order.push_back(order); class_fixed.push_back(fixed);
    }
    int nc = rep.size(); for (int c = 0; c < nc; c++) allowed.push_back(!class_fixed[c]);
    printf("group of order %d, %d classes; classes without fixed points:", n, nc); for (int c = 0; c < nc; c++) if (allowed[c]) printf(" %d:%d", class_size[c], class_order[c]); puts("");
    atomic<long> found{0}; all_allowed = true;
    for (int arg = 4; arg < argc; arg++) {
        auto t0 = chrono::steady_clock::now(); int size, order; K = -1; if (sscanf(argv[arg], "%d:%d", &size, &order) != 2) return 2;
        for (int c = 0; c < nc; c++) if (!class_fixed[c] && class_size[c] == size && class_order[c] == order) { if (K >= 0) { puts("class is not unique"); return 2; } K = c; }
        if (K < 0) { puts("no such class"); return 2; }
        r = rep[K]; for (int w = 0; w < n; w++) if (cls[w] == K && mul(mul(conjugator[w], w), inv[conjugator[w]]) != r) { puts("conjugator check failed"); return 2; }
        Search root; root.found = &found; root.push(0); root.push(r); vector<int> C; for (int h = 0; h < n; h++) if (h && h != r && allowed[cls[h]] && compatible(r, h)) C.push_back(h);
        vector<char> in(n, 0); for (int g : C) in[g] = 1; vector<int> centre, invert;
        for (int a = 0; a < n; a++) { int z = mul(mul(a, r), inv[a]); if (z == r) centre.push_back(a); if (z == inv[r]) invert.push_back(a); }
        auto orbit = [&](int g) {
            vector<int> o; auto conj = [&](int a, int h) { return mul(mul(a, h), inv[a]); };
            for (int a : centre) { o.push_back(conj(a, g)); o.push_back(mul(conj(a, inv[g]), r)); }
            for (int a : invert) { o.push_back(mul(conj(a, g), r)); o.push_back(conj(a, inv[g])); }
            for (int h : o) if (!in[h]) { puts("symmetry check failed"); exit(2); } return o;
        };
        type.assign(n, NONE); int x = 0, y = 0; vector<int> first; vector<array<int, 2>> jobs; root.nodes[2]++;
        if (root.best_pair(C, x, y)) for (int g : C) if (el[g].a[x] == y && type[g] == NONE) { for (int h : orbit(g)) type[h] = first.size(); first.push_back(g); }
        auto branch = [&](Search &S, int k) { S.k = k; vector<int> R; for (int h : C) if (type[h] >= k && h != first[k]) R.push_back(h); return S.after(R, first[k]); };
        for (size_t k = 0; k < first.size(); k++) {
            vector<int> R = branch(root, k); if (R.size() + 3 < N) continue;
            root.push(first[k]); root.nodes[3]++; if (root.best_pair(R, x, y)) for (int g : R) if (el[g].a[x] == y) jobs.push_back({(int)k, g}); root.pop();
        }
        atomic<size_t> next{0}; vector<Search> part(threads); vector<thread> pool;
        for (auto &S : part) pool.emplace_back([&] {
            S.found = &found; S.push(0); S.push(r);
            for (size_t j; (j = next++) < jobs.size() && !found;) if (j % sample == 0) {
                auto [k, g] = jobs[j]; vector<int> R = branch(S, k); S.push(first[k]); vector<int> Q = S.after(R, g); if (Q.size() + 4 >= N) { S.push(g); S.run(Q); S.pop(); } S.pop();
            }
        });
        for (auto &t : pool) t.join();
        long total = 0, depth[N + 1] = {}; for (int d = 0; d <= N; d++) { depth[d] = root.nodes[d]; for (auto &S : part) depth[d] += S.nodes[d]; total += depth[d]; }
        printf("class %d:%d: %zu candidates, %zu symmetries, %zu first branches, %zu second branches%s, %ld nodes, sets found %ld, %.0f s; nodes by size:", size, order, C.size(),
               2 * (centre.size() + invert.size()), first.size(), jobs.size(), sample > 1 ? (" (every " + to_string(sample) + "th visited)").c_str() : "", total, (long)found,
               chrono::duration<double>(chrono::steady_clock::now() - t0).count());
        for (int d = 2; d <= N; d++) if (depth[d]) printf(" %d:%ld", d, depth[d]);
        puts(""); fflush(stdout); if (found) { puts("SHARPLY TRANSITIVE SET FOUND"); return 0; }
        allowed[K] = 0; all_allowed = false;
    }
    puts(sample == 1 ? "NO SHARPLY TRANSITIVE SET HAS A QUOTIENT IN THESE CLASSES" : "SAMPLE FINISHED, NOTHING FOUND");
}
