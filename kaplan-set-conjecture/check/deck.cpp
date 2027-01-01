// The smallest number of lines in a set D of m points of F_3^4 for 21 <= m <= 33, where caps no longer exist.
//
// Claim: g(m) = 3 4 5 6 7 8 9 15 21 26 29 32 36. The program shows that no set has fewer lines. Sets with this number of lines are in data/maxima.txt.
// Suppose D has at most t = g(m) - 1 lines. For a linear function with level sizes r <= x <= y put
//   Q = r^2 + x^2 + y^2 - rx - ry - xy   and   C = (3 (r^3 + x^3 + y^3 + 6rxy) - m^3) / 2.
// The sum of Q over the 80 non-zero linear functions is 81m - m^2, and the sum of C is 81 T(D) - m^3 with T(D) <= m + 6t. So for some function with
// Q > 0 we have C (81m - m^2) <= Q (81 (m + 6t) - m^3). Every point of the smallest level lies on at least x + y - 27 lines that meet all levels.
// For the sizes that satisfy both conditions all pairs of levels X, Y are tried, X up to the affine group of F_3^3 and Y up to translation: an affine map
// with linear part A may be applied to X, the map with the same A to Y and a suitable translation to R. The cost of a point z of the smallest level is
// the number of pairs p in X, q in Y with p + q + z = 0.
// usage: deck threads
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using namespace std; typedef uint32_t u32;
int third(int a, int b) { int r = 0, p = 1; for (int i = 0; i < 3; i++) { r += (6 - a % 3 - b % 3) % 3 * p; p *= 3; a /= 3; b /= 3; } return r; }
int Th[27][27]; vector<uint8_t> lines_; vector<u32> by_size[28]; struct Map { u32 t[3][512]; u32 operator()(u32 s) const { return t[0][s & 511] | t[1][s >> 9 & 511] | t[2][s >> 18]; } };
Map make(const int *im) { Map m; for (int i = 0; i < 3; i++) for (int s = 0; s < 512; s++) { u32 o = 0; for (int j = 0; j < 9; j++) if (s >> j & 1) o |= 1u << im[9 * i + j]; m.t[i][s] = o; } return m; }
int add(int a, int b) { return Th[Th[a][b]][0]; }                        // -(-(a+b)) = a + b
int main(int argc, char **argv) {
    int threads = argc > 1 ? atoi(argv[1]) : 4; for (int a = 0; a < 27; a++) for (int b = 0; b < 27; b++) Th[a][b] = third(a, b);
    // number of lines of all 2^27 subsets of F_3^3
    lines_.assign(1u << 27, 0); int least[28]; fill(least, least + 28, 1000); u32 pair[27][13];
    for (int p = 0; p < 27; p++) { int k = 0; for (int a = 0; a < 27; a++) { int b = Th[a][p]; if (a != p && a < b) pair[p][k++] = 1u << a | 1u << b; } }
    for (u32 s = 1; s < 1u << 27; s++) { int p = 31 - __builtin_clz(s); u32 rest = s ^ 1u << p; int d = lines_[rest]; for (int k = 0; k < 13; k++) d += (rest & pair[p][k]) == pair[p][k]; lines_[s] = d; int n = __builtin_popcount(s); least[n] = min(least[n], d); }
    least[0] = 0;
    vector<Map> shift, affine;
    for (int t = 0; t < 27; t++) { int im[27]; for (int x = 0; x < 27; x++) im[x] = add(x, t); shift.push_back(make(im)); }
    int linear = 0;
    for (int u = 1; u < 27; u++) for (int v = 1; v < 27; v++) for (int w = 1; w < 27; w++) {
        int im[27]; u32 all = 0; for (int x = 0; x < 27; x++) { int y = 0; for (int i = 0; i < x % 3; i++) y = add(y, u); for (int i = 0; i < x / 3 % 3; i++) y = add(y, v); for (int i = 0; i < x / 9; i++) y = add(y, w); im[x] = y; all |= 1u << y; }
        if (all != (1u << 27) - 1) continue; linear++;
        for (int t = 0; t < 27; t++) { int jm[27]; for (int x = 0; x < 27; x++) jm[x] = add(im[x], t); affine.push_back(make(jm)); }
    }
    if (linear != 11232) return 1;
    const int G[13] = {3, 4, 5, 6, 7, 8, 9, 15, 21, 26, 29, 32, 36}; struct Split { int m, r, x, y, t; }; vector<Split> todo; int top[28] = {}; bool needX[28] = {}, needY[28] = {};
    for (int m = 21; m <= 33; m++) { int t = G[m - 21] - 1;
        for (int r = 0; r <= m / 3; r++) for (int x = r; r + 2 * x <= m; x++) { int y = m - r - x; if (y > 27) continue;
            long Q = r * r + x * x + y * y - r * x - r * y - x * y, C2 = 3L * (r * r * r + x * x * x + y * y * y + 6 * r * x * y) - (long)m * m * m;
            if (Q <= 0 || C2 * (81 * m - m * m) > 2 * Q * (81L * (m + 6 * t) - (long)m * m * m)) continue;
            if (least[r] + least[x] + least[y] + r * max(0, x + y - 27) > t) continue;
            todo.push_back({m, r, x, y, t}); needX[x] = needY[y] = true; top[x] = max(top[x], t); top[y] = max(top[y], t);
        } }
    // representatives: X up to all affine maps, Y up to translations
    vector<u32> X[28], Y[28]; vector<uint64_t> mark((1u << 27) / 64); auto get = [&](u32 s) { return mark[s >> 6] >> (s & 63) & 1; };
    for (u32 s = 1; s < 1u << 27; s++) { int n = __builtin_popcount(s); if (!(needX[n] || needY[n]) || lines_[s] > top[n]) continue;
        if (needX[n] && !get(s)) { X[n].push_back(s); for (auto &a : affine) { u32 o = a(s); mark[o >> 6] |= 1ull << (o & 63); } }
        if (needY[n]) { bool first = true; for (int t = 1; t < 27 && first; t++) first = shift[t](s) >= s; if (first) Y[n].push_back(s); } }
    atomic<long> bad{0}, pairs{0}; int last = 0, count = 0;
    auto report = [&](int m) { if (m) printf("m = %d: every set has at least %d lines (%d level sizes to check), so a set of %d points has at most %d\n", m, G[m - 21], count, 81 - m, 1080 - 40 * m + m * (m - 1) / 2 - G[m - 21]); };
    for (int m = 21; m <= 33; m++) { count = 0; for (auto &S : todo) if (S.m == m) {
        count++; if (!S.r) { bad++; continue; }                          // two levels only: would need a separate argument, does not occur
        atomic<size_t> next{0}; vector<thread> pool;
        for (int th = 0; th < threads; th++) pool.emplace_back([&, S] { long seen = 0;
            for (size_t i; (i = next++) < X[S.x].size();) { u32 A = X[S.x][i], M[27]; for (int z = 0; z < 27; z++) { M[z] = 0; for (int p = 0; p < 27; p++) if (A >> p & 1) M[z] |= 1u << Th[p][z]; }
                for (u32 B : Y[S.y]) { int slack = S.t - lines_[A] - lines_[B]; if (slack < 0) continue; seen++;
                    int w[27], k = 0, pt[27]; for (int z = 0; z < 27; z++) { int c = __builtin_popcount(B & M[z]); if (c <= slack) { w[k] = c; pt[k++] = z; } }
                    if (k < S.r) continue;
                    // is there R of size r among these points with total weight plus lines in R at most slack?
                    auto go = [&](auto &&self, int from, int left, int sum, u32 R) -> bool { if (sum > slack) return false; if (!left) return sum + lines_[R] <= slack; for (int j = from; j + left <= k; j++) if (self(self, j + 1, left - 1, sum + w[j], R | 1u << pt[j])) return true; return false; };
                    if (go(go, 0, S.r, 0, 0)) bad++;
                } }
            pairs += seen; });
        for (auto &p : pool) p.join(); }
        report(m); fflush(stdout); }
    (void)last; printf("%zu level size triples, %ld pairs of levels, %ld exceptions\n", todo.size(), (long)pairs, (long)bad); puts(bad ? "DECK CHECK FAILED" : "DECK CHECK PASSED"); return bad > 0;
}
