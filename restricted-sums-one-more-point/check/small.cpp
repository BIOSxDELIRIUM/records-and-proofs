// All sets A (containing 0) in all abelian groups of order n <= N, all h >= 3 with m = |A| >= h+4.  Let L be the group generated
// by A-A.  Checks: either the set of the sums of h distinct elements of A is a coset of L, or it has at least 2m-2 elements
// (2m-3 for h = 3); and if it is not a coset of L and has exactly this number of elements, then A is a coset of a subgroup of
// order m-1 (an elementary abelian 2-group for h = 3) with one more point.  Exceptions are listed by (order, m, h).  For every
// group it also computes the least number of sums and compares it with min{D, 2m-2} (min{D, 2m-3} for h = 3), where D is the
// least divisor of n with D >= m.
// Build: c++ -std=c++17 -O3 -o small small.cpp ; run: ./small 26     (N <= 32; 26 takes some seconds, 32 about ten minutes)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
typedef uint32_t u32;
static int n; static vector<int> F; static vector<vector<u32>> T;      // T[x] : four tables of 256 entries, shift by x
static u32 dp[34][34]; static int best[34][34], el[34]; static map<tuple<int, int, int, int>, long> exc; static long sets = 0, ties = 0;
static int tab[33][33], neg[33];
static int add(int a, int b) { int r = 0, s = 1; for (int f : F) { r += ((a % f + b % f) % f) * s; a /= f; b /= f; s *= f; } return r; }
static inline u32 shift(u32 v, int x) { const u32* t = T[x].data(); return t[v & 255] | t[256 + ((v >> 8) & 255)] | t[512 + ((v >> 16) & 255)] | t[768 + (v >> 24)]; }
static int generated(int m) { u32 L = 1; for (;;) { u32 M = L; for (int i = 0; i < m; i++) M |= shift(M, el[i]); if (M == L) return __builtin_popcount(L); L = M; } }
// is A = (c+K) with one more point, K a subgroup of order m-1 (with 2K = 0 if two is set)?
static bool point(int m, bool two) {
    for (int i = 0; i < m; i++) {
        int c = i ? el[0] : el[1]; u32 B = 0; for (int j = 0; j < m; j++) if (j != i) B |= 1u << el[j];
        bool good = true; for (int j = 0; j < m && good; j++) if (j != i) { int d = tab[el[j]][neg[c]]; if (shift(B, d) != B || (two && tab[d][d])) good = false; }
        if (good) return true;
    }
    return false;
}
// m = number of elements chosen so far, dp[m][j] = set of the sums of j distinct chosen elements
static void go(int m, int next) {
    sets++;
    for (int h = 3; h + 1 <= m; h++) {
        int c = __builtin_popcount(dp[m][h]); if (c < best[m][h]) best[m][h] = c;
        int b = 2 * m - (h == 3 ? 3 : 2);
        if (h + 4 <= m && c < n && c <= b && c != generated(m)) { if (c == b) ties++; if (c < b || !point(m, h == 3)) exc[{n, m, h, c}]++; }
    }
    for (int x = next; x < n; x++) {
        u32 *a = dp[m], *b = dp[m + 1]; b[0] = 1;
        for (int j = 1; j <= m; j++) b[j] = a[j] | shift(a[j - 1], x);
        b[m + 1] = shift(a[m], x); el[m] = x; go(m + 1, x + 1);
    }
}
static void types(int left, int last, vector<int>& cur, vector<vector<int>>& out) {   // invariant factors d1 | d2 | ...
    if (left == 1) { out.push_back(cur); return; }
    for (int d = 2; d <= left; d++) if (left % d == 0 && d % last == 0) { cur.push_back(d); types(left / d, d, cur, out); cur.pop_back(); }
}
int main(int argc, char** argv) {
    int N = argc > 1 ? atoi(argv[1]) : 20; long groups = 0, cases = 0, bad = 0, tight = 0, other = 0; string small;
    for (n = 5; n <= N; n++) {
        vector<vector<int>> ty; vector<int> cur; types(n, 1, cur, ty);
        for (auto& f : ty) {
            F = f; groups++; T.assign(n, vector<u32>(1024, 0));
            for (int x = 0; x < n; x++) for (int b = 0; b < 4; b++) for (int v = 0; v < 256; v++) { u32 r = 0; for (int i = 0; i < 8; i++) if (v >> i & 1 && 8 * b + i < n) r |= 1u << add(8 * b + i, x); T[x][256 * b + v] = r; }
            for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) { tab[x][y] = add(x, y); if (!tab[x][y]) neg[x] = y; }
            for (auto& r : best) for (int& v : r) v = 1 << 30;
            dp[0][0] = 1; dp[1][0] = 1; dp[1][1] = 1; el[0] = 0; go(1, 1);
            string name; for (int d : f) name += (name.empty() ? "" : "x") + to_string(d);
            for (int m = 4; m <= n; m++) { int D = m; while (n % D) D++;
                for (int h = 3; h < m; h++) { int b = 2 * m - (h == 3 ? 3 : 2); if (D < b) b = D;
                    if (m >= h + 4) { cases++; if (best[m][h] == b) tight++; if (best[m][h] < b) { bad++; printf("below min{D,..}: group %s m=%d h=%d minimum %d bound %d\n", name.c_str(), m, h, best[m][h], b); } }
                    else if (m == h + 3 && best[m][h] < b) small += " " + name + "(m=" + to_string(m) + ",h=" + to_string(h) + "):" + to_string(best[m][h]) + "<" + to_string(b); } }
        }
        printf("order %d done\n", n); fflush(stdout);
    }
    printf("%ld groups, %ld sets, %ld cases (G,m,h) with m >= h+4, min{D,..} attained in %ld, violated in %ld\n", groups, sets, cases, tight, bad);
    printf("equality (not a coset, 2m-2 or 2m-3 sums, m >= h+4): %ld sets\n", ties);
    printf("m = h+3, below min{D,..}:%s\n", small.c_str());
    for (auto& e : exc) { auto [a, m, h, c] = e.first; printf("exception: order %d m=%d h=%d sums %d, %ld sets\n", a, m, h, c, e.second); if (m != 8 || h != 4) other++; }
    puts(bad || other ? "SMALL FAILED" : "SMALL PASSED"); return bad || other;
}
