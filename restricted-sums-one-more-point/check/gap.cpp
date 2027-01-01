// The finite part of Section 8.  For the eight pairs (m,h) below and every abelian group L of order n with m <= n <= bound(m):
// every m-element set A containing 0 with at most 2m-3 sums of h distinct elements has a full coset of the group generated
// by A as its set of sums.  Depth-first search; a branch is cut as soon as the chosen elements have more than 2m-3 sums.
// Build: c++ -std=c++17 -O3 -o gap gap.cpp ; run: ./gap      (less than half a minute)
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
typedef uint32_t u32;
static int n, m, h, el[16]; static vector<int> F; static vector<vector<u32>> T; static u32 dp[17][9]; static long nodes, found, bad;
static int add(int a, int b) { int r = 0, s = 1; for (int f : F) { r += ((a % f + b % f) % f) * s; a /= f; b /= f; s *= f; } return r; }
static inline u32 shift(u32 v, int x) { const u32* t = T[x].data(); return t[v & 255] | t[256 + ((v >> 8) & 255)] | t[512 + ((v >> 16) & 255)] | t[768 + (v >> 24)]; }
static int generated() { u32 L = 1; for (;;) { u32 M = L; for (int i = 0; i < m; i++) M |= shift(M, el[i]); if (M == L) return __builtin_popcount(L); L = M; } }
static void go(int k, int next) {                        // k elements chosen, dp[k][j] = sums of j distinct chosen elements
    nodes++;
    if (k == m) { found++; if (__builtin_popcount(dp[k][h]) != generated()) { bad++; printf("BAD n=%d m=%d h=%d\n", n, m, h); } return; }
    for (int x = next; x <= n - (m - k); x++) {
        u32 *a = dp[k], *b = dp[k + 1]; b[0] = 1;
        for (int j = 1; j <= h; j++) b[j] = a[j] | shift(a[j - 1], x);
        if (__builtin_popcount(b[h]) <= 2 * m - 3) { el[k] = x; go(k + 1, x + 1); }
    }
}
static void types(int left, int last, vector<int>& cur, vector<vector<int>>& out) {
    if (left == 1) { out.push_back(cur); return; }
    for (int d = 2; d <= left; d++) if (left % d == 0 && d % last == 0) { cur.push_back(d); types(left / d, d, cur, out); cur.pop_back(); }
}
int main() {
    const int P[8][2] = {{10, 5}, {11, 5}, {12, 5}, {13, 5}, {12, 6}, {13, 6}, {14, 6}, {14, 7}};
    for (auto& p : P) {
        m = p[0]; h = p[1]; int top = m == 10 ? 17 * 17 / 9 : (2 * m - 3) * (2 * m - 3) / (2 * m - 9); nodes = found = 0; int groups = 0;
        for (n = m; n <= top; n++) {
            vector<vector<int>> ty; vector<int> cur; types(n, 1, cur, ty);
            for (auto& f : ty) {
                F = f; groups++; T.assign(n, vector<u32>(1024, 0));
                for (int x = 0; x < n; x++) for (int b = 0; b < 4; b++) for (int v = 0; v < 256; v++) { u32 r = 0; for (int i = 0; i < 8; i++) if (v >> i & 1 && 8 * b + i < n) r |= 1u << add(8 * b + i, x); T[x][256 * b + v] = r; }
                for (int j = 0; j <= h; j++) dp[1][j] = j < 2; el[0] = 0; go(1, 1);
            }
        }
        printf("m=%d h=%d: orders %d to %d, %d groups, %ld nodes, %ld sets with at most %d sums, all of them full cosets: %s\n", m, h, m, top, groups, nodes, found, 2 * m - 3, bad ? "NO" : "yes"); fflush(stdout);
    }
    puts(bad ? "GAP FAILED" : "GAP PASSED"); return bad != 0;
}
