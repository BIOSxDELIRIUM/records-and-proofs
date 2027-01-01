// Optional check for the note "Four out of fourteen": dim(Z_n,m) for all m, exhaustive over all 2^n subsets.
// Prints every pair (n,m) with dim(Z_n,m) != floor(log2 m).   Build and run:  c++ -O3 -o dimension dimension.cpp && ./dimension 24   (a few seconds)
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef unsigned U; typedef unsigned long long L;
static int n; static std::vector<unsigned char> f;
static L rot(L s, int k) { return ((s << k) | (s >> (n - k))) & ((1ULL << n) - 1); }
static void go(int i, U mask, L sums, int k) { f[mask] = k; for (int x = i; x < n; x++) { L r = rot(sums, x); if (!(r & sums)) go(x + 1, mask | 1u << x, r | sums, k + 1); } }
int main(int c, char** v) {
  int hi = c > 1 ? atoi(v[1]) : 22;
  for (n = 2; n <= hi; n++) {
    f.assign(1u << n, 0); go(1, 0, 1, 0);
    for (int b = 0; b < n; b++) for (U m = 0; m < (1u << n); m++) if (m >> b & 1 && f[m ^ 1u << b] > f[m]) f[m] = f[m ^ 1u << b];
    std::vector<int> best(n + 1, 99); for (U m = 0; m < (1u << n); m++) { int p = __builtin_popcount(m); if (f[m] < best[p]) best[p] = f[m]; }
    for (int m = 1; m <= n; m++) { int l = 31 - __builtin_clz(m); if (best[m] != l) printf("n=%d m=%d: dimension %d, conjecture %d\n", n, m, best[m], l); }
  }
  printf("all n <= %d done\n", hi);
}
