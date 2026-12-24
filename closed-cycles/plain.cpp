// Closed labelings of C_n: distinct x_0..x_{n-1} in F_2^d whose edge sums x_i + x_{i+1} are the same set.
// So there is a permutation p with x_i + x_{i+1} + x_{p(i)} = 0. For given p, distinct nonzero x_i exist if and only if the span of the
// vectors e_i + e_{i+1} + e_{p(i)} in F_2^n contains no vector of weight 1 or 2. Plain search over p, no symmetry.
//   g++ -O3 -o plain plain.cpp && ./plain 14          (seven seconds)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std;
static int n; static unsigned long long nodes, sols; static int part, parts, cnt2; static int P[32];
static vector<uint32_t> S[33];   // S[k] = all vectors of the span after k steps
static bool first = true; static unsigned long long limit_print = 3;
static void out(int k) {
  int dim = __builtin_ctz((unsigned)S[k].size());
  if (sols <= limit_print) { printf("  n=%d solution: dimension d=%d, p =", n, n - dim); for (int i = 0; i < n; i++) printf(" %d", P[i]); puts(""); fflush(stdout); }
}
static void go(int i, uint32_t used) {
  nodes++;
  if (i == n) { sols++; out(i); return; }
  if (i == 2 && parts > 1 && (cnt2++ % parts) != part) return;
  uint32_t e = (1u << i) | (1u << ((i + 1) % n));
  for (int q = 0; q < n; q++) {
    if (used >> q & 1 || (e >> q & 1)) continue;
    uint32_t r = e | (1u << q); P[i] = q;
    auto &A = S[i]; auto &B = S[i + 1]; bool in = false;
    for (uint32_t x : A) if (x == r) { in = true; break; }
    if (in) { B = A; go(i + 1, used | (1u << q)); continue; }
    bool ok = true; size_t m = A.size(); B.resize(2 * m);
    for (size_t j = 0; j < m; j++) { uint32_t y = A[j] ^ r; if (__builtin_popcount(y) < 3) { ok = false; break; } B[j] = A[j]; B[m + j] = y; }
    if (ok) go(i + 1, used | (1u << q));
  }
}
int main(int c, char **v) {
  n = atoi(v[1]); part = c > 2 ? atoi(v[2]) : 0; parts = c > 3 ? atoi(v[3]) : 1;
  for (auto &s : S) s.reserve(1 << 14); S[0] = {0}; go(0, 0);
  printf("n=%d part %d of %d: %llu permutations p, %llu nodes\n", n, part, parts, sols, nodes);
}
