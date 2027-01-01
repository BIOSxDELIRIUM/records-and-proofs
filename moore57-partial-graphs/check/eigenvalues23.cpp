// Second, independent check of a partial Moore graph. Knows nothing about the group.
// Input file: t, then for every pair of branches g < h a line "g h p_0 ... p_55": leaf x of branch g is joined to leaf p_x of branch h.
// 1. perfect matchings, no triangle, no 4-cycle: direct count of common neighbours;
// 2. -8 < H < 7 on functions with zero sum on every branch: integer proof. q^2*M = L*L^T + R with an integer L and a strictly
//    diagonally dominant R with positive diagonal, where M = 7I - H + (all ones) or M = 8I + H + (ones inside branches);
//    the added matrices vanish on the functions in question;
// 3. all possible new leaves: transversal cliques of the graph of free pairs, through each of the 56 leaves of branch 0.
// Build: g++ -O3 -std=c++17 -o eigenvalues23 eigenvalues23.cpp      Run: ./eigenvalues23 file [expected number of new leaves]
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <cstdint>
using namespace std; typedef __int128 I; typedef uint64_t u64;
const int M = 56; int t, N; vector<vector<int>> A; vector<int8_t> D;
static u64 fr[60][56][60]; u64 nodes = 0, cliques = 0;
static bool inequality(int side) {
  const double eps = 0.004; const int64_t q = 1ll << 32; vector<double> L((size_t)N * N, 0.0);
  auto m = [&](int i, int j) -> int { int d = D[(size_t)i * N + j]; return side == 0 ? (i == j ? 7 : 0) - d + 1 : (i == j ? 8 : 0) + d + (i / M == j / M ? 1 : 0); };
  for (int i = 0; i < N; i++) for (int j = 0; j <= i; j++) {
    double s = m(i, j) - (i == j ? eps : 0); const double *a = &L[(size_t)i * N], *b = &L[(size_t)j * N];
    for (int k = 0; k < j; k++) s -= a[k] * b[k];
    if (i == j) { if (s <= 0) return false; L[(size_t)i * N + j] = sqrt(s); } else L[(size_t)i * N + j] = s / L[(size_t)j * N + j]; }
  vector<int64_t> Z((size_t)N * N, 0); for (size_t k = 0; k < Z.size(); k++) Z[k] = llround(L[k] * q);
  vector<I> off(N, 0), dg(N, 0);
  for (int i = 0; i < N; i++) for (int j = 0; j <= i; j++) {
    I s = (I)q * q * m(i, j); const int64_t *a = &Z[(size_t)i * N], *b = &Z[(size_t)j * N];
    for (int k = 0; k <= j; k++) s -= (I)a[k] * b[k];
    if (i == j) dg[i] = s; else { I x = s < 0 ? -s : s; off[i] += x; off[j] += x; } }
  for (int i = 0; i < N; i++) if (!(dg[i] > off[i])) return false;
  return true; }
static void rec(const u64 *dom, u64 left) {
  nodes++; if (!left) { cliques++; return; } int by = -1, bc = 99;
  for (u64 L = left; L; L &= L - 1) { int y = __builtin_ctzll(L), c = __builtin_popcountll(dom[y]); if (c < bc) bc = c, by = y; }
  if (!bc) return; u64 rest = left & ~(1ull << by);
  for (u64 S = dom[by]; S; S &= S - 1) { int i = __builtin_ctzll(S); u64 nd[60]; bool ok = true;
    for (u64 L = rest; L; L &= L - 1) { int y = __builtin_ctzll(L); nd[y] = dom[y] & fr[by][i][y]; if (!nd[y]) { ok = false; break; } }
    if (ok) rec(nd, rest); } }
int main(int c, char **v) {
  FILE *f = fopen(v[1], "r"); if (!f || fscanf(f, "%d", &t) != 1) return 1; N = M * t; A.resize(N); D.assign((size_t)N * N, 0); int pairs = 0, g, h;
  while (fscanf(f, "%d %d", &g, &h) == 2) { if (!(0 <= g && g < h && h < t)) return puts("bad pair"), 1; vector<char> used(M, 0);
    for (int x = 0; x < M; x++) { int p; if (fscanf(f, "%d", &p) != 1 || p < 0 || p >= M || used[p]) return puts("not a permutation"), 1; used[p] = 1;
      int a = g * M + x, b = h * M + p; if (D[(size_t)a * N + b]) return puts("repeated pair"), 1; D[(size_t)a * N + b] = D[(size_t)b * N + a] = 1; A[a].push_back(b); A[b].push_back(a); } pairs++; }
  if (pairs != t * (t - 1) / 2) return puts("missing pairs"), 1; for (auto &a : A) if ((int)a.size() != t - 1) return puts("degree"), 1;
  vector<int> cnt(N); for (int u = 0; u < N; u++) { for (int &x : cnt) x = 0; for (int w : A[u]) for (int z : A[w]) if (z != u) cnt[z]++;
    for (int y = 0; y < t; y++) fr[u / M][u % M][y] = 0;
    for (int z = 0; z < N; z++) { bool adj = D[(size_t)u * N + z]; if (cnt[z] > 1 || (cnt[z] && adj) || (cnt[z] && z / M == u / M)) return puts("short cycle"), 1; if (!cnt[z] && !adj && z / M != u / M) fr[u / M][u % M][z / M] |= 1ull << (z % M); } }
  printf("%s: %d leaves, %d branches, perfect matchings, no triangle, no 4-cycle: ok\n", v[1], N, t);
  for (int s = 0; s < 2; s++) { bool ok = inequality(s); printf("  %s: %s\n", s ? "H + 8 > 0" : "7 - H > 0", ok ? "proved in integers" : "FAILED"); if (!ok) return 1; }
  for (int i = 0; i < M; i++) { u64 dom[60]; for (int y = 0; y < t; y++) dom[y] = fr[0][i][y]; rec(dom, ((1ull << t) - 1) & ~1ull); }
  printf("  possible new leaves (all 56 leaves of branch 0): %llu, %llu nodes\n", (unsigned long long)cliques, (unsigned long long)nodes);
  if (c > 2 && cliques != strtoull(v[2], 0, 10)) return puts("SECOND CHECK FAILED"), 1; puts("SECOND CHECK PASSED"); return 0; }
