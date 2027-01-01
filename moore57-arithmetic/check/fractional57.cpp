// The fractional test of Section 5 for the first t branches of the partial Moore graph (t = 17 is read from the weights file).
// Two leaves of different branches are free if they are not adjacent and have no common neighbour among the given leaves.
// In a Moore graph the free pairs are partitioned by sets with one leaf in each branch and all pairs free. The weights file contains integers
// on the free pairs such that every such set has total weight <= 0 while all free pairs together have weight > 0. So no partition exists,
// not even with fractional multiplicities. Weights are constant on orbits of the group of order 56 that fixes every branch; a line "x y z w"
// gives the weight w of the orbit of the pair (leaf 0 of branch x, leaf z of branch y).
// The program rebuilds the graph, finds the 56 automorphisms itself, checks that the orbits cover every free pair exactly once, and lists ALL sets
// through leaf 0 of branch 0. The group is regular on the leaves of branch 0, so this covers all sets.
// Build: g++ -O3 -std=c++17 -o fractional57 fractional57.cpp     Run: ./fractional57 matchings weights
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
using namespace std; typedef uint64_t u64; const u64 ALL = (1ull << 56) - 1;
int t; static uint8_t m[60][60][56]; static u64 fr[60][56][60]; static int im[56][60][56]; static long W[24][56][24][56]; static bool has[24][56][24][56];
int ch[60]; u64 sets = 0; long best = -(1l << 60);
static void rec(const u64 *dom, u64 left, long sum) {
  if (!left) { sets++; best = max(best, sum); return; } int by = -1, bc = 99;
  for (u64 L = left; L; L &= L - 1) { int y = __builtin_ctzll(L), c = __builtin_popcountll(dom[y]); if (c < bc) bc = c, by = y; }
  if (!bc) return; u64 rest = left & ~(1ull << by), used = ((1ull << t) - 1) & ~left;
  for (u64 D = dom[by]; D; D &= D - 1) { int i = __builtin_ctzll(D); u64 nd[60]; bool ok = true;
    for (u64 L = rest; L; L &= L - 1) { int y = __builtin_ctzll(L); nd[y] = dom[y] & fr[by][i][y]; if (!nd[y]) { ok = false; break; } }
    if (!ok) continue; long s = sum; for (u64 L = used; L; L &= L - 1) { int x = __builtin_ctzll(L); s += W[x][ch[x]][by][i]; }
    ch[by] = i; rec(nd, rest, s); } }
int main(int c, char **v) {
  FILE *f = fopen(v[1], "r"), *g = fopen(v[2], "r"); int T, Q; if (!f || !g || fscanf(f, "%d", &T) != 1 || fscanf(g, "%d %d", &t, &Q) != 2 || t > T || t > 24) return 1;
  int a, b; while (fscanf(f, "%d %d", &a, &b) == 2) for (int i = 0; i < 56; i++) { int p; if (fscanf(f, "%d", &p) != 1) return 1; m[a][b][i] = p; m[b][a][p] = i; }
  long fp = 0; for (int x = 0; x < t; x++) for (int i = 0; i < 56; i++) for (int y = 0; y < t; y++) if (y != x) { u64 u = 1ull << m[x][y][i];
    for (int z = 0; z < t; z++) if (z != x && z != y) { u64 q = 1ull << m[z][y][m[x][z][i]]; if (u & q) return puts("short cycle"), 1; u |= q; }
    fr[x][i][y] = ALL & ~u; fp += __builtin_popcountll(ALL & ~u); }
  for (int s = 0; s < 56; s++) { for (int x = 0; x < t; x++) for (int i = 0; i < 56; i++) im[s][x][i] = -1; im[s][0][0] = s; vector<pair<int, int>> q = {{0, 0}};
    for (size_t k = 0; k < q.size(); k++) { int x = q[k].first, i = q[k].second; for (int y = 0; y < t; y++) if (y != x) { int j = m[x][y][i], h = m[x][y][im[s][x][i]];
      if (im[s][y][j] < 0) im[s][y][j] = h, q.push_back({y, j}); else if (im[s][y][j] != h) return puts("not an automorphism"), 1; } }
    if ((int)q.size() != 56 * t) return puts("not connected"), 1;
    for (int x = 0; x < t; x++) { u64 u = 0; for (int i = 0; i < 56; i++) u |= 1ull << im[s][x][i]; if (u != ALL) return puts("not a permutation"), 1; } }
  long total = 0, covered = 0; for (int k = 0; k < Q; k++) { int x, y, z; long w; if (fscanf(g, "%d %d %d %ld", &x, &y, &z, &w) != 4) return 1; total += w;
    if (!(fr[x][0][y] >> z & 1)) return puts("pair is not free"), 1;
    for (int s = 0; s < 56; s++) { int i = im[s][x][0], j = im[s][y][z]; if (has[x][i][y][j]) return puts("orbits overlap"), 1; has[x][i][y][j] = has[y][j][x][i] = true; W[x][i][y][j] = W[y][j][x][i] = w; covered += 2; } }
  if (covered != fp) return puts("free pairs not covered"), 1;
  u64 dom[60]; for (int y = 0; y < t; y++) dom[y] = fr[0][0][y]; ch[0] = 0; rec(dom, ((1ull << t) - 1) & ~1ull, 0);
  printf("first %d branches: %ld free pairs in %d orbits, %llu sets through leaf (0,0), largest weight of a set %ld, total weight 56 x %ld\n", t, fp / 2, Q, (unsigned long long)sets, best, total);
  bool ok = best <= 0 && total > 0; if (t == 17) ok = ok && Q == 5440 && sets == 1968228 && best == -67 && total == 6825; puts(ok ? "FRACTIONAL TEST: CERTIFICATE VALID, NO PARTITION" : "FRACTIONAL TEST: CERTIFICATE INVALID"); return !ok; }
