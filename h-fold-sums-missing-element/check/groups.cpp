// Optional check for the note "One in h": Theorems 1 and 2 against an exhaustive search in larger groups.
// For every abelian group G of order lo..hi, 2 <= h <= hmax and every t in G (up to equivalence) the program finds
//   max { |A| : no sum of h elements of A, repetition allowed, is t }
// by a depth-first search over all subsets and compares it with W_t(G,h) = max over subgroups L of |L| * ceil(([G:L]-N)/h),
// N = number of x in G/L with hx = t+L. All subgroups are listed directly.
// Equivalence of t: if t and t' lie in the same sets hG+L for all subgroups L, then t' + hG = u(t + hG) for some u prime to |G|,
// and A -> uA + y carries one problem to the other. So one t per pattern is enough.
// Build and run:  c++ -O3 -o groups groups.cpp && ./groups 2 36 12     (about half a minute; order at most 64)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <vector>
typedef unsigned long long U; typedef std::vector<int> VI;
static int n; static VI T; static std::vector<VI> add_; static U tab[64][8][256];
static U shift(U S, int x) { U r = 0; for (int b = 0; b * 8 < n; b++) r |= tab[x][b][(S >> (8 * b)) & 255]; return r; }
static int times(int h, int x) { int r = 0; for (int i = 0; i < h; i++) r = add_[r][x]; return r; }
static void build() {
  n = 1; for (int m : T) n *= m;
  add_.assign(n, VI(n)); std::vector<VI> E(n, VI(T.size()));
  for (int i = 0; i < n; i++) { int k = i; for (size_t j = 0; j < T.size(); j++) { E[i][j] = k % T[j]; k /= T[j]; } }
  for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) { int r = 0; for (int j = (int)T.size() - 1; j >= 0; j--) r = r * T[j] + (E[a][j] + E[b][j]) % T[j]; add_[a][b] = r; }
  for (int x = 0; x < n; x++) for (int b = 0; b * 8 < n; b++) for (int m = 0; m < 256; m++) { U r = 0; for (int i = 0; i < 8; i++) if ((m >> i & 1) && 8 * b + i < n) r |= 1ULL << add_[8 * b + i][x]; tab[x][b][m] = r; }
}
static std::vector<U> subgroups() {
  std::set<U> S{1ULL}; std::vector<U> q{1ULL};
  for (size_t i = 0; i < q.size(); i++) for (int x = 1; x < n; x++) if (!(q[i] >> x & 1)) { U H = q[i], K = H; for (int y = x; !(H >> y & 1); y = add_[y][x]) K |= shift(H, y); if (S.insert(K).second) q.push_back(K); }
  return q;
}
static int h, best, cap, target; static U L[66][70];   // L[a][j] = j-fold sums of the first a chosen elements
static bool go(int i, int a) {
  if (a > best) best = a;
  if (best > cap) return true;                          // would contradict Theorem 1
  U *M = L[a], *N = L[a + 1];
  for (int x = i; x < n; x++) { if (a + (n - x) <= best) return false; N[0] = M[0]; for (int j = 1; j <= h; j++) N[j] = M[j] | shift(N[j - 1], x); if (N[h] >> target & 1) continue; if (go(x + 1, a + 1)) return true; }
  return false;
}
static void groups(int m, int low, VI cur, std::vector<VI>& out) { if (m == 1) { out.push_back(cur); return; } for (int d = 2; d <= m; d++) if (m % d == 0 && d % low == 0 && (d == m || (m / d) % d == 0)) { VI c = cur; c.push_back(d); groups(m / d, d, c, out); } }
int main(int c, char** v) {
  int lo = c > 1 ? atoi(v[1]) : 2, hi = c > 2 ? atoi(v[2]) : 30, hm = c > 3 ? atoi(v[3]) : 12; long cases = 0, above = 0, below = 0;
  for (int m = lo; m <= hi && m <= 64; m++) {
    std::vector<VI> Gs; groups(m, 1, {}, Gs);
    for (auto& t : Gs) { T = t; build(); auto S = subgroups();
      for (h = 2; h <= hm; h++) { VI hx(n); for (int x = 0; x < n; x++) hx[x] = times(h, x);
        std::map<VI, int> cls;
        for (int tt = 0; tt < n; tt++) { VI key; for (U H : S) { int N = 0; for (int x = 0; x < n; x++) for (int d = 0; d < n; d++) if (add_[d][tt] == hx[x]) { N += H >> d & 1; break; } key.push_back(N / __builtin_popcountll(H)); } cls.emplace(key, tt); }
        for (auto& kv : cls) { int W = 0; for (size_t i = 0; i < S.size(); i++) { int l = __builtin_popcountll(S[i]); W = std::max(W, (n / l - kv.first[i] + h - 1) / h * l); }
          target = kv.second; best = 0; cap = W; for (int j = 0; j <= h; j++) L[0][j] = 0; L[0][0] = 1; go(0, 0); cases++;
          if (best != W) { (best > W ? above : below)++; printf("order %d, type", n); for (int q : T) printf(" %d", q); printf(", h=%d, t=%d: maximum %d, bound %d\n", h, target, best, W); } } } }
  }
  printf("%ld cases (G,h,t), order %d to %d, 2 <= h <= %d: above the bound %ld, below the bound %ld\n", cases, lo, hi, hm, above, below);
  return above > 0;
}
