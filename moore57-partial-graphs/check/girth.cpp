// Girth and degrees of a graph given as "n m" and m lines "a b". Breadth-first search from every vertex; knows nothing about the origin of the file.
// Usage: girth file expected_edges [tree]   With "tree" it also checks that vertex 0 has the 57 neighbours 1..57 and that these have
// 56 further neighbours each, 3192 different ones, that is, the graph contains the whole tree of radius two of a Moore graph of degree 57.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <vector>
#include <algorithm>
using namespace std;
int main(int c, char **v) {
  FILE *f = c > 2 ? fopen(v[1], "r") : 0; int n, m, a, b; if (!f || fscanf(f, "%d %d", &n, &m) != 2) return puts("no file"), 1;
  vector<vector<int>> g(n); set<pair<int, int>> E;
  while (fscanf(f, "%d %d", &a, &b) == 2) {
    if (a == b || a < 0 || b < 0 || a >= n || b >= n || !E.insert({min(a, b), max(a, b)}).second) return puts("loop, repeated edge or wrong number"), 1;
    g[a].push_back(b); g[b].push_back(a); }
  int girth = 1 << 30;
  for (int s = 0; s < n; s++) { vector<int> d(n, -1), p(n, -1), q = {s}; d[s] = 0;
    for (size_t i = 0; i < q.size(); i++) { int u = q[i]; if (2 * d[u] >= girth) break;
      for (int w : g[u]) if (d[w] < 0) d[w] = d[u] + 1, p[w] = u, q.push_back(w); else if (p[u] != w) girth = min(girth, d[u] + d[w] + 1); } }
  map<int, int> h; for (auto &x : g) h[x.size()]++; printf("%d vertices, %zu edges, girth %d, degrees (degree:number)", n, E.size(), girth);
  for (auto &x : h) printf(" %d:%d", x.first, x.second); puts("");
  bool ok = n == 3250 && (int)E.size() == m && m == atoi(v[2]) && girth == 5 && h.rbegin()->first <= 57;
  if (c > 3 && !strcmp(v[3], "tree")) { set<int> N(g[0].begin(), g[0].end()), all; bool t = N.size() == 57 && *N.begin() == 1 && *N.rbegin() == 57;
    for (int k = 1; t && k <= 57; k++) { if (g[k].size() != 57) t = false; for (int w : g[k]) if (w) { if (w <= 57) t = false; all.insert(w); } }
    t = t && all.size() == 3192; puts(t ? "contains the whole tree: root, 57 neighbours, 3192 further neighbours" : "TREE MISSING"); ok = ok && t; }
  puts(ok ? "GIRTH CHECK PASSED" : "GIRTH CHECK FAILED"); return !ok; }
