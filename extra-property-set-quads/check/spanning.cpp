// All subsets of F_3^3: the largest number of lines among n points that do not lie in a plane, compared with the best for n - 1 points.
// For n <= 9 the smallest dimension is 2, so these sets span one dimension too many. With an argument: writes n and the best for n = 0..27 to that file.
#include <cstdint>
#include <cstdio>
#include <vector>
int third(int a, int b) { int r = 0, p = 1; for (int i = 0; i < 3; i++) { r += (6 - a % 3 - b % 3) % 3 * p; p *= 3; a /= 3; b /= 3; } return r; }
int main(int argc, char **argv) {
    static uint32_t pair[27][13]; for (int p = 0; p < 27; p++) { int k = 0; for (int a = 0; a < 27; a++) { int b = third(a, p); if (a != p && a < b) pair[p][k++] = 1u << a | 1u << b; } }
    std::vector<uint32_t> planes; for (int u = 1; u < 27; u++) for (int c = 0; c < 3; c++) { uint32_t m = 0; for (int x = 0; x < 27; x++) if ((u % 3 * (x % 3) + u / 3 % 3 * (x / 3 % 3) + u / 9 * (x / 9)) % 3 == c) m |= 1u << x; bool is = false; for (uint32_t q : planes) is |= q == m; if (!is) planes.push_back(m); }
    if (planes.size() != 39) return 1;
    uint32_t S = 0; int n = 0, L = 0, best[28] = {}, span[28]; for (int &x : span) x = -1;
    for (uint32_t i = 1; i < 1u << 27; i++) {
        int p = __builtin_ctz(i), d = 0; for (int k = 0; k < 13; k++) d += (S & pair[p][k]) == pair[p][k];
        if (S >> p & 1) { L -= d; n--; } else { L += d; n++; } S ^= 1u << p; if (L > best[n]) best[n] = L;
        if (n <= 9 && L > span[n]) { bool flat = false; for (uint32_t q : planes) if (!(S & ~q)) { flat = true; break; } if (!flat) span[n] = L; }
    }
    bool ok = true; for (int m = 4; m <= 9; m++) { printf("%d points: at most %d lines, not in a plane at most %d, and %d points at most %d\n", m, best[m], span[m], m - 1, best[m - 1]); ok &= m == 4 ? span[m] <= best[m - 1] : span[m] == best[m - 1]; }
    if (argc > 1) { FILE *f = fopen(argv[1], "w"); if (!f) return 1; for (int m = 0; m <= 27; m++) fprintf(f, "%d %d\n", m, best[m]); fclose(f); }
    puts(ok ? "SPANNING SETS PASSED" : "FAILED"); return !ok;
}
