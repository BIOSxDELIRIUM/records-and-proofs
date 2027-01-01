// The largest number of lines among n points of F_3^3 for every n, by looking at all 2^27 subsets in Gray code order.
// The number of lines changes by the number of lines through the switched point whose other two points are present. Writes n f(n).
#include <cstdint>
#include <cstdio>
int third(int a, int b) { int r = 0, p = 1; for (int i = 0; i < 3; i++) { r += (6 - a % 3 - b % 3) % 3 * p; p *= 3; a /= 3; b /= 3; } return r; }
int main() {
    static uint32_t pair[27][13]; static int best[28]; static uint64_t sets[28], lines[28];
    for (int p = 0; p < 27; p++) { int k = 0; for (int a = 0; a < 27; a++) { int b = third(a, p); if (a != p && a < b) pair[p][k++] = 1u << a | 1u << b; } if (k != 13) return 1; }
    uint32_t S = 0; int n = 0, L = 0; sets[0] = 1;
    for (uint32_t i = 1; i < 1u << 27; i++) {
        int p = __builtin_ctz(i), d = 0; for (int k = 0; k < 13; k++) d += (S & pair[p][k]) == pair[p][k];
        if (S >> p & 1) { L -= d; n--; } else { L += d; n++; } S ^= 1u << p;
        sets[n]++; lines[n] += L; if (L > best[n]) best[n] = L;
    }
    // check: C(27, n) sets of every size, and 117 C(24, n - 3) incidences of lines and sets
    uint64_t c = 1; for (int m = 0; m <= 27; m++) { if (sets[m] != c) return 1; c = c * (27 - m) / (m + 1); }
    c = 117; for (int m = 3; m <= 27; m++) { if (lines[m] != c) return 1; c = c * (27 - m) / (m - 2); }
    for (int m = 0; m <= 27; m++) printf("%d %d\n", m, best[m]);
}
