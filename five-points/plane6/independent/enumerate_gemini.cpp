// Written by Gemini 4 Neon on 25 December 2026 from the definitions alone; it was not told the number to expect.
// c++ -O2 -std=c++17 -pthread enumerate_gemini.cpp -o enumerate_gemini && ./enumerate_gemini      prints TOTAL 64296
/*
 * Exact enumeration of equivalence classes of plain deck-mate pairs on K6
 * (plus K5 self-test without the plainness conditions P1 and P2).
 *
 * Method overview:
 *
 * 1. Canonical vertex-by-vertex generation of (S_n x S_k)-classes (Phase 1):
 *    Order the m = n*(n-1)/2 edges of K_n in vertex-addition order:
 *      (0,1), (0,2),(1,2), (0,3),(1,3),(2,3), ..., (0,n-1),...,(n-2,n-1).
 *    Define the canonical representative of a pattern class (modulo vertex
 *    permutations S_n and colour renamings S_k) as the lexicographically
 *    smallest edge-colour sequence in this order. Because first-appearance
 *    colour standardization on any prefix depends only on that prefix, every
 *    canonical K_n pattern restricts on vertices 0..m-1 to a canonical K_m
 *    pattern. Extending each canonical K_{m-1} by vertex m-1 in restricted-
 *    growth colour order and testing canonicity via an early-exiting vertex-
 *    by-vertex DFS generates every class exactly once with no global hash
 *    table. Both plainness conditions P1 (no monochromatic K_4) and P2 (for
 *    every u != v and ordered colour pair (a, b), at most two vertices w not
 *    in {u, v} have (col(u,w), col(v,w)) = (a, b)) are hereditary under
 *    induced subgraphs, so P1 is pruned from m >= 4 and P2 from m >= 5.
 *
 * 2. Exact deck canonicalization and grouping (Phase 2a-2b):
 *    For each plain class representative W, its deck D(W) is the multiset of
 *    C(n, 3) unordered colour triples of its triangles. Two plain patterns can
 *    form a mate pair only if their decks are isomorphic under some colour
 *    renaming in S_k. We compute an exact canonical deck D* (and a colour
 *    renaming r with r(D(W)) = D*) using collision-free 1-WL partition
 *    refinement on the k colours of the triangle multi-hypergraph followed by
 *    exact individualization-refinement branching on the smallest non-singleton
 *    cell. We relabel each class representative by r so that deck(W_i) = D*,
 *    and group all plain classes by identical canonical deck D*.
 *
 * 3. Exact algebraic pair-orbit counting via double cosets (Phase 2c):
 *    Fix a canonical deck D* with colour-automorphism group A = Aut(D*) <= S_k
 *    and let W_0, ..., W_{b-1} be the relabelled plain class representatives
 *    in this bucket (all satisfying deck(W_i) = D*). For each i, let
 *      H_i = ColAut(W_i) = { r in S_k : exists p in S_n with r(p(W_i)) = W_i }
 *    be the colour stabilizer of the vertex-isomorphism type [W_i]_{S_n}.
 *    Necessarily H_i <= A, and the set of ALL plain vertex-isomorphism types
 *    having exact deck D* (label for label) is the disjoint union of cosets
 *      X(D*) = union_{i=0}^{b-1} A / H_i.
 *    Two unordered pairs of distinct elements of X(D*) are equivalent under
 *    simultaneous colour renaming (and independent vertex permutations) iff
 *    they lie in the same orbit of A acting on unordered pairs of X(D*).
 *    Thus the exact number of equivalence classes of pairs in bucket D* is:
 *      - For each pair of distinct classes i < j:
 *          |H_i \ A / H_j|  (the number of double cosets of H_i and H_j in A).
 *      - For each single class i (same-class mates via A \ H_i):
 *          (d_i + s_i) / 2, where d_i = |H_i \ A / H_i| - 1 is the number of
 *          non-trivial double cosets and s_i is the number of self-inverse
 *          non-trivial double cosets (H_i a H_i = H_i a^{-1} H_i).
 *    Summing across all canonical deck buckets by colour count k yields the
 *    exact totals.
 */

#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <thread>
#include <utility>
#include <vector>

namespace {

using Perm = std::array<uint8_t, 15>;

struct Pattern {
    uint8_t e[15];
    uint8_t k;
};

struct Deck {
    uint16_t tri[20];
    uint8_t nt;
    uint8_t k;

    bool operator<(const Deck& o) const {
        if (k != o.k) return k < o.k;
        for (int i = 0; i < nt; ++i) {
            if (tri[i] != o.tri[i]) return tri[i] < o.tri[i];
        }
        return false;
    }

    bool operator==(const Deck& o) const {
        if (k != o.k || nt != o.nt) return false;
        for (int i = 0; i < nt; ++i) {
            if (tri[i] != o.tri[i]) return false;
        }
        return true;
    }
};

struct DeckUnpacked {
    uint8_t ta[20];
    uint8_t tb[20];
    uint8_t tc[20];
    uint8_t nt;
    uint8_t k;
};

struct Entry {
    Deck dstar;
    Pattern rel;
    uint8_t discrete_init;
};

inline int edge_idx(int u, int v) {
    if (u > v) std::swap(u, v);
    return (v * (v - 1)) / 2 + u;
}

inline uint16_t pack_tri(uint8_t a, uint8_t b, uint8_t c) {
    if (a > b) std::swap(a, b);
    if (b > c) std::swap(b, c);
    if (a > b) std::swap(a, b);
    return static_cast<uint16_t>((static_cast<uint16_t>(a) << 8) |
                                 (static_cast<uint16_t>(b) << 4) | c);
}

// Check P1 (no monochromatic K4) for all 4-subsets containing the newest vertex n-1.
inline bool check_P1_new_vertex(const uint8_t* e, int n) {
    const int v = n - 1;
    if (v < 3) return true;
    const int base_v = (v * (v - 1)) / 2;
    for (int a = 0; a < v; ++a) {
        const uint8_t c = e[base_v + a];
        for (int b = a + 1; b < v; ++b) {
            if (e[base_v + b] != c) continue;
            if (e[(b * (b - 1)) / 2 + a] != c) continue;
            for (int d = b + 1; d < v; ++d) {
                if (e[base_v + d] == c &&
                    e[(d * (d - 1)) / 2 + a] == c &&
                    e[(d * (d - 1)) / 2 + b] == c) {
                    return false;
                }
            }
        }
    }
    return true;
}

// Check P2 on vertices 0..n-1 (n = 5 or 6): for every pair u < v, no ordered colour
// pair (col(u, w), col(v, w)) occurs >= 3 times among w outside {u, v}.
inline bool check_P2_all(const uint8_t* e, int n) {
    if (n < 5) return true;
    uint8_t adj[6][6];
    for (int i = 0; i < n; ++i) {
        adj[i][i] = 255;
        for (int j = i + 1; j < n; ++j) {
            const uint8_t c = e[(j * (j - 1)) / 2 + i];
            adj[i][j] = c;
            adj[j][i] = c;
        }
    }
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            uint16_t pairs[4];
            int cnt = 0;
            for (int w = 0; w < n; ++w) {
                if (w == u || w == v) continue;
                pairs[cnt++] = static_cast<uint16_t>((static_cast<uint16_t>(adj[u][w]) << 4) | adj[v][w]);
            }
            if (cnt == 3) {
                if (pairs[0] == pairs[1] && pairs[1] == pairs[2]) return false;
            } else {
                const int c0 = 1 + (pairs[1] == pairs[0]) + (pairs[2] == pairs[0]) + (pairs[3] == pairs[0]);
                if (c0 >= 3) return false;
                if (pairs[1] != pairs[0] && pairs[2] == pairs[1] && pairs[3] == pairs[1]) return false;
            }
        }
    }
    return true;
}

// Early-exiting DFS checking whether `e` is lexicographically minimal over S_n x S_k
// in vertex-addition edge order.
bool is_canonical_dfs(const uint8_t* e, const uint8_t adj[6][6], int n,
                      int pos, uint8_t next_c, int* p, uint8_t& used_mask, uint8_t* cmap) {
    if (pos == n) return true;
    const int base = (pos * (pos - 1)) / 2;
    for (int v = 0; v < n; ++v) {
        if (used_mask & (1u << v)) continue;
        p[pos] = v;
        uint8_t assigned[6];
        int n_assigned = 0;
        uint8_t nc = next_c;
        int cmp = 0;
        for (int u = 0; u < pos; ++u) {
            const uint8_t orig_c = adj[p[u]][v];
            uint8_t mapped_c = cmap[orig_c];
            if (mapped_c == 255) {
                mapped_c = nc++;
                cmap[orig_c] = mapped_c;
                assigned[n_assigned++] = orig_c;
            }
            const uint8_t target = e[base + u];
            if (mapped_c != target) {
                cmp = (mapped_c < target) ? -1 : 1;
                break;
            }
        }
        if (cmp == -1) {
            for (int i = 0; i < n_assigned; ++i) cmap[assigned[i]] = 255;
            return false;
        }
        if (cmp == 0) {
            used_mask |= static_cast<uint8_t>(1u << v);
            const bool ok = is_canonical_dfs(e, adj, n, pos + 1, nc, p, used_mask, cmap);
            used_mask &= static_cast<uint8_t>(~(1u << v));
            if (!ok) {
                for (int i = 0; i < n_assigned; ++i) cmap[assigned[i]] = 255;
                return false;
            }
        }
        for (int i = 0; i < n_assigned; ++i) cmap[assigned[i]] = 255;
    }
    return true;
}

bool is_canonical(const uint8_t* e, int n) {
    uint8_t adj[6][6];
    for (int i = 0; i < n; ++i) {
        adj[i][i] = 255;
        for (int j = i + 1; j < n; ++j) {
            const uint8_t c = e[(j * (j - 1)) / 2 + i];
            adj[i][j] = c;
            adj[j][i] = c;
        }
    }
    int p[6];
    uint8_t used_mask = 0;
    uint8_t cmap[16];
    for (int i = 0; i < 16; ++i) cmap[i] = 255;
    return is_canonical_dfs(e, adj, n, 0, 0, p, used_mask, cmap);
}

void extend_pattern_rec(Pattern& cpat, int m, int base, int u, uint8_t cur_k,
                        bool enforce_plain, std::vector<Pattern>& out) {
    if (u == m - 1) {
        if (enforce_plain) {
            if (!check_P1_new_vertex(cpat.e, m)) return;
            if (m >= 5 && !check_P2_all(cpat.e, m)) return;
        }
        if (is_canonical(cpat.e, m)) {
            cpat.k = cur_k;
            out.push_back(cpat);
        }
        return;
    }
    for (uint8_t c = 0; c <= cur_k; ++c) {
        cpat.e[base + u] = c;
        extend_pattern_rec(cpat, m, base, u + 1, (c == cur_k) ? static_cast<uint8_t>(cur_k + 1) : cur_k,
                           enforce_plain, out);
    }
}

std::vector<Pattern> generate_classes(int n, bool enforce_plain, int nthreads) {
    Pattern k2{};
    k2.e[0] = 0;
    k2.k = 1;
    std::vector<Pattern> cur = {k2};

    for (int m = 3; m <= n; ++m) {
        const int base = ((m - 1) * (m - 2)) / 2;
        const int nt = std::min<int>(nthreads, std::max<int>(1, static_cast<int>(cur.size())));
        std::vector<std::vector<Pattern>> local_out(nt);
        std::atomic<std::size_t> next_idx{0};

        std::vector<std::thread> threads;
        threads.reserve(nt);
        for (int t = 0; t < nt; ++t) {
            threads.emplace_back([&, t]() {
                Pattern cpat;
                while (true) {
                    const std::size_t idx = next_idx.fetch_add(1, std::memory_order_relaxed);
                    if (idx >= cur.size()) break;
                    cpat = cur[idx];
                    extend_pattern_rec(cpat, m, base, 0, cpat.k, enforce_plain, local_out[t]);
                }
            });
        }
        for (auto& th : threads) th.join();

        std::size_t total_sz = 0;
        for (int t = 0; t < nt; ++t) total_sz += local_out[t].size();
        cur.clear();
        cur.reserve(total_sz);
        for (int t = 0; t < nt; ++t) {
            cur.insert(cur.end(), local_out[t].begin(), local_out[t].end());
        }
    }
    return cur;
}

Deck compute_deck(const Pattern& pat, int n) {
    Deck d{};
    d.k = pat.k;
    int idx = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            for (int l = j + 1; l < n; ++l) {
                d.tri[idx++] = pack_tri(pat.e[edge_idx(i, j)],
                                        pat.e[edge_idx(i, l)],
                                        pat.e[edge_idx(j, l)]);
            }
        }
    }
    d.nt = static_cast<uint8_t>(idx);
    std::sort(d.tri, d.tri + d.nt);
    return d;
}

Deck apply_perm_to_deck(const Deck& d, const uint8_t* perm) {
    Deck r{};
    r.k = d.k;
    r.nt = d.nt;
    for (int i = 0; i < d.nt; ++i) {
        const uint8_t a = perm[(d.tri[i] >> 8) & 15];
        const uint8_t b = perm[(d.tri[i] >> 4) & 15];
        const uint8_t c = perm[d.tri[i] & 15];
        r.tri[i] = pack_tri(a, b, c);
    }
    std::sort(r.tri, r.tri + r.nt);
    return r;
}

DeckUnpacked unpack_deck(const Deck& d) {
    DeckUnpacked u{};
    u.nt = d.nt;
    u.k = d.k;
    for (int i = 0; i < d.nt; ++i) {
        u.ta[i] = static_cast<uint8_t>((d.tri[i] >> 8) & 15);
        u.tb[i] = static_cast<uint8_t>((d.tri[i] >> 4) & 15);
        u.tc[i] = static_cast<uint8_t>(d.tri[i] & 15);
    }
    return u;
}

struct ColourProfile {
    uint8_t old_c;
    uint8_t color;
    uint8_t cnt;
    uint16_t items[20];

    bool same_as(const ColourProfile& o) const {
        if (old_c != o.old_c || cnt != o.cnt) return false;
        for (int i = 0; i < cnt; ++i) {
            if (items[i] != o.items[i]) return false;
        }
        return true;
    }

    bool operator<(const ColourProfile& o) const {
        if (old_c != o.old_c) return old_c < o.old_c;
        if (cnt != o.cnt) return cnt < o.cnt;
        for (int i = 0; i < cnt; ++i) {
            if (items[i] != o.items[i]) return items[i] < o.items[i];
        }
        return false;
    }
};

// Exact collision-free 1-WL partition refinement on the k colours of a deck.
// `cls[c]` holds the ordered class ID of colour c in 0..num_classes-1.
int refine_deck_partition(const DeckUnpacked& u, uint8_t* cls) {
    const int k = u.k;
    const int nt = u.nt;
    int cur_classes = 0;
    for (int c = 0; c < k; ++c) {
        if (cls[c] + 1 > cur_classes) cur_classes = cls[c] + 1;
    }

    ColourProfile profs[15];
    while (cur_classes < k) {
        for (int c = 0; c < k; ++c) {
            profs[c].old_c = cls[c];
            profs[c].color = static_cast<uint8_t>(c);
            profs[c].cnt = 0;
        }
        for (int i = 0; i < nt; ++i) {
            const uint8_t a = u.ta[i], b = u.tb[i], c = u.tc[i];
            const uint8_t ca = cls[a], cb = cls[b], cc = cls[c];
            if (a == b && b == c) {
                profs[a].items[profs[a].cnt++] = static_cast<uint16_t>((31u << 5) | 31u);
            } else if (a == b) {
                profs[a].items[profs[a].cnt++] = static_cast<uint16_t>((31u << 5) | cc);
                profs[c].items[profs[c].cnt++] = static_cast<uint16_t>((static_cast<uint16_t>(ca) << 5) | ca);
            } else if (b == c) {
                profs[b].items[profs[b].cnt++] = static_cast<uint16_t>((31u << 5) | ca);
                profs[a].items[profs[a].cnt++] = static_cast<uint16_t>((static_cast<uint16_t>(cb) << 5) | cb);
            } else {
                const uint16_t pbc = (cb <= cc) ? static_cast<uint16_t>((static_cast<uint16_t>(cb) << 5) | cc)
                                                : static_cast<uint16_t>((static_cast<uint16_t>(cc) << 5) | cb);
                const uint16_t pac = (ca <= cc) ? static_cast<uint16_t>((static_cast<uint16_t>(ca) << 5) | cc)
                                                : static_cast<uint16_t>((static_cast<uint16_t>(cc) << 5) | ca);
                const uint16_t pab = (ca <= cb) ? static_cast<uint16_t>((static_cast<uint16_t>(ca) << 5) | cb)
                                                : static_cast<uint16_t>((static_cast<uint16_t>(cb) << 5) | ca);
                profs[a].items[profs[a].cnt++] = pbc;
                profs[b].items[profs[b].cnt++] = pac;
                profs[c].items[profs[c].cnt++] = pab;
            }
        }
        for (int c = 0; c < k; ++c) {
            uint16_t* arr = profs[c].items;
            const int len = profs[c].cnt;
            for (int i = 1; i < len; ++i) {
                const uint16_t key = arr[i];
                int j = i - 1;
                while (j >= 0 && arr[j] > key) {
                    arr[j + 1] = arr[j];
                    --j;
                }
                arr[j + 1] = key;
            }
        }
        std::sort(profs, profs + k);
        int new_classes = 0;
        for (int i = 0; i < k; ++i) {
            if (i > 0 && !profs[i].same_as(profs[i - 1])) ++new_classes;
            cls[profs[i].color] = static_cast<uint8_t>(new_classes);
        }
        ++new_classes;
        if (new_classes == cur_classes) break;
        cur_classes = new_classes;
    }
    return cur_classes;
}

void canon_deck_dfs(const Deck& d, const DeckUnpacked& u, const uint8_t* cur_cls, int cur_nc,
                    bool& has_best, Deck& best_deck, Perm& best_perm) {
    const int k = d.k;
    if (cur_nc == k) {
        const Deck cand = apply_perm_to_deck(d, cur_cls);
        if (!has_best || cand < best_deck) {
            has_best = true;
            best_deck = cand;
            for (int c = 0; c < k; ++c) best_perm[c] = cur_cls[c];
        }
        return;
    }
    int counts[15] = {};
    for (int c = 0; c < k; ++c) counts[cur_cls[c]]++;
    int best_cell = -1;
    int best_sz = 100;
    for (int id = 0; id < cur_nc; ++id) {
        if (counts[id] > 1 && counts[id] < best_sz) {
            best_sz = counts[id];
            best_cell = id;
        }
    }
    for (int c = 0; c < k; ++c) {
        if (cur_cls[c] != best_cell) continue;
        uint8_t nxt[15];
        for (int x = 0; x < k; ++x) {
            if (cur_cls[x] < best_cell) nxt[x] = cur_cls[x];
            else if (cur_cls[x] > best_cell) nxt[x] = static_cast<uint8_t>(cur_cls[x] + 1);
            else nxt[x] = static_cast<uint8_t>((x == c) ? best_cell : (best_cell + 1));
        }
        const int nxt_nc = refine_deck_partition(u, nxt);
        canon_deck_dfs(d, u, nxt, nxt_nc, has_best, best_deck, best_perm);
    }
}

std::pair<Deck, Perm> canonicalize_deck(const Deck& d, bool& discrete_init) {
    const int k = d.k;
    const DeckUnpacked u = unpack_deck(d);
    uint8_t cls[15] = {};
    const int nc = refine_deck_partition(u, cls);
    if (nc == k) {
        discrete_init = true;
        Perm perm{};
        for (int c = 0; c < k; ++c) perm[c] = cls[c];
        return {apply_perm_to_deck(d, perm.data()), perm};
    }
    discrete_init = false;
    bool has_best = false;
    Deck best_deck{};
    Perm best_perm{};
    canon_deck_dfs(d, u, cls, nc, has_best, best_deck, best_perm);
    return {best_deck, best_perm};
}

void deck_aut_dfs(const Deck& d, const DeckUnpacked& u,
                  const uint8_t* ref_cls, const uint8_t* cur_cls, int cur_nc,
                  std::vector<Perm>& auts) {
    const int k = d.k;
    if (cur_nc == k) {
        uint8_t inv_ref[15];
        for (int y = 0; y < k; ++y) inv_ref[ref_cls[y]] = static_cast<uint8_t>(y);
        Perm p{};
        for (int x = 0; x < k; ++x) p[x] = inv_ref[cur_cls[x]];
        if (apply_perm_to_deck(d, p.data()) == d) {
            auts.push_back(p);
        }
        return;
    }
    int counts[15] = {};
    for (int c = 0; c < k; ++c) counts[ref_cls[c]]++;
    int best_cell = -1;
    int best_sz = 100;
    for (int id = 0; id < cur_nc; ++id) {
        if (counts[id] > 1 && counts[id] < best_sz) {
            best_sz = counts[id];
            best_cell = id;
        }
    }
    int c0 = -1;
    for (int c = 0; c < k; ++c) {
        if (ref_cls[c] == best_cell) {
            c0 = c;
            break;
        }
    }
    uint8_t nxt_ref[15];
    for (int x = 0; x < k; ++x) {
        if (ref_cls[x] < best_cell) nxt_ref[x] = ref_cls[x];
        else if (ref_cls[x] > best_cell) nxt_ref[x] = static_cast<uint8_t>(ref_cls[x] + 1);
        else nxt_ref[x] = static_cast<uint8_t>((x == c0) ? best_cell : (best_cell + 1));
    }
    const int ref_nc = refine_deck_partition(u, nxt_ref);
    int ref_sizes[15] = {};
    for (int x = 0; x < k; ++x) ref_sizes[nxt_ref[x]]++;

    for (int c = 0; c < k; ++c) {
        if (cur_cls[c] != best_cell) continue;
        uint8_t nxt_cur[15];
        for (int x = 0; x < k; ++x) {
            if (cur_cls[x] < best_cell) nxt_cur[x] = cur_cls[x];
            else if (cur_cls[x] > best_cell) nxt_cur[x] = static_cast<uint8_t>(cur_cls[x] + 1);
            else nxt_cur[x] = static_cast<uint8_t>((x == c) ? best_cell : (best_cell + 1));
        }
        const int cur_nc2 = refine_deck_partition(u, nxt_cur);
        if (cur_nc2 != ref_nc) continue;
        int cur_sizes[15] = {};
        for (int x = 0; x < k; ++x) cur_sizes[nxt_cur[x]]++;
        bool ok = true;
        for (int id = 0; id < ref_nc; ++id) {
            if (cur_sizes[id] != ref_sizes[id]) {
                ok = false;
                break;
            }
        }
        if (ok) deck_aut_dfs(d, u, nxt_ref, nxt_cur, ref_nc, auts);
    }
}

std::vector<Perm> compute_deck_aut(const Deck& d) {
    const DeckUnpacked u = unpack_deck(d);
    uint8_t cls[15] = {};
    const int nc = refine_deck_partition(u, cls);
    std::vector<Perm> auts;
    deck_aut_dfs(d, u, cls, cls, nc, auts);
    return auts;
}

// Compute ColAut(W) = { r in S_k : exists p in S_n with r(p(W)) == W }.
std::vector<Perm> compute_col_aut(const Pattern& pat, int n) {
    const int k = pat.k;
    uint8_t adj[6][6];
    for (int i = 0; i < n; ++i) {
        adj[i][i] = 255;
        for (int j = i + 1; j < n; ++j) {
            const uint8_t c = pat.e[(j * (j - 1)) / 2 + i];
            adj[i][j] = c;
            adj[j][i] = c;
        }
    }
    std::set<Perm> unique_r;
    int p[6] = {0, 1, 2, 3, 4, 5};
    do {
        uint8_t r[15], inv[15];
        for (int i = 0; i < k; ++i) {
            r[i] = 255;
            inv[i] = 255;
        }
        bool ok = true;
        for (int v = 1; v < n && ok; ++v) {
            const int base = (v * (v - 1)) / 2;
            for (int u = 0; u < v; ++u) {
                const uint8_t src = adj[p[u]][p[v]];
                const uint8_t dst = pat.e[base + u];
                if (r[src] == 255) {
                    if (inv[dst] != 255) {
                        ok = false;
                        break;
                    }
                    r[src] = dst;
                    inv[dst] = src;
                } else if (r[src] != dst) {
                    ok = false;
                    break;
                }
            }
        }
        if (ok) {
            Perm rp{};
            for (int i = 0; i < k; ++i) rp[i] = r[i];
            unique_r.insert(rp);
        }
    } while (std::next_permutation(p, p + n));
    return std::vector<Perm>(unique_r.begin(), unique_r.end());
}

inline Perm compose_perm(const Perm& a, const Perm& b, int k) {
    Perm r{};
    for (int i = 0; i < k; ++i) r[i] = a[b[i]];
    return r;
}

inline Perm invert_perm(const Perm& a, int k) {
    Perm r{};
    for (int i = 0; i < k; ++i) r[a[i]] = static_cast<uint8_t>(i);
    return r;
}

void solve_and_print(int n, bool enforce_plain, const std::string& label, int nthreads) {
    const std::vector<Pattern> classes = generate_classes(n, enforce_plain, nthreads);
    const int m_edges = (n * (n - 1)) / 2;

    std::vector<Entry> entries(classes.size());
    {
        std::atomic<std::size_t> next_i{0};
        std::vector<std::thread> threads;
        threads.reserve(nthreads);
        for (int t = 0; t < nthreads; ++t) {
            threads.emplace_back([&]() {
                while (true) {
                    const std::size_t start = next_i.fetch_add(1024, std::memory_order_relaxed);
                    if (start >= classes.size()) break;
                    const std::size_t end = std::min(classes.size(), start + 1024);
                    for (std::size_t i = start; i < end; ++i) {
                        const Deck d = compute_deck(classes[i], n);
                        bool disc = false;
                        const auto res = canonicalize_deck(d, disc);
                        Pattern rel = classes[i];
                        for (int e = 0; e < m_edges; ++e) rel.e[e] = res.second[classes[i].e[e]];
                        entries[i] = {res.first, rel, static_cast<uint8_t>(disc)};
                    }
                }
            });
        }
        for (auto& th : threads) th.join();
    }

    std::sort(entries.begin(), entries.end(), [](const Entry& a, const Entry& b) {
        return a.dstar < b.dstar;
    });

    std::vector<std::pair<std::size_t, std::size_t>> ranges;
    for (std::size_t i = 0; i < entries.size(); ) {
        std::size_t j = i + 1;
        while (j < entries.size() && entries[j].dstar == entries[i].dstar) ++j;
        if (j - i > 1 || !entries[i].discrete_init) {
            ranges.emplace_back(i, j);
        }
        i = j;
    }

    std::vector<std::array<uint64_t, 16>> local_counts(nthreads);
    for (auto& arr : local_counts) arr.fill(0);

    {
        std::atomic<std::size_t> next_b{0};
        std::vector<std::thread> threads;
        threads.reserve(nthreads);
        for (int t = 0; t < nthreads; ++t) {
            threads.emplace_back([&, t]() {
                while (true) {
                    const std::size_t bi = next_b.fetch_add(64, std::memory_order_relaxed);
                    if (bi >= ranges.size()) break;
                    const std::size_t bend = std::min(ranges.size(), bi + 64);
                    for (std::size_t b = bi; b < bend; ++b) {
                        const std::size_t l = ranges[b].first;
                        const std::size_t r = ranges[b].second;
                        const std::size_t nb = r - l;
                        const Deck& dstar = entries[l].dstar;
                        const int k = dstar.k;

                        std::vector<Perm> A;
                        if (entries[l].discrete_init) {
                            Perm id{};
                            for (int c = 0; c < k; ++c) id[c] = static_cast<uint8_t>(c);
                            A.push_back(id);
                        } else {
                            A = compute_deck_aut(dstar);
                            std::sort(A.begin(), A.end());
                        }
                        const std::size_t na = A.size();
                        if (nb == 1 && na == 1) continue;

                        if (na == 1) {
                            local_counts[t][k] += static_cast<uint64_t>(nb) * (nb - 1) / 2;
                            continue;
                        }

                        auto find_idx = [&](const Perm& p) -> int {
                            auto it = std::lower_bound(A.begin(), A.end(), p);
                            return static_cast<int>(it - A.begin());
                        };

                        std::vector<int> invA(na);
                        for (std::size_t a = 0; a < na; ++a) {
                            invA[a] = find_idx(invert_perm(A[a], k));
                        }

                        std::vector<std::vector<int>> Hs(nb);
                        for (std::size_t x = 0; x < nb; ++x) {
                            const auto H = compute_col_aut(entries[l + x].rel, n);
                            Hs[x].reserve(H.size());
                            for (const auto& h : H) Hs[x].push_back(find_idx(h));
                        }

                        auto mul = [&](int a_idx, int b_idx) -> int {
                            return find_idx(compose_perm(A[a_idx], A[b_idx], k));
                        };

                        // Same-class pairs: (d_i + s_i) / 2
                        for (std::size_t x = 0; x < nb; ++x) {
                            if (Hs[x].size() == na) continue;
                            std::vector<int> dc_id(na, -1);
                            for (int h : Hs[x]) dc_id[h] = 0;
                            int num_dc = 1;
                            int d_i = 0;
                            int s_i = 0;
                            for (std::size_t a = 0; a < na; ++a) {
                                if (dc_id[a] != -1) continue;
                                const int id = num_dc++;
                                ++d_i;
                                for (int h1 : Hs[x]) {
                                    const int h1a = mul(h1, static_cast<int>(a));
                                    for (int h2 : Hs[x]) {
                                        dc_id[mul(h1a, h2)] = id;
                                    }
                                }
                                if (dc_id[invA[a]] == id) ++s_i;
                            }
                            local_counts[t][k] += static_cast<uint64_t>(d_i + s_i) / 2;
                        }

                        // Cross-class pairs: |H_x \ A / H_y|
                        for (std::size_t x = 0; x < nb; ++x) {
                            for (std::size_t y = x + 1; y < nb; ++y) {
                                std::vector<uint8_t> vis(na, 0);
                                uint64_t dc = 0;
                                for (std::size_t a = 0; a < na; ++a) {
                                    if (vis[a]) continue;
                                    ++dc;
                                    for (int h1 : Hs[x]) {
                                        const int h1a = mul(h1, static_cast<int>(a));
                                        for (int h2 : Hs[y]) {
                                            vis[mul(h1a, h2)] = 1;
                                        }
                                    }
                                }
                                local_counts[t][k] += dc;
                            }
                        }
                    }
                }
            });
        }
        for (auto& th : threads) th.join();
    }

    std::array<uint64_t, 16> tot_k{};
    uint64_t grand_total = 0;
    for (int t = 0; t < nthreads; ++t) {
        for (int k = 1; k < 16; ++k) {
            tot_k[k] += local_counts[t][k];
            grand_total += local_counts[t][k];
        }
    }

    std::cout << label << ' ' << grand_total << " |";
    for (int k = 1; k < 16; ++k) {
        if (tot_k[k] > 0) {
            std::cout << ' ' << k << ':' << tot_k[k];
        }
    }
    std::cout << '\n';
}

}  // namespace

int main() {
    unsigned hw = std::thread::hardware_concurrency();
    int nthreads = (hw == 0) ? 6 : static_cast<int>(std::min<unsigned>(hw, 16u));

    solve_and_print(5, false, "K5", nthreads);
    solve_and_print(6, true, "TOTAL", nthreads);
    return 0;
}
