#!/usr/bin/env python3
"""Test v3 (W_k with k stacked (c_i, d_i, x_i) gadgets) and check exact GAP >= 2!
Wait: also test variant v4 where EVERY gadget is a 4-vertex (c,d,e,x) or 3-vertex (c,d,x)
and we test if dim(G) <= alpha * k < k <= dim(G')!
"""

from __future__ import annotations
from metric_dim_z3 import all_pairs_dist, attach_pendants, exact_dim_z3, is_resolving_set, verify_planar_polytope
import z3


def build_v3(k: int, gadget_indices: list[int] | None = None) -> tuple[list[list[int]], list[int], list[tuple[int, int, int]]]:
    adj = [[] for _ in range(1 + k)]
    adj[0] = list(reversed(range(1, k + 1)))
    for i in range(1, k + 1):
        prv = k if i == 1 else i - 1
        nxt = 1 if i == k else i + 1
        adj[i] = [prv, 0, nxt]
    outer = list(range(1, k + 1))

    def stack(v1: int, v2: int, v3: int) -> int:
        w = len(adj)
        adj.append([v1, v2, v3])
        for a, b, c in ((v1, v2, v3), (v2, v3, v1), (v3, v1, v2)):
            pc = adj[a].index(c)
            adj[a].insert(pc, w)
        return w

    if gadget_indices is None:
        gadget_indices = list(range(k))
    gadgets = []
    for i in gadget_indices:
        a = i + 1
        u = 1 if i + 1 == k else i + 2
        c = stack(u, a, 0)
        d = stack(u, a, c)
        x = stack(u, d, c)
        gadgets.append((c, d, x))
    return adj, outer, gadgets


def main() -> None:
    print("=== v3 exact test k = 5..10 ===")
    for k in range(5, 11):
        adj, outer, gadgets = build_v3(k)
        faces = verify_planar_polytope(adj)
        d_g = all_pairs_dist(adj)
        # Check pairwise disjointness theorem for G'
        adj_p = attach_pendants(adj, outer)
        d_gp = all_pairs_dist(adj_p)
        n = len(adj)
        # Check whether for EVERY gadget i (u = (i+1)%k + 1), p_u and x_i have identical
        # distance to EVERY vertex outside {p_u, c_i, d_i, x_i}!
        disjoint_holds = True
        for idx, (c, d, x) in enumerate(gadgets):
            u = 1 if idx + 1 == k else idx + 2
            p_u = n + (u - 1)
            allowed = {p_u, c, d, x}
            for w in range(len(adj_p)):
                if w not in allowed and d_gp[w][p_u] != d_gp[w][x]:
                    disjoint_holds = False
                    print(f"  fail at k={k} idx={idx} w={w}: d(w,p_u)={d_gp[w][p_u]} d(w,x)={d_gp[w][x]}")
                    break
        # Wait: even better, check exact dim(G) with Z3 (fast for k<=10)
        dg, wg = exact_dim_z3(d_g)
        print(f"v3 k={k:2} (n={n:2}): disjoint_lb={k} ({disjoint_holds}) | dim(G)={dg} W={wg} | GAP >= {k - dg} !!")
        if k <= 7:
            dgp, wgp = exact_dim_z3(d_gp)
            print(f"   exact dim(G')={dgp} W'={wgp} EXACT GAP={dgp - dg}")

    print("=== CHECKING v3 k=10..15 UPPER BOUND ON dim(G) (every 5th skipped: 1,2,3,4 of each 5!) ===")
    for k in (10, 12, 14, 15, 20):
        adj, outer, gadgets = build_v3(k)
        d_g = all_pairs_dist(adj)
        n = len(adj)
        # Check pattern: pick i where (i % 5) != 4 -> size = ceil(4k/5)
        W_pat = [i + 1 for i in range(k) if (i % 5) != 4]
        ok = is_resolving_set(d_g, W_pat)
        # Also try every 4th skipped (size 3k/4!), every 3rd skipped (size 2k/3!)
        W_34 = [i + 1 for i in range(k) if (i % 4) != 3]
        ok34 = is_resolving_set(d_g, W_34)
        W_23 = [i + 1 for i in range(k) if (i % 3) != 2]
        ok23 = is_resolving_set(d_g, W_23)
        W_12 = [i + 1 for i in range(k) if (i % 2) != 1]
        ok12 = is_resolving_set(d_g, W_12)
        print(f"k={k:2}: 4/5 ({len(W_pat)})={ok}, 3/4 ({len(W_34)})={ok34}, 2/3 ({len(W_23)})={ok23}, 1/2 ({len(W_12)})={ok12}")
        if not ok:
            # Find which pairs collide under W_pat
            seen = {}
            cols = []
            for v in range(n):
                sig = tuple(d_g[v][w] for w in W_pat)
                if sig in seen:
                    cols.append((seen[sig], v, sig))
                else:
                    seen[sig] = v
            print(f"   4/5 collisions (first 5): {cols[:5]}")
        if not ok34 and ok:
            seen = {}
            cols = []
            for v in range(n):
                sig = tuple(d_g[v][w] for w in W_34)
                if sig in seen:
                    cols.append((seen[sig], v, sig))
                else:
                    seen[sig] = v
            print(f"   3/4 collisions (first 5): {cols[:5]}")


if __name__ == "__main__":
    main()
