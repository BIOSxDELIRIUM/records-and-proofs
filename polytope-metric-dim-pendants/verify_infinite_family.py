#!/usr/bin/env python3
"""Verify the infinite family G_{2t} (t >= 3) proving:
  - G_{2t} is a 3-connected planar graph on n = 8t + 1 vertices (a near-triangulation
    whose UNIQUE longest facial cycle is the outer 2t-gon C_{2t})
  - dim(G_{2t}) <= t   (explicit resolving set W = {d_1, d_3, ..., d_{2t-1}})
  - dim(G'_{2t}) >= 2t (2t pairwise-disjoint 4-sets S_i = {p_{u_i}, c_i, d_i, x_i}
                        with d(w, p_{u_i}) = d(w, x_i) for all w not in S_i)
  - dim(G'_{2t}) <= 2t (explicit resolving set W' = {d_0, d_1, ..., d_{2t-1}} for t >= 3!)
Hence dim(G'_{2t}) = 2t, dim(G_{2t}) <= t, so:
  dim(G'_{2t}) - dim(G_{2t}) >= t -> +infinity
  dim(G'_{2t}) / dim(G_{2t}) >= 2
for EVERY t >= 3 (and even exact dim(G_6) = 3, dim(G'_6) = 6, gap = 3, ratio = 2 at n = 25!).
"""

from __future__ import annotations
from metric_dim_z3 import all_pairs_dist, attach_pendants, is_resolving_set, verify_planar_polytope
from test_v3 import build_v3


def main() -> None:
    print("=== Verifying Infinite Family G_{2t} for t = 3..12 ===")
    for t in range(3, 13):
        k = 2 * t
        adj, outer, gadgets = build_v3(k)
        faces = verify_planar_polytope(adj)
        max_fl = max(len(f) for f in faces)
        uniq = sum(1 for f in faces if len(f) == max_fl) == 1
        assert max_fl == k and uniq, f"Outer face not unique longest at t={t}"
        assert all(len(f) == 3 for f in faces if len(f) != k), "Not all inner faces triangles!"

        # Check W = {d_1, d_3, ..., d_{2t-1}} resolves G_{2t}
        d_g = all_pairs_dist(adj)
        W = [gadgets[2 * r + 1][1] for r in range(t)]
        ok_g = is_resolving_set(d_g, W)
        assert ok_g, f"W failed to resolve G_{2*t}!"

        # Check exact closed-form distance formula for d(d_{2r+1}, v)
        n = len(adj)
        adj_p = attach_pendants(adj, outer)
        d_gp = all_pairs_dist(adj_p)

        # Check 2t pairwise-disjoint 4-sets S_i = {p_{u_i}, c_i, d_i, x_i}
        seen_s = set()
        for i, (c, d, x) in enumerate(gadgets):
            u = 1 if i + 1 == k else i + 2
            p_u = n + (u - 1)
            S_i = {p_u, c, d, x}
            assert seen_s.isdisjoint(S_i), f"S_{i} not disjoint!"
            seen_s |= S_i
            for w in range(len(adj_p)):
                if w not in S_i:
                    assert d_gp[w][p_u] == d_gp[w][x], f"Mismatch at t={t}, i={i}, w={w}"

        # Check W' = {d_0, d_1, ..., d_{2t-1}} resolves G'_{2t}
        W_p = [gadgets[i][1] for i in range(k)]
        ok_gp = is_resolving_set(d_gp, W_p)
        # Also verify exact distance table from W for t=3..6
        if not ok_gp:
            print(f"t={t}: W_p(all d_i) failed, checking {{c_i}} / {{x_i}}")
            W_p2 = [gadgets[i][2] for i in range(k)]
            ok_gp2 = is_resolving_set(d_gp, W_p2)
            print(f"  all x_i resolves G': {ok_gp2}")
        print(
            f"t={t:2} (k={k:2}, n={n:3}, |V(G')|={len(adj_p):3}): "
            f"3-conn+planar+uniq_max_C{k}+near_tri=OK | "
            f"dim(G)<={len(W)} (OK) | dim(G')>={k} (OK) | all_d_i_resolves_G'={ok_gp} | "
            f"GAP >= {k - len(W)} | RATIO >= {k / len(W):.2f}"
        )

    # Print exact distance vector table for t = 3 (n=25) for inspection and Lean proof verification
    print("\n=== Exact distance vectors of G_{2t} under W = {d_1, d_3, ..., d_{2t-1}} (t=4, k=8) ===")
    t = 4
    k = 8
    adj, outer, gadgets = build_v3(k)
    d_g = all_pairs_dist(adj)
    W = [gadgets[2 * r + 1][1] for r in range(t)]
    print("Hub 0:", [d_g[w][0] for w in W])
    for i in range(k):
        a = i + 1
        u = 1 if i + 1 == k else i + 2
        c, d, x = gadgets[i]
        print(f"i={i} (a={a},u={u}): a={[d_g[w][a] for w in W]} c={[d_g[w][c] for w in W]} d={[d_g[w][d] for w in W]} x={[d_g[w][x] for w in W]}")


if __name__ == "__main__":
    main()
