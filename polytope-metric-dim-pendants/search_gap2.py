#!/usr/bin/env python3
"""Targeted constructor searching for 3-connected planar graphs with large gap
dim(G') - dim(G) >= 2 (both arbitrary outer face and unique longest outer face).
"""

from __future__ import annotations
from itertools import combinations
from metric_dim_z3 import (
    all_pairs_dist,
    attach_pendants,
    exact_dim_z3,
    is_resolving_set,
    verify_planar_polytope,
)


def fast_gap_check(name: str, adj: list[list[int]], face: list[int]) -> tuple[int, int, int]:
    faces = verify_planar_polytope(adj)
    max_fl = max(len(f) for f in faces)
    uniq = sum(1 for f in faces if len(f) == max_fl) == 1
    dg_mat = all_pairs_dist(adj)
    dg, wg = exact_dim_z3(dg_mat)
    gp = attach_pendants(adj, face)
    dgp_mat = all_pairs_dist(gp)
    dgp, wgp = exact_dim_z3(dgp_mat)
    gap = dgp - dg
    if gap >= 2:
        print(f"!!! GAP={gap} FOUND: {name} n={len(adj)} flen={len(face)}/{max_fl} uniq={uniq} dim(G)={dg} W={wg} dim(G')={dgp} W'={wgp}")
    else:
        print(f"  {name}: n={len(adj)} flen={len(face)}/{max_fl} uniq={uniq} dim(G)={dg} dim(G')={dgp} gap={gap}")
    return dg, dgp, gap


def stacked_prism_with_caps(k: int) -> tuple[list[list[int]], list[int]]:
    """Take a prism P_k and check face-stacked variants."""
    adj = [[] for _ in range(2 * k)]
    for i in range(k):
        nxt, prv = (i + 1) % k, (i - 1) % k
        adj[i] = [prv, nxt, k + i]
        adj[k + i] = [i, k + nxt, k + prv]
    return adj, list(range(k))


def wheel_with_subdivided_spokes(k: int, sub_indices: list[int]) -> tuple[list[list[int]], list[int]]:
    """Start with wheel W_k (hub=0, rim=1..k). For each consecutive pair (i, i+1) in sub_indices,
    insert a new vertex v inside the triangle (0, i, i+1) connected to 0, i, i+1 (Wait: that's stacking!).
    Instead, delete spokes i and i+1? Better: generalize the n=8 unique-longest-face counterexample!
    In n=8: rim is 6-cycle 0-3-1-4-5-6-0; hub=2 connects to 3,1,4,5 and to new vertex 7 which connects to 0, 6.
    So generalize to rim length k = 6..18, hub connected to rim except replacing m consecutive pairs of spokes
    by a single degree-3 vertex connected to (hub, rim[j], rim[j+1])!
    """
    # Rim: 0..k-1, hub = k
    adj = [[] for _ in range(k + 1)]
    sub_set = set(sub_indices)
    # Build cyclic neighbor lists directly
    hub_adj = []
    # Map rim index j to whether (j, j+1) has a degree-3 bridge vertex b
    bridges = {}
    nxt_id = k + 1
    for j in sub_indices:
        bridges[j] = nxt_id
        adj.append([])
        nxt_id += 1
    # Determine which rim vertices connect directly to hub:
    # A rim vertex j connects to hub iff it's NOT one of the endpoints replaced by a bridge.
    # Specifically, each bridge j in sub_indices handles BOTH j and (j+1)%k (disjoint pairs).
    handled = set()
    for j in sub_indices:
        handled.add(j)
        handled.add((j + 1) % k)
    for j in range(k):
        prv = (j - 1) % k
        nxt = (j + 1) % k
        if j in bridges:
            b = bridges[j]
            adj[j] = [prv, b, nxt]
            hub_adj.append(b)
            adj[b] = [j, k, nxt]
        elif prv in bridges:
            b = bridges[prv]
            adj[j] = [prv, b, nxt]
        else:
            adj[j] = [prv, k, nxt]
            hub_adj.append(j)
    adj[k] = list(reversed(hub_adj))
    return adj, list(range(k))


def wheel_pair_bridges(m: int, gap_between: int) -> tuple[list[list[int]], list[int]]:
    """m disjoint bridge gadgets spaced by `gap_between` direct spokes."""
    block = 2 + gap_between
    k = m * block
    subs = [i * block for i in range(m)]
    return wheel_with_subdivided_spokes(k, subs)


def main() -> None:
    print("=== Generalizing the n=8 unique-longest-face counterexample ===")
    for gap_b in (0, 1, 2, 3):
        for m in range(1, 5):
            block = 2 + gap_b
            k = m * block
            if k < 4 or k > 20:
                continue
            try:
                adj, face = wheel_pair_bridges(m, gap_b)
                fast_gap_check(f"bridge(m={m},gap={gap_b},k={k})", adj, face)
            except Exception as e:
                print(f"  skip bridge(m={m},gap={gap_b}): {e}")

    print("=== Single bridge on W_k ===")
    for k in range(5, 16):
        adj, face = wheel_with_subdivided_spokes(k, [0])
        fast_gap_check(f"single_bridge(k={k})", adj, face)

    print("=== Two bridges on W_k (hub-to-outer-face? Also test inner+outer!) ===")
    # Also test attaching a pendant to a wheel W_k where a LONG face is NOT the rim — no, test
    # W_k with 2, 3, 4 bridges AND test attaching pendants to a quad face [b, j, j+1, ...]? No, bridge faces are (k, b, j, j-1) (length 4)!
    for k in range(6, 15):
        for d in range(2, k // 2 + 1):
            if d == k - 1 or d == 1:
                continue
            adj, face = wheel_with_subdivided_spokes(k, [0, d])
            fast_gap_check(f"two_bridge(k={k},d={d})", adj, face)

    print("=== Random-ish: Check W_5 chained along a hub/rim? ===")
    # Build planar graph: outer cycle of length 2*m + 2: top 0..m, bottom m+1..2m+1
    # Actually let's test Imran's own family R_n (prism + inner/outer star) and D_n!
    # Wait: test a 3-connected ladder-of-pentagons:
    # Take m copies of 5-cycle? Better: build a wheel with TWO hubs (one on each side -> bipyramid)
    # Wait: take a wheel W_k with 1 rim edge removed + wait, no, that's bridge!
    # Try stacked W_k: take W_k and add a second layer (like helm/web with outer cycle closed -> closed helm / gear-prism!).
    # Wait: Closed Helm = W_k + outer cycle C_k connected to rim = prism + hub! That's a pyramid-over-prism!
    for k in range(4, 13):
        # Hub 0, inner rim 1..k, outer rim k+1..2k (faces: k triangles on hub, k quads, 1 k-gon outer face)
        n = 2 * k + 1
        adj = [[] for _ in range(n)]
        adj[0] = list(range(1, k + 1))
        for i in range(k):
            v = 1 + i
            vn = 1 + (i + 1) % k
            vp = 1 + (i - 1) % k
            o = k + 1 + i
            on = k + 1 + (i + 1) % k
            op = k + 1 + (i - 1) % k
            adj[v] = [0, vp, o, vn]
            adj[o] = [v, op, on]
        face_outer = list(range(k + 1, 2 * k + 1))
        face_tri = [0, 1, 2]
        face_quad = [1, 2, k + 2, k + 1]
        fast_gap_check(f"ClosedHelm(k={k}, outer)", adj, face_outer)
        fast_gap_check(f"ClosedHelm(k={k}, tri)", adj, face_tri)
        fast_gap_check(f"ClosedHelm(k={k}, quad)", adj, face_quad)


if __name__ == "__main__":
    main()
