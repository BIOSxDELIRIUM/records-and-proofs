#!/usr/bin/env python3
"""Independent Z3 hitting-set SAT cross-check of all headline results for Problem id=6644180."""

from __future__ import annotations
import json
from metric_dim_z3 import verify_counterexample, all_pairs_dist, attach_pendants, exact_dim_z3, verify_planar_polytope
from test_v3 import build_v3


def main() -> None:
    results = []
    # 1. W_5 (n=6, triangular face [0,1,2]): dim 2 -> 3
    w5 = [[1, 2, 3, 4, 5], [0, 5, 2], [0, 1, 3], [0, 2, 4], [0, 3, 5], [0, 4, 1]]
    results.append(verify_counterexample("W_5 (triangular face)", w5, [0, 1, 2], 2, 3))
    # 2. W_5 (n=6, pentagonal face = helm H_5): dim 2 -> 2 (positive control)
    results.append(verify_counterexample("W_5 (pentagonal face = H_5)", w5, [1, 5, 4, 3, 2], 2, 2))
    # 3. U_8 (n=8, unique longest 6-gon outer face): dim 2 -> 3
    u8 = [
        [6, 7, 3], [4, 3, 2], [7, 5, 4, 1, 3], [0, 2, 1],
        [5, 1, 2], [6, 4, 2], [0, 5, 7], [2, 0, 6],
    ]
    r_u8 = verify_counterexample("U_8 (unique longest 6-gon)", u8, [0, 3, 1, 4, 5, 6], 2, 3)
    assert r_u8["is_unique_longest_face"] is True
    results.append(r_u8)
    # 4. Odd prism P_5 (n=10, 3-regular, 4-gon face): dim 2 -> 3
    p5 = [
        [4, 1, 5], [0, 2, 6], [1, 3, 7], [2, 4, 8], [3, 0, 9],
        [0, 6, 9], [1, 7, 5], [2, 8, 6], [3, 9, 7], [4, 5, 8],
    ]
    results.append(verify_counterexample("Prism P_5 (3-regular, 4-gon face)", p5, [0, 1, 6, 5], 2, 3))
    # 5. Pentagonal trapezohedron dual(A_5) (n=12, face-transitive, ALL 10 faces kites): dim 4 -> 5
    t5 = [
        [3, 10, 1], [0, 11, 2], [1, 4, 3], [2, 5, 7, 9, 0],
        [2, 11, 5], [4, 6, 3], [5, 11, 7], [6, 8, 3],
        [7, 11, 9], [8, 10, 3], [9, 11, 0], [1, 10, 8, 6, 4],
    ]
    t5_faces = verify_planar_polytope(t5)
    assert all(len(f) == 4 for f in t5_faces)
    results.append(verify_counterexample("Trapezohedron dual(A_5) (face-transitive)", t5, [0, 3, 9, 10], 4, 5))
    # 6. Infinite-family base instance G_6 (t=3, n=25, unique longest 6-gon, near-triangulation): dim 3 -> 6
    g6, outer6, _ = build_v3(6)
    g6_faces = verify_planar_polytope(g6)
    assert sum(1 for f in g6_faces if len(f) == 6) == 1
    assert all(len(f) == 3 for f in g6_faces if len(f) != 6)
    dg6, wg6 = exact_dim_z3(all_pairs_dist(g6))
    dgp6, wgp6 = exact_dim_z3(all_pairs_dist(attach_pendants(g6, outer6)))
    assert dg6 == 3 and dgp6 == 6
    results.append({
        "name": "G_6 (t=3, unique longest 6-gon, near-triangulation)",
        "n": len(g6), "m": sum(len(a) for a in g6) // 2, "num_faces": len(g6_faces),
        "face": outer6, "face_len": 6, "is_longest_face": True, "is_unique_longest_face": True,
        "dim_G": dg6, "W_G": wg6, "dim_Gp": dgp6, "W_Gp": wgp6, "gap": dgp6 - dg6,
    })
    print(json.dumps(results, indent=2))
    print("ALL 6 Z3 CROSS-CHECKS PASSED")


if __name__ == "__main__":
    main()
