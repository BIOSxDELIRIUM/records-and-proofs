#!/usr/bin/env python3
"""Generate verified Lean 4.36 concrete graph definitions & certificates
(3-connectivity parent-depth trees, rotation systems, facial cycles, exact
BFS distance tables, and optional dihedral face-transitivity automorphisms)
for insertion into Proof6644180.lean.
"""

from __future__ import annotations
from collections import deque
from metric_dim_z3 import all_pairs_dist, verify_planar_polytope, exact_dim_z3, attach_pendants


def build_avoid_tree(adj: list[list[int]], b1: int, b2: int) -> tuple[int, list[int]]:
    n = len(adj)
    r = next(x for x in range(n) if x != b1 and x != b2)
    depth = [0] * n
    vis = {r}
    q = deque([r])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v != b1 and v != b2 and v not in vis:
                vis.add(v)
                depth[v] = depth[u] + 1
                q.append(v)
    assert len(vis) == n - 2, f"Not connected without ({b1}, {b2})"
    return r, depth


def lean_fin_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def emit_graph(
    prefix: str,
    adj: list[list[int]],
    outer_face: list[int],
    w_g: list[int],
    w_gp: list[int],
    extra_note: str,
    dim_g: int,
    dim_gp: int,
    check_unique_longest: bool = False,
) -> str:
    n = len(adj)
    faces = verify_planar_polytope(adj)
    dist = all_pairs_dist(adj)
    # Verify outer_face matches one face in faces
    def same_cyc(a, b):
        return len(a) == len(b) and any(
            a == b[s:] + b[:s] for s in range(len(a))
        )
    matched = [f for f in faces if same_cyc(outer_face, f)]
    assert matched, f"{prefix}: outer face {outer_face} not in faces {faces}"
    outer = matched[0]
    if check_unique_longest:
        max_fl = max(len(f) for f in faces)
        assert len(outer) == max_fl and sum(1 for f in faces if len(f) == max_fl) == 1

    # Build adj table
    lines = [f"/-- {extra_note} -/"]
    adj_rows = []
    for u in range(n):
        row = ["true" if v in adj[u] else "false" for v in range(n)]
        adj_rows.append(f"  | {u} => " + " ".join(f"if v.val == {v} then true else" for v in range(n) if v in adj[u]) + " false")
    # Even cleaner: match on (u.val, v.val) via nested List (List Bool) lookup
    adj_bool_lit = "[" + ", ".join(
        "[" + ", ".join("true" if v in adj[u] else "false" for v in range(n)) + "]"
        for u in range(n)
    ) + "]"
    lines.append(f"def {prefix}AdjList : List (List Bool) := {adj_bool_lit}")
    lines.append(f"def {prefix}Graph : Graph {n} where")
    lines.append(f"  adj u v := ({prefix}AdjList.getD u.val []).getD v.val false")
    lines.append("  symm := by decide")
    lines.append("  irrefl := by decide")

    rot_lit = "[" + ", ".join(lean_fin_list(row) for row in adj) + "]"
    lines.append(f"def {prefix}RotList : List (List (Fin {n})) := {rot_lit}")
    lines.append(f"def {prefix}Rot (u : Fin {n}) : List (Fin {n}) := {prefix}RotList.getD u.val []")

    faces_lit = "[" + ", ".join(lean_fin_list(f) for f in faces) + "]"
    lines.append(f"def {prefix}Faces : List (List (Fin {n})) := {faces_lit}")
    lines.append(f"def {prefix}Outer : List (Fin {n}) := {lean_fin_list(outer)}")

    dist_lit = "[" + ", ".join(lean_fin_list(row) for row in dist) + "]"
    lines.append(f"def {prefix}DistList : List (List Nat) := {dist_lit}")
    lines.append(f"def {prefix}Dist (u v : Fin {n}) : Nat := ({prefix}DistList.getD u.val []).getD v.val 0")

    # 3-connectivity tables
    roots = [[0] * n for _ in range(n)]
    depths = [[[0] * n for _ in range(n)] for _ in range(n)]
    for b1 in range(n):
        for b2 in range(b1 + 1, n):
            r, dep = build_avoid_tree(adj, b1, b2)
            roots[b1][b2] = r
            depths[b1][b2] = dep
    roots_lit = "[" + ", ".join(lean_fin_list(row) for row in roots) + "]"
    depths_lit = "[" + ", ".join(
        "[" + ", ".join(lean_fin_list(row) for row in mat) + "]"
        for mat in depths
    ) + "]"
    lines.append(f"def {prefix}Roots : List (List (Fin {n})) := {roots_lit}")
    lines.append(f"def {prefix}Depths : List (List (List Nat)) := {depths_lit}")
    lines.append(f"def {prefix}RootOf (b1 b2 : Fin {n}) : Fin {n} := ({prefix}Roots.getD b1.val []).getD b2.val ⟨0, by omega⟩")
    lines.append(f"def {prefix}DepthOf (b1 b2 u : Fin {n}) : Nat := (({prefix}Depths.getD b1.val []).getD b2.val []).getD u.val 0")

    # Theorems
    lines.append(f"theorem {prefix}_three_conn : IsThreeConnected {prefix}Graph :=")
    lines.append(f"  isThreeConnected_of_via (rootOf := {prefix}RootOf) (depthOf := {prefix}DepthOf) (by decide)")
    lines.append(f"theorem {prefix}_planar : isValidPlanarEmbedding {prefix}Graph {prefix}Rot {prefix}Faces = true := by decide")
    lines.append(f"theorem {prefix}_outer_mem : {prefix}Outer ∈ {prefix}Faces := by decide")
    lines.append(f"theorem {prefix}_outer_nodup : {prefix}Outer.Nodup := by decide")
    if check_unique_longest:
        lines.append(f"theorem {prefix}_outer_unique_longest : ∀ f ∈ {prefix}Faces, f ≠ {prefix}Outer → f.length < {prefix}Outer.length := by decide")
    lines.append(f"theorem {prefix}_dist_exact : IsDist {prefix}Graph {prefix}Dist :=")
    lines.append(f"  isDist_of_cert (distCert_of_check (by decide))")

    # dim(G)
    lines.append(f"theorem {prefix}_dim_G : HasDim {prefix}Dist {dim_g} := by")
    lines.append("  constructor")
    lines.append(f"  · exact ⟨{lean_fin_list(w_g)}, by decide, resolves_of_check (by decide)⟩")
    if dim_g == 2:
        lines.append(f"  · intro W hW")
        lines.append(f"    exact no_resolve_le_of_eq (m := 1) (by omega) (no_resolve1_of_check (by decide)) W (by omega)")
    else:
        lines.append(f"  · -- lower bound filled per graph")

    # dim(G')
    lines.append(f"theorem {prefix}_dim_Gp : HasDim (pendDist {prefix}Dist {prefix}Outer) {dim_gp} := by")
    lines.append("  constructor")
    lines.append(f"  · exact ⟨{lean_fin_list(w_gp)}, by decide, resolves_of_check (by decide)⟩")
    if dim_gp == 3:
        lines.append("  · intro W hW")
        lines.append(f"    exact no_resolve_le_of_eq (m := 2) (by omega) (no_resolve2_pend_of_check {prefix}_outer_nodup {prefix}_dist_exact (by decide)) W (by omega)")
    elif dim_gp == 5:
        lines.append("  · intro W hW")
        lines.append(f"    exact no_resolve_le_of_eq (m := 4) (by omega) (no_resolve4_pend_of_check {prefix}_outer_nodup {prefix}_dist_exact (by decide)) W (by omega)")
    lines.append(f"theorem {prefix}_dist_Gp_exact : IsDist (attachPendants {prefix}Graph {prefix}Outer) (pendDist {prefix}Dist {prefix}Outer) :=")
    lines.append(f"  pendDist_isDist {prefix}_outer_nodup {prefix}_dist_exact")
    return "\n".join(lines) + "\n"


def main() -> None:
    w5 = [
        [1, 2, 3, 4, 5],
        [0, 5, 2],
        [0, 1, 3],
        [0, 2, 4],
        [0, 3, 5],
        [0, 4, 1],
    ]
    u8 = [
        [6, 7, 3],
        [4, 3, 2],
        [7, 5, 4, 1, 3],
        [0, 2, 1],
        [5, 1, 2],
        [6, 4, 2],
        [0, 5, 7],
        [2, 0, 6],
    ]
    # Check dim and resolving sets
    print("W5", exact_dim_z3(all_pairs_dist(w5)), exact_dim_z3(all_pairs_dist(attach_pendants(w5, [0, 1, 2]))))
    print("U8", exact_dim_z3(all_pairs_dist(u8)), exact_dim_z3(all_pairs_dist(attach_pendants(u8, [0, 3, 1, 4, 5, 6]))))

    out = []
    out.append(emit_graph("w5", w5, [0, 1, 2], [3, 4], [0, 1, 3], "W_5 (pentagonal pyramid, n=6, m=10, triangular outer face [0,1,2]): dim(G)=2, dim(G')=3", 2, 3))
    out.append(emit_graph("u8", u8, [0, 3, 1, 4, 5, 6], [0, 1], [0, 1, 2], "U_8 (n=8, m=13, UNIQUE longest outer face [0,3,1,4,5,6] of length 6): dim(G)=2, dim(G')=3", 2, 3, check_unique_longest=True))
    # Also check W5 pentagonal face (helm H_5) has dim(G') = 2
    out.append("""
/-- Positive control: W_5 embedded with its pentagonal face [1,5,4,3,2] (helm H_5) has dim(G') = 2 = dim(W_5). -/
def w5Pent : List (Fin 6) := [1, 5, 4, 3, 2]
theorem w5_pent_mem : w5Pent ∈ w5Faces := by decide
theorem w5_pent_nodup : w5Pent.Nodup := by decide
theorem w5_pent_dist_exact : IsDist (attachPendants w5Graph w5Pent) (pendDist w5Dist w5Pent) :=
  pendDist_isDist w5_pent_nodup w5_dist_exact
theorem w5_pent_dim_Gp : HasDim (pendDist w5Dist w5Pent) 2 := by
  constructor
  · exact ⟨[8, 9], by decide, resolves_of_check (by decide)⟩
  · intro W hW
    exact no_resolve_le_of_eq (m := 1) (by omega) (no_resolve1_of_check (by decide)) W (by omega)
""")
    with open("GeneratedCerts.lean", "w") as f:
        f.write("namespace MetricDim6644180\n\n" + "\n".join(out) + "\nend MetricDim6644180\n")
    print("Wrote GeneratedCerts.lean")


if __name__ == "__main__":
    main()
