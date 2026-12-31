#!/usr/bin/env python3
"""Independent exact metric dimension solver using Z3 hitting-set SAT encoding.

Verifies exact dim(G) and dim(G') for arbitrary graphs and outer facial cycles,
checks 3-connectivity and planar rotation-system Euler characteristic V - E + F = 2,
and cross-checks against brute-force enumeration for small graphs.
"""

from __future__ import annotations
from collections import deque
from itertools import combinations
import json
import sys
import z3


def all_pairs_dist(adj: list[list[int]]) -> list[list[int]]:
    n = len(adj)
    dist = [[-1] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[s][u]
            for v in adj[u]:
                if dist[s][v] == -1:
                    dist[s][v] = du + 1
                    q.append(v)
    for row in dist:
        if any(x < 0 for x in row):
            raise ValueError("Graph is disconnected")
    return dist


def check_simple_undirected(adj: list[list[int]]) -> int:
    n = len(adj)
    edge_count = 0
    for u in range(n):
        if u in adj[u]:
            raise ValueError(f"Self-loop at {u}")
        if len(set(adj[u])) != len(adj[u]):
            raise ValueError(f"Parallel edge at {u}")
        for v in adj[u]:
            if not (0 <= v < n):
                raise ValueError(f"Vertex out of range: {v}")
            if u not in adj[v]:
                raise ValueError(f"Asymmetric edge ({u}, {v})")
            if u < v:
                edge_count += 1
    return edge_count


def is_3_connected(adj: list[list[int]]) -> bool:
    n = len(adj)
    if n < 4:
        return False
    if any(len(a) < 3 for a in adj):
        return False
    for ban1 in range(n):
        for ban2 in range(ban1 + 1, n):
            start = next(x for x in range(n) if x != ban1 and x != ban2)
            vis = {start}
            q = deque([start])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if v != ban1 and v != ban2 and v not in vis:
                        vis.add(v)
                        q.append(v)
            if len(vis) != n - 2:
                return False
    return True


def rotation_faces(adj: list[list[int]]) -> list[list[int]]:
    seen: set[tuple[int, int]] = set()
    faces: list[list[int]] = []
    for u in range(len(adj)):
        for v in adj[u]:
            if (u, v) in seen:
                continue
            face = []
            cu, cv = u, v
            while (cu, cv) not in seen:
                seen.add((cu, cv))
                face.append(cu)
                p = adj[cv].index(cu)
                nw = adj[cv][(p - 1) % len(adj[cv])]
                cu, cv = cv, nw
            if cu != u or cv != v:
                raise ValueError("Invalid rotation system cycle")
            faces.append(face)
    return faces


def verify_planar_polytope(adj: list[list[int]]) -> list[list[int]]:
    e = check_simple_undirected(adj)
    if not is_3_connected(adj):
        raise ValueError("Graph is not 3-connected")
    faces = rotation_faces(adj)
    # Every face must be a simple cycle of length >= 3
    for f in faces:
        if len(f) < 3 or len(set(f)) != len(f):
            raise ValueError(f"Non-simple facial walk: {f}")
    if len(adj) - e + len(faces) != 2:
        raise ValueError(f"Euler characteristic != 2: V={len(adj)}, E={e}, F={len(faces)}")
    return faces


def attach_pendants(adj: list[list[int]], face: list[int]) -> list[list[int]]:
    n = len(adj)
    k = len(face)
    g2 = [list(a) for a in adj] + [[] for _ in range(k)]
    for i, u in enumerate(face):
        p = n + i
        g2[u].append(p)
        g2[p].append(u)
    return g2


def is_resolving_set(dist: list[list[int]], w: list[int]) -> bool:
    seen = set()
    for v in range(len(dist)):
        sig = tuple(dist[v][x] for x in w)
        if sig in seen:
            return False
        seen.add(sig)
    return True


def exact_dim_z3(dist: list[list[int]]) -> tuple[int, list[int]]:
    """Exact metric dimension via Z3 hitting-set SAT encoding."""
    n = len(dist)
    if n <= 1:
        return 0, []
    xs = [z3.Bool(f"x_{i}") for i in range(n)]
    base_clauses = []
    for a in range(n):
        for b in range(a + 1, n):
            resolvers = [xs[v] for v in range(n) if dist[v][a] != dist[v][b]]
            if not resolvers:
                raise ValueError(f"Vertices {a} and {b} have identical distance vectors")
            base_clauses.append(z3.Or(resolvers))

    for k in range(1, n + 1):
        s = z3.Solver()
        for cl in base_clauses:
            s.add(cl)
        s.add(z3.PbLe([(x, 1) for x in xs], k))
        if s.check() == z3.sat:
            m = s.model()
            w = [i for i in range(n) if z3.is_true(m.eval(xs[i], model_completion=True))]
            assert len(w) <= k
            assert is_resolving_set(dist, w)
            # Confirm k is strictly minimal (no smaller subset resolved)
            return len(w), w
    raise RuntimeError("No resolving set found")


def exact_dim_bruteforce(dist: list[list[int]], upper: int) -> tuple[bool, list[int] | None]:
    n = len(dist)
    for k in range(1, upper + 1):
        for comb in combinations(range(n), k):
            if is_resolving_set(dist, list(comb)):
                return True, list(comb)
    return False, None


def verify_counterexample(name: str, adj: list[list[int]], face: list[int], expected_dg: int, expected_dgp: int) -> dict:
    faces = verify_planar_polytope(adj)
    # Check face matches one of the facial cycles up to cyclic shift / reversal
    fset = set(face)
    def same_cycle(a: list[int], b: list[int]) -> bool:
        if len(a) != len(b):
            return False
        for rev in (False, True):
            bb = list(reversed(b)) if rev else b
            for s in range(len(a)):
                if a == bb[s:] + bb[:s]:
                    return True
        return False

    if not any(same_cycle(face, f) for f in faces):
        raise ValueError(f"{name}: {face} is not a facial cycle! Faces: {faces}")

    dist_g = all_pairs_dist(adj)
    dg, wg = exact_dim_z3(dist_g)
    assert dg == expected_dg, f"{name}: dim(G)={dg} != expected {expected_dg}"
    if dg <= 4 and len(adj) <= 18:
        found, _ = exact_dim_bruteforce(dist_g, dg - 1)
        assert not found, f"{name}: brute force found smaller resolving set for G"

    adj_p = attach_pendants(adj, face)
    dist_gp = all_pairs_dist(adj_p)
    dgp, wgp = exact_dim_z3(dist_gp)
    assert dgp == expected_dgp, f"{name}: dim(G')={dgp} != expected {expected_dgp}"
    if dgp <= 4 and len(adj_p) <= 20:
        found, _ = exact_dim_bruteforce(dist_gp, dgp - 1)
        assert not found, f"{name}: brute force found smaller resolving set for G'"

    max_flen = max(len(f) for f in faces)
    num_max = sum(1 for f in faces if len(f) == max_flen)
    return {
        "name": name,
        "n": len(adj),
        "m": sum(len(a) for a in adj) // 2,
        "num_faces": len(faces),
        "face": face,
        "face_len": len(face),
        "is_longest_face": len(face) == max_flen,
        "is_unique_longest_face": len(face) == max_flen and num_max == 1,
        "max_face_len": max_flen,
        "dim_G": dg,
        "W_G": wg,
        "dim_Gp": dgp,
        "W_Gp": wgp,
        "gap": dgp - dg,
    }


def self_test() -> None:
    # W_5: hub=0, rim=1..5
    w5_adj = [
        [1, 2, 3, 4, 5],
        [0, 5, 2],
        [0, 1, 3],
        [0, 2, 4],
        [0, 3, 5],
        [0, 4, 1],
    ]
    r1 = verify_counterexample("W_5 (triangular face)", w5_adj, [0, 1, 2], 2, 3)
    r2 = verify_counterexample("W_5 (pentagonal face = helm H_5)", w5_adj, [1, 5, 4, 3, 2], 2, 2)
    print(json.dumps([r1, r2], indent=2))


if __name__ == "__main__":
    if len(sys.argv) == 1 or sys.argv[1] == "selftest":
        self_test()
    elif sys.argv[1] == "check":
        spec = json.loads(sys.stdin.read())
        results = []
        for item in spec:
            res = verify_counterexample(
                item["name"], item["adj"], item["face"], item["expected_dg"], item["expected_dgp"]
            )
            results.append(res)
            print(json.dumps(res))
