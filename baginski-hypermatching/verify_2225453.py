#!/usr/bin/env python3
"""
Brand-new independent verifier by verify-comb-3 for comb-2225453 (id=2225453):
Baginski (2005) hypermatching Ramsey witness uniqueness.
Parses hypergraphs directly from Baginski2225453.lean and verifies every claim
by independent brute-force / backtracking / permutation isomorphism (zero code
shared with comb-2225453).
"""
import ast
from collections import Counter
from itertools import combinations, permutations
import re
import sys

LEAN_PATH = __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "Baginski2225453.lean")

def load_lean_defs(path):
    text = open(path).read()
    defs = {}
    for m in re.finditer(r'^def\s+([A-Za-z0-9_]+)\s*:\s*List\s*\(List\s+Nat\)\s*:=\s*(\[.*\])\s*$', text, re.M):
        defs[m.group(1)] = [tuple(e) for e in ast.literal_eval(m.group(2))]
    return defs

def check_hypergraph(N, r, E, label):
    assert len(E) == len(set(E)), f"{label}: duplicate edge"
    for e in E:
        assert len(e) == r, f"{label}: edge {e} has len {len(e)} != {r}"
        assert list(e) == sorted(set(e)), f"{label}: edge {e} not strictly sorted"
        assert all(0 <= v < N for v in e), f"{label}: vertex out of range in {e}"

def is_clique_free(N, r, l, E):
    Eset = set(E)
    for S in combinations(range(N), l):
        if all(e in Eset for e in combinations(S, r)):
            return False
    return True

def is_clique_saturated(N, r, l, E):
    if not is_clique_free(N, r, l, E):
        return False
    Eset = set(E)
    for e in combinations(range(N), r):
        if e not in Eset:
            if is_clique_free(N, r, l, E + [e]):
                return False
    return True

def are_isomorphic(N, E1, E2):
    if len(E1) != len(E2):
        return False
    d1 = sorted(sum(1 for e in E1 if v in e) for v in range(N))
    d2 = sorted(sum(1 for e in E2 if v in e) for v in range(N))
    if d1 != d2:
        return False
    E2set = set(E2)
    deg1 = [sum(1 for e in E1 if v in e) for v in range(N)]
    deg2 = [sum(1 for e in E2 if v in e) for v in range(N)]
    by_deg = {}
    for v in range(N):
        by_deg.setdefault(deg2[v], []).append(v)
    # Backtracking bijection respecting vertex degrees
    mapping = [-1] * N
    used = [False] * N
    order = sorted(range(N), key=lambda v: len(by_deg[deg1[v]]))
    # Quick edge check using prefix
    def bt(idx):
        if idx == N:
            for e in E1:
                fe = tuple(sorted(mapping[v] for v in e))
                if fe not in E2set:
                    return False
            return True
        u = order[idx]
        for w in by_deg[deg1[u]]:
            if not used[w]:
                mapping[u] = w
                used[w] = True
                # Prune completed edges
                ok = True
                for e in E1:
                    if u in e and all(mapping[x] != -1 for x in e):
                        if tuple(sorted(mapping[x] for x in e)) not in E2set:
                            ok = False
                            break
                if ok and bt(idx + 1):
                    return True
                used[w] = False
                mapping[u] = -1
        return False
    return bt(0)

def disjoint_matchings(E, n):
    """Return list of all n-edge pairwise-disjoint tuples (indices into E)."""
    m = len(E)
    vmasks = []
    for e in E:
        mask = 0
        for v in e:
            mask |= (1 << v)
        vmasks.append(mask)
    out = []
    if n == 2:
        for i in range(m):
            mi = vmasks[i]
            for j in range(i + 1, m):
                if (mi & vmasks[j]) == 0:
                    out.append((i, j))
    elif n == 3:
        for i in range(m):
            mi = vmasks[i]
            for j in range(i + 1, m):
                if (mi & vmasks[j]) != 0:
                    continue
                mij = mi | vmasks[j]
                for k in range(j + 1, m):
                    if (mij & vmasks[k]) == 0:
                        out.append((i, j, k))
    else:
        raise ValueError(n)
    return out

def find_avoiding_coloring(E, n, mode):
    """
    Exact independent backtracking solver!
    mode == '2': 2-coloring avoiding monochromatic n-matching.
    mode == 'Z2': Z_2-coloring avoiding zero-sum n-matching (n must be 2).
    mode == 'Z3': Z_3-coloring avoiding zero-sum 3-matching (n must be 3).
    Returns a valid avoiding coloring list if one exists (so does NOT arrow), else None (ARROWS!).
    """
    m = len(E)
    matchings = disjoint_matchings(E, n)
    if not matchings:
        return [0] * m
    adj_m = [[] for _ in range(m)]
    for mt in matchings:
        for idx in mt:
            adj_m[idx].append(mt)
    num_c = 3 if mode == 'Z3' else 2
    col = [-1] * m

    def violates(idx, c):
        col[idx] = c
        for mt in adj_m[idx]:
            vals = [col[x] for x in mt]
            if -1 not in vals:
                if mode == '2':
                    if all(v == vals[0] for v in vals):
                        col[idx] = -1
                        return True
                elif mode == 'Z2':
                    if (vals[0] + vals[1]) % 2 == 0:
                        col[idx] = -1
                        return True
                elif mode == 'Z3':
                    if (vals[0] + vals[1] + vals[2]) % 3 == 0:
                        col[idx] = -1
                        return True
        col[idx] = -1
        return False

    # WLOG fix col[0] = 0 (both monochromatic and Z_n zero-sum are invariant under global shift!)
    if mode in ('2', 'Z2', 'Z3'):
        col[0] = 0
        assigned = 1
    else:
        assigned = 0

    def bt(done_cnt):
        if done_cnt == m:
            return col[:]
        # MRV heuristic: pick unassigned edge with fewest legal colors (tie: highest adj_m degree)
        best_e = -1
        best_opts = None
        for i in range(m):
            if col[i] == -1:
                opts = [c for c in range(num_c) if not violates(i, c)]
                if not opts:
                    return None
                if best_opts is None or len(opts) < len(best_opts) or (
                    len(opts) == len(best_opts) and len(adj_m[i]) > len(adj_m[best_e])
                ):
                    best_e = i
                    best_opts = opts
                    if len(best_opts) == 1:
                        break
        for c in best_opts:
            col[best_e] = c
            res = bt(done_cnt + 1)
            if res is not None:
                return res
            col[best_e] = -1
        return None

    return bt(assigned)

def verify_ex_7_k53_and_count(H_list):
    """Independently prove ex(7, K_5^3) = 30 and exactly 4 non-iso extremal 3-graphs on 7v."""
    all_edges = list(combinations(range(7), 3))
    assert len(all_edges) == 35
    eidx = {e: i for i, e in enumerate(all_edges)}
    cliques = []
    for S in combinations(range(7), 5):
        mask = 0
        for e in combinations(S, 3):
            mask |= (1 << eidx[e])
        cliques.append(mask)
    assert len(cliques) == 21
    # Check each edge hits how many cliques
    edge_hits = [0] * 35
    for cm in cliques:
        for i in range(35):
            if (cm >> i) & 1:
                edge_hits[i] += 1
    # Each edge lies in C(4,2)=6 copies of K_5^3!
    assert all(h == 6 for h in edge_hits)
    # No 4-edge transversal exists (4 * 6 = 24 >= 21, so check by exact backtracking!)
    # Branch on ANY edge hitting the first uncovered clique (no invalid index-ordering cut!).
    def find_hitting(k, covered_mask, chosen, full_out=None, seen_sets=None):
        if covered_mask == (1 << 21) - 1:
            if full_out is not None:
                key = tuple(sorted(chosen))
                if key not in seen_sets:
                    seen_sets.add(key)
                    full_out.append(key)
                return False
            return True
        if k == 0:
            return False
        # Pick the uncovered clique with the fewest unpicked hitting edges (exact MRV)
        first = 0
        while (covered_mask >> first) & 1:
            first += 1
        cm = cliques[first]
        chosen_set = set(chosen)
        for i in range(35):
            if ((cm >> i) & 1) and i not in chosen_set:
                nc = covered_mask
                for ci in range(21):
                    if (cliques[ci] >> i) & 1:
                        nc |= (1 << ci)
                rem = 21 - bin(nc).count("1")
                if rem > 6 * (k - 1):
                    continue
                chosen.append(i)
                if find_hitting(k - 1, nc, chosen, full_out, seen_sets):
                    return True
                chosen.pop()
        return False

    assert not find_hitting(4, 0, []), "Found a 4-edge transversal of K_5^3 in K_7^3!"
    print("[PASS] Exhaustive proof: no 4-edge hitting set for K_5^3 in K_7^3 => ex(7, K_5^3) <= 30")

    # Enumerate ALL 5-edge hitting sets
    hs5 = []
    find_hitting(5, 0, [], hs5, set())
    print(f"[PASS] Raw 5-edge hitting sets of K_5^3 in K_7^3: {len(hs5)} (ex(7,K_5^3)=30)")
    assert len(hs5) > 0

    # Classify up to isomorphism via complement (5-edge 3-graph isomorphism — super fast!)
    reps_comp = []
    for hs in hs5:
        comp = [all_edges[i] for i in hs]
        if not any(are_isomorphic(7, comp, rc) for rc in reps_comp):
            reps_comp.append(comp)
    assert len(reps_comp) == 4, f"Expected 4 non-iso extremal 3-graphs, got {len(reps_comp)}"
    print(f"[PASS] Exact non-isomorphic 30-edge K_5^3-free 3-graphs on 7v: {len(reps_comp)}")

    # Verify author's H_235_1..4 match all 4 isomorphism classes bijectively
    matched = set()
    for name, H in H_list:
        Hset = set(H)
        comp = [e for e in all_edges if e not in Hset]
        assert len(comp) == 5
        hit = [idx for idx, rc in enumerate(reps_comp) if are_isomorphic(7, comp, rc)]
        assert len(hit) == 1
        matched.add(hit[0])
    assert matched == {0, 1, 2, 3}, f"Author H_235_1..4 only covered {matched}"
    print("[PASS] Author H_235_1..4 cover ALL 4/4 non-isomorphic ex(7, K_5^3)=30 classes!")

def has_triangle(N, E):
    adj = set(E)
    for a, b, c in combinations(range(N), 3):
        if (a, b) in adj and (a, c) in adj and (b, c) in adj:
            return True
    return False

def is_connected(N, E):
    adj = [set() for _ in range(N)]
    for e in E:
        for u in e:
            for v in e:
                if u != v:
                    adj[u].add(v)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == N

def main():
    defs = load_lean_defs(LEAN_PATH)
    for name in ["W_C5", "W_K221", "W_K5e", "G_T83", "G_C5K3bar", "G_min12A", "G_min12B",
                 "H_235_1", "H_235_2", "H_235_3", "H_235_4", "K4", "K7", "K6_3",
                 "NC_K44", "NC_K73_minus_K53"]:
        assert name in defs, f"Missing {name}"

    # Case 1 & 2: (2,2,4) & (2,2,5) on 5v
    for name, l_lim, sat_expect in [("W_C5", 4, False), ("W_K221", 4, True), ("W_C5", 5, False), ("W_K5e", 5, True)]:
        E = defs[name]
        check_hypergraph(5, 2, E, name)
        assert is_clique_free(5, 2, l_lim, E)
        assert is_clique_saturated(5, 2, l_lim, E) == sat_expect
        assert is_connected(5, E)
        assert find_avoiding_coloring(E, 2, '2') is None
        assert find_avoiding_coloring(E, 2, 'Z2') is None
    assert not are_isomorphic(5, defs["W_C5"], defs["W_K221"])
    assert not are_isomorphic(5, defs["W_C5"], defs["W_K5e"])
    print("[PASS] Cases (2,2,4) & (2,2,5) independently verified (both connected, K_l-free, arrow 2 & Z_2, non-iso)")

    # Case 3: (3,2,4) on 8v
    for name, sat_expect, tri_expect in [
        ("G_T83", True, True),
        ("G_C5K3bar", True, True),
        ("G_min12A", False, True),
        ("G_min12B", False, False),
    ]:
        E = defs[name]
        check_hypergraph(8, 2, E, name)
        assert is_clique_free(8, 2, 4, E)
        assert is_clique_saturated(8, 2, 4, E) == sat_expect
        assert has_triangle(8, E) == tri_expect
        assert is_connected(8, E)
        assert find_avoiding_coloring(E, 3, 'Z3') is None, f"{name} has Z3-avoiding coloring!"
        assert find_avoiding_coloring(E, 3, '2') is None, f"{name} has 2-avoiding coloring!"
    assert not are_isomorphic(8, defs["G_T83"], defs["G_C5K3bar"])
    assert not are_isomorphic(8, defs["G_min12A"], defs["G_min12B"])
    print("[PASS] Case (3,2,4) independently verified: sat pair (21e vs 20e) & min12 pair (tri vs V_8), all connected, exact Z_3 & 2 arrowing!")

    # Case 4: (2,3,5) on 7v
    H_list = [(nm, defs[nm]) for nm in ["H_235_1", "H_235_2", "H_235_3", "H_235_4"]]
    for name, E in H_list:
        check_hypergraph(7, 3, E, name)
        assert len(E) == 30
        assert is_clique_free(7, 3, 5, E)
        assert is_clique_saturated(7, 3, 5, E)
        assert is_connected(7, E)
        assert find_avoiding_coloring(E, 2, '2') is None
        assert find_avoiding_coloring(E, 2, 'Z2') is None
    assert not are_isomorphic(7, defs["H_235_1"], defs["H_235_4"])
    verify_ex_7_k53_and_count(H_list)
    print("[PASS] Case (2,3,5) independently verified: all 4 extremal 30e 3-graphs arrow 2 & Z_2!")

    # Lower bounds on (r+1)n - 2
    assert find_avoiding_coloring(defs["K4"], 2, '2') is not None
    assert find_avoiding_coloring(defs["K4"], 2, 'Z2') is not None
    assert find_avoiding_coloring(defs["K7"], 3, '2') is not None
    assert find_avoiding_coloring(defs["K7"], 3, 'Z3') is not None
    assert find_avoiding_coloring(defs["K6_3"], 2, '2') is not None
    assert find_avoiding_coloring(defs["K6_3"], 2, 'Z2') is not None
    print("[PASS] Lower bounds K_4, K_7, K_6^3 verified (avoiding colorings exist)")

    # Negative controls: author's NC + corrupted mutations!
    assert is_clique_free(8, 2, 4, defs["NC_K44"]) and find_avoiding_coloring(defs["NC_K44"], 3, '2') is not None
    assert is_clique_free(7, 3, 5, defs["NC_K73_minus_K53"]) and find_avoiding_coloring(defs["NC_K73_minus_K53"], 2, '2') is not None
    # Remove one edge from C_5 -> P_5 MUST NOT arrow (2K_2)_2
    p5 = defs["W_C5"][:-1]
    assert find_avoiding_coloring(p5, 2, '2') is not None
    # Remove one edge from G_min12B (11 edges!) -> MUST NOT arrow (3K_2)_{Z_3}
    min11 = defs["G_min12B"][:-1]
    assert find_avoiding_coloring(min11, 3, 'Z3') is not None
    # Add missing edge [0, 1] to K_{2,2,1} -> MUST NOT be K_4-free
    assert not is_clique_free(5, 2, 4, defs["W_K221"] + [(0, 1)])
    # Isomorphism self-check: Wagner V_8 with relabeled vertices MUST be isomorphic to G_min12B
    perm = [1, 2, 3, 4, 5, 6, 7, 0]
    relabel = [tuple(sorted((perm[u], perm[v]))) for u, v in defs["G_min12B"]]
    assert are_isomorphic(8, defs["G_min12B"], relabel)
    print("[PASS] 6/6 negative controls verified (NC_K44, NC_K73-K53, P_5, min11, K_{2,2,1}+e, iso-relabel)")
    print("ALL INDEPENDENT VERIFY-COMB-3 CHECKS PASSED FOR 2225453")

if __name__ == "__main__":
    main()
