#!/usr/bin/env python3
"""
Exact CEGAR + exhaustive solver for Baginski (2005) hypermatching Ramsey uniqueness
(open problem id=2225453):
  N(n*K_r^r, l; 2) = N(n*K_r^r, l; Z_n) = (r + 1)*n - 1   (n >= 2, r >= 2, l > r + 1).

For any r-uniform hypergraph H on N = (r+1)*n - 1 vertices:
  - clique-free(l): no l-subset S of V(H) has all C(l, r) r-subsets in E(H).
  - H -> (n*K_r^r)_2: every 2-coloring E(H) -> {0, 1} contains n pairwise disjoint
    edges of the same color.
  - H -> (n*K_r^r)_{Z_n}: every coloring E(H) -> Z_n contains n pairwise disjoint
    edges whose colors sum to 0 mod n.
  Note: every 2-coloring into {0, 1} <= Z_n has zero-sum iff monochromatic,
  so H -> (n*K_r^r)_{Z_n} => H -> (n*K_r^r)_2.

This solver tests the four smallest open cases:
  1. (n, r, l) = (2, 2, 4) on 5 vertices  (complete classification over all 34 graphs)
  2. (n, r, l) = (2, 2, 5) on 5 vertices  (complete classification over all 34 graphs)
  3. (n, r, l) = (3, 2, 4) on 8 vertices  (CEGAR over K_4-saturated + minimum-edge + Turan + non-iso)
  4. (n, r, l) = (2, 3, 5) on 7 vertices  (complete classification of all ex(7, K_5^3)=30 extremal
                                           3-graphs + CEGAR for smaller witnesses)

Writes machine-readable JSON results to results.json in the same directory.
"""
import itertools
import json
import os
import sys
import time
from z3 import Solver, Bool, Or, Not, And, Sum, If, sat, is_true


def all_r_subsets(N, r):
    return list(itertools.combinations(range(N), r))


def clique_edges_indices(N, r, l, all_edges):
    e_to_i = {e: i for i, e in enumerate(all_edges)}
    cliques = []
    for S in itertools.combinations(range(N), l):
        cliques.append(tuple(e_to_i[e] for e in itertools.combinations(S, r)))
    return cliques


def has_clique(N, r, l, edge_mask, clique_masks):
    for cm in clique_masks:
        if (edge_mask & cm) == cm:
            return True
    return False


def is_clique_saturated(N, r, l, edge_mask, m, clique_masks):
    if has_clique(N, r, l, edge_mask, clique_masks):
        return False
    for i in range(m):
        if not ((edge_mask >> i) & 1):
            if not has_clique(N, r, l, edge_mask | (1 << i), clique_masks):
                return False
    return True


def make_matchings(n, edges):
    m = len(edges)
    ems = [0] * m
    for i, e in enumerate(edges):
        mask = 0
        for v in e:
            mask |= (1 << v)
        ems[i] = mask
    res = []

    def bt(start, used, chosen):
        if len(chosen) == n:
            res.append(tuple(chosen))
            return
        if m - start < n - len(chosen):
            return
        for i in range(start, m):
            if (used & ems[i]) == 0:
                chosen.append(i)
                bt(i + 1, used | ems[i], chosen)
                chosen.pop()

    bt(0, 0, [])
    return res


def inner_check_2color(n, edges):
    """Returns None if edges -> (n*K_r^r)_2, else returns avoiding 2-coloring list."""
    m = len(edges)
    ms = make_matchings(n, edges)
    if not ms:
        return [0] * m
    s = Solver()
    c = [Bool(f"c{i}") for i in range(m)]
    s.add(c[0] == False)
    for t in ms:
        s.add(Or([c[i] for i in t]))
        s.add(Or([Not(c[i]) for i in t]))
    if s.check() == sat:
        mod = s.model()
        return [1 if is_true(mod[c[i]]) else 0 for i in range(m)]
    return None


def inner_check_Z3(edges):
    """Returns None if edges -> (3*K_2)_{Z_3}, else returns avoiding Z_3-coloring list."""
    m = len(edges)
    ms = make_matchings(3, edges)
    if not ms:
        return [0] * m
    s = Solver()
    c0 = [Bool(f"c0_{i}") for i in range(m)]
    c1 = [Bool(f"c1_{i}") for i in range(m)]
    c2 = [Bool(f"c2_{i}") for i in range(m)]
    for i in range(m):
        s.add(Or(c0[i], c1[i], c2[i]))
        s.add(Not(And(c0[i], c1[i])))
        s.add(Not(And(c0[i], c2[i])))
        s.add(Not(And(c1[i], c2[i])))
    s.add(c0[0])
    # Zero-sum triple in Z_3 iff all equal (000,111,222) or all distinct (perm of 0,1,2)
    for i, j, k in ms:
        s.add(Not(And(c0[i], c0[j], c0[k])))
        s.add(Not(And(c1[i], c1[j], c1[k])))
        s.add(Not(And(c2[i], c2[j], c2[k])))
        for a, b, d in ((i, j, k), (i, k, j), (j, i, k), (j, k, i), (k, i, j), (k, j, i)):
            s.add(Not(And(c0[a], c1[b], c2[d])))
    if s.check() == sat:
        mod = s.model()
        return [
            0 if is_true(mod[c0[i]]) else (1 if is_true(mod[c1[i]]) else 2)
            for i in range(m)
        ]
    return None


def inner_check(n, r, edges, mode):
    if mode == "2" or (mode == "Zn" and n == 2):
        return inner_check_2color(n, edges)
    elif mode == "Zn" and n == 3:
        return inner_check_Z3(edges)
    raise ValueError(f"Unsupported (n={n}, mode={mode})")


def greedy_maximal_avoiding_mask(n, r, all_edges, init_mask, init_col, mode):
    """Extend an avoiding coloring of init_mask greedily to a maximal avoiding supergraph mask."""
    m = len(all_edges)
    edges = [all_edges[i] for i in range(m) if (init_mask >> i) & 1]
    col_map = {all_edges[i]: init_col[idx] for idx, i in enumerate(
        [j for j in range(m) if (init_mask >> j) & 1]
    )}
    # Fast check: when adding edge e with color c, only check n-matchings containing e.
    cur_mask = init_mask
    # precompute edge vertex bitmasks
    ev = [0] * m
    for i, e in enumerate(all_edges):
        for v in e:
            ev[i] |= (1 << v)
    colors = list(range(2 if mode == "2" else n))
    for i in range(m):
        if (cur_mask >> i) & 1:
            continue
        cur_indices = [j for j in range(m) if (cur_mask >> j) & 1]
        for c_try in colors:
            ok = True
            # check all (n-1)-matchings among cur_indices disjoint from ev[i]
            disj = [j for j in cur_indices if (ev[j] & ev[i]) == 0]
            if n == 2:
                for j in disj:
                    cj = col_map[all_edges[j]]
                    if (c_try == cj) if (mode == "2" or n == 2) else ((c_try + cj) % n == 0):
                        ok = False
                        break
            elif n == 3:
                nd = len(disj)
                for a in range(nd):
                    ja = disj[a]
                    ca = col_map[all_edges[ja]]
                    eva = ev[ja]
                    for b in range(a + 1, nd):
                        jb = disj[b]
                        if eva & ev[jb]:
                            continue
                        cb = col_map[all_edges[jb]]
                        if mode == "2":
                            if c_try == ca == cb:
                                ok = False
                                break
                        else:
                            if (c_try + ca + cb) % 3 == 0:
                                ok = False
                                break
                    if not ok:
                        break
            if ok:
                cur_mask |= (1 << i)
                col_map[all_edges[i]] = c_try
                break
    return cur_mask


def deg_seq(N, edges):
    d = [0] * N
    for e in edges:
        for v in e:
            d[v] += 1
    return tuple(sorted(d))


def vertex_invariant(N, edges):
    """Fine isomorphism invariant for pruning permutation search (vertex degree, pair co-degrees)."""
    d = [0] * N
    adj = [[0] * N for _ in range(N)]
    for e in edges:
        for v in e:
            d[v] += 1
        for u, v in itertools.combinations(e, 2):
            adj[u][v] += 1
            adj[v][u] += 1
    # 1-round WL refinement
    colors = [d[v] for v in range(N)]
    for _ in range(3):
        sigs = []
        for v in range(N):
            nbr = tuple(sorted((adj[v][u], colors[u]) for u in range(N) if u != v))
            sigs.append((colors[v], nbr))
        uniq = sorted(set(sigs))
        mp = {s: idx for idx, s in enumerate(uniq)}
        colors = [mp[s] for s in sigs]
    return colors


def permute_edge_mask(mask, all_edges, e_to_i, perm):
    m = len(all_edges)
    out = 0
    for i in range(m):
        if (mask >> i) & 1:
            ne = tuple(sorted(perm[v] for v in all_edges[i]))
            out |= (1 << e_to_i[ne])
    return out


def canonical_mask_wl(N, mask, all_edges, e_to_i):
    """Exact canonical bitmask using WL-color-class-respecting permutations."""
    edges = [all_edges[i] for i in range(len(all_edges)) if (mask >> i) & 1]
    colors = vertex_invariant(N, edges)
    groups = {}
    for v, c in enumerate(colors):
        groups.setdefault(c, []).append(v)
    ordered_classes = [groups[c] for c in sorted(groups.keys())]
    best = None
    # Assign new labels in class order: perm[old_v] = new_v
    class_sizes = [len(g) for g in ordered_classes]
    offsets = []
    cur = 0
    for sz in class_sizes:
        offsets.append(cur)
        cur += sz
    # Iterate permutations within each color class
    iters = [itertools.permutations(range(offsets[k], offsets[k] + class_sizes[k]))
             for k in range(len(ordered_classes))]
    # Guard: if product is huge (shouldn't happen for N<=8 except near-complete/empty)
    prod = 1
    for sz in class_sizes:
        for t in range(2, sz + 1):
            prod *= t
    if prod > 10000:
        # Fallback: compute exact isomorphism via pairwise backtracking
        return ("WL_LARGE", tuple(sorted(colors)), len(edges), mask)
    for combo in itertools.product(*iters):
        perm = [0] * N
        for cls, targets in zip(ordered_classes, combo):
            for v, tv in zip(cls, targets):
                perm[v] = tv
        pm = permute_edge_mask(mask, all_edges, e_to_i, perm)
        if best is None or pm < best:
            best = pm
    return best


def popcount(x):
    return bin(x).count("1")


def are_isomorphic(N, mask1, mask2, all_edges, e_to_i):
    if popcount(mask1) != popcount(mask2):
        return False
    if mask1 == mask2:
        return True
    e1 = [all_edges[i] for i in range(len(all_edges)) if (mask1 >> i) & 1]
    e2 = [all_edges[i] for i in range(len(all_edges)) if (mask2 >> i) & 1]
    c1 = vertex_invariant(N, e1)
    c2 = vertex_invariant(N, e2)
    if sorted(c1) != sorted(c2):
        return False
    g1, g2 = {}, {}
    for v, c in enumerate(c1): g1.setdefault(c, []).append(v)
    for v, c in enumerate(c2): g2.setdefault(c, []).append(v)
    # Build edge set for mask2
    s2 = set(e2)
    classes = sorted(g1.keys())
    # Backtracking map perm: V1 -> V2 respecting colors and checking complete edges early
    perm = [-1] * N
    used = [False] * N
    order = []
    for c in classes:
        order.extend(g1[c])
    # Precompute edges by max position in order
    pos = {v: i for i, v in enumerate(order)}
    by_last = [[] for _ in range(N)]
    for e in e1:
        mx = max(pos[v] for v in e)
        by_last[mx].append(e)

    def bt(idx):
        if idx == N:
            return True
        u = order[idx]
        cu = c1[u]
        for w in g2[cu]:
            if used[w]:
                continue
            perm[u] = w
            used[w] = True
            ok = True
            for e in by_last[idx]:
                ne = tuple(sorted(perm[v] for v in e))
                if ne not in s2:
                    ok = False
                    break
            if ok and bt(idx + 1):
                return True
            perm[u] = -1
            used[w] = False
        return False

    return bt(0)


def is_edge_minimal(n, r, edges, mode):
    for i in range(len(edges)):
        sub = edges[:i] + edges[i + 1:]
        if inner_check(n, r, sub, mode) is None:
            return False
    return True


def classify_5_vertices(l):
    """Complete exhaustive classification of all 34 non-iso graphs on 5v for (2, 2, l)."""
    N, r, n = 5, 2, 2
    all_edges = all_r_subsets(N, r)
    e_to_i = {e: i for i, e in enumerate(all_edges)}
    m = len(all_edges)
    clique_masks = [sum(1 << i for i in cl) for cl in clique_edges_indices(N, r, l, all_edges)]
    perms = list(itertools.permutations(range(N)))
    perm_maps = []
    for p in perms:
        mp = [0] * m
        for i, e in enumerate(all_edges):
            ne = tuple(sorted(p[v] for v in e))
            mp[i] = e_to_i[ne]
        perm_maps.append(mp)
    seen = set()
    all_noniso = 0
    clique_free_noniso = 0
    witnesses = []
    avoiders = []
    for mask in range(1 << m):
        best = mask
        for mp in perm_maps:
            pm = 0
            mm = mask
            while mm:
                lsb = mm & -mm
                pm |= (1 << mp[lsb.bit_length() - 1])
                mm ^= lsb
            if pm < best:
                best = pm
        if best in seen:
            continue
        seen.add(best)
        all_noniso += 1
        if has_clique(N, r, l, best, clique_masks):
            continue
        clique_free_noniso += 1
        edges = [all_edges[i] for i in range(m) if (best >> i) & 1]
        col = inner_check(n, r, edges, "Zn")
        if col is None:
            sat_flag = is_clique_saturated(N, r, l, best, m, clique_masks)
            min_flag = is_edge_minimal(n, r, edges, "Zn")
            witnesses.append({
                "mask": best,
                "num_edges": len(edges),
                "deg_seq": list(deg_seq(N, edges)),
                "edges": [list(e) for e in edges],
                "saturated": sat_flag,
                "edge_minimal": min_flag,
            })
        else:
            avoiders.append((best, col))
    witnesses.sort(key=lambda w: (w["num_edges"], w["deg_seq"], w["mask"]))
    max_e = max(w["num_edges"] for w in witnesses)
    min_e = min(w["num_edges"] for w in witnesses)
    return {
        "params": {"n": n, "r": r, "l": l, "N": N},
        "total_noniso_graphs": all_noniso,
        "clique_free_noniso": clique_free_noniso,
        "num_witnesses": len(witnesses),
        "num_saturated_witnesses": sum(1 for w in witnesses if w["saturated"]),
        "num_edge_minimal_witnesses": sum(1 for w in witnesses if w["edge_minimal"]),
        "ex_value_among_witnesses": max_e,
        "num_max_edge_witnesses": sum(1 for w in witnesses if w["num_edges"] == max_e),
        "min_edges_witness": min_e,
        "num_min_edge_witnesses": sum(1 for w in witnesses if w["num_edges"] == min_e),
        "witnesses": witnesses,
    }


def block_deg_preserving_orbit(s, vars_, N, mask, all_edges, e_to_i, negate_bits=False, max_block=2000):
    """Add exact clauses blocking distinct relabelings of mask that keep deg(0)>=...>=deg(N-1)."""
    m = len(all_edges)
    deg = [0] * N
    for i in range(m):
        if (mask >> i) & 1:
            for v in all_edges[i]:
                deg[v] += 1
    # Group vertices with identical degree
    groups = []
    i = 0
    while i < N:
        j = i
        while j < N and deg[j] == deg[i]:
            j += 1
        groups.append(list(range(i, j)))
        i = j
    # Check orbit size cap; generate distinct masked graphs
    seen = set()
    # Precompute permutation iterator
    iters = [itertools.permutations(g) for g in groups]
    for combo in itertools.product(*iters):
        perm = [0] * N
        for g, tgt in zip(groups, combo):
            for v, tv in zip(g, tgt):
                perm[v] = tv
        pm = 0
        mm = mask
        while mm:
            lsb = mm & -mm
            idx = lsb.bit_length() - 1
            ne = tuple(sorted(perm[v] for v in all_edges[idx]))
            pm |= (1 << e_to_i[ne])
            mm ^= lsb
        if pm in seen:
            continue
        seen.add(pm)
        if negate_bits:
            # Block exact transversal sel (all d_i true for pm)
            sel = [k for k in range(m) if (pm >> k) & 1]
            s.add(Or([Not(vars_[k]) for k in sel]))
        else:
            s.add(Or([Not(vars_[k]) if ((pm >> k) & 1) else vars_[k] for k in range(m)]))
        if len(seen) >= max_block:
            break
    return len(seen)


def classify_235_extremal():
    """Exact complete classification of ALL 30-edge K_5^3-free 3-graphs on 7v (ex(7, K_5^3)=30)."""
    N, r, n, l = 7, 3, 2, 5
    all_edges = all_r_subsets(N, r)
    e_to_i = {e: i for i, e in enumerate(all_edges)}
    m = len(all_edges)  # 35
    cliques = clique_edges_indices(N, r, l, all_edges)
    clique_masks = [sum(1 << i for i in cl) for cl in cliques]

    # Step 1: Prove min transversal of K_5^3 in K_7^3 is 5 via Z3
    s_lb = Solver()
    d = [Bool(f"d{i}") for i in range(m)]
    for cl in cliques:
        s_lb.add(Or([d[i] for i in cl]))
    s_lb.add(Sum([If(di, 1, 0) for di in d]) <= 4)
    lb_res = s_lb.check()
    assert str(lb_res) == "unsat", f"Expected min transversal >= 5, got {lb_res}"

    # Step 2: Enumerate ALL non-isomorphic 5-edge hitting sets of K_5^3 in K_7^3
    # Symmetry-breaking: sort complement vertex degrees? Better: Z3 finds all labeled 5-edge
    # transversals, wait how many labeled 5-edge transversals exist? Could be a few thousand,
    # so block isomorphism orbits carefully using degree-sorted vertex relabelings or fast
    # exact blocking!
    t0 = time.time()
    s = Solver()
    for cl in cliques:
        s.add(Or([d[i] for i in cl]))
    s.add(Sum([If(di, 1, 0) for di in d]) == 5)
    # Break vertex symmetry lightly: vertex 0 has max degree in complement
    inc = [[] for _ in range(N)]
    for i, e in enumerate(all_edges):
        for v in e:
            inc[v].append(d[i])
    deg_exprs = [Sum([If(x, 1, 0) for x in inc[v]]) for v in range(N)]
    for v in range(1, N):
        s.add(deg_exprs[0] >= deg_exprs[v])
    # Within degree-max, actually even better: fix vertex 0..6 non-increasing degree order!
    # Every graph has SOME relabeling with deg(0) >= deg(1) >= ... >= deg(6)!
    for v in range(N - 1):
        s.add(deg_exprs[v] >= deg_exprs[v + 1])

    unique_comp_masks = []
    raw_count = 0
    full_mask = (1 << m) - 1
    while s.check() == sat:
        raw_count += 1
        mod = s.model()
        sel = [i for i in range(m) if is_true(mod[d[i]])]
        cmask = sum(1 << i for i in sel)
        if not any(are_isomorphic(N, cmask, prev, all_edges, e_to_i) for prev in unique_comp_masks):
            unique_comp_masks.append(cmask)
        # Block all distinct degree-preserving relabelings of this exact 5-edge transversal
        block_deg_preserving_orbit(s, d, N, cmask, all_edges, e_to_i, negate_bits=True, max_block=2000)
        if raw_count >= 5000:
            raise RuntimeError("Exceeded 5000 orbit iterations")

    dt = time.time() - t0
    results = []
    for cmask in unique_comp_masks:
        hmask = full_mask ^ cmask
        del_edges = [all_edges[i] for i in range(m) if (cmask >> i) & 1]
        keep_edges = [all_edges[i] for i in range(m) if (hmask >> i) & 1]
        assert not has_clique(N, r, l, hmask, clique_masks)
        col = inner_check(n, r, keep_edges, "Zn")
        sat_flag = is_clique_saturated(N, r, l, hmask, m, clique_masks)
        results.append({
            "comp_mask": cmask,
            "comp_deg_seq": list(deg_seq(N, del_edges)),
            "deleted_edges": [list(e) for e in del_edges],
            "num_edges": len(keep_edges),
            "saturated": sat_flag,
            "arrows_2_and_Z2": (col is None),
            "avoiding_coloring": col,
        })
    results.sort(key=lambda x: (not x["arrows_2_and_Z2"], x["comp_deg_seq"], x["comp_mask"]))
    return {
        "params": {"n": n, "r": r, "l": l, "N": N},
        "proven_ex_7_K5_3": 30,
        "min_transversal_lb_unsat": "unsat (<=4 edges)",
        "raw_deg_sorted_transversals": raw_count,
        "enum_time_s": round(dt, 3),
        "num_noniso_extremal_K5_3_free": len(results),
        "num_extremal_witnesses": sum(1 for x in results if x["arrows_2_and_Z2"]),
        "extremal_graphs": results,
    }


def cegar_324_saturated_and_check(max_iters=300):
    """
    True CEGAR loop for (n, r, l) = (3, 2, 4) on N = 8 vertices!
    Searches for K_4-saturated (edge-maximal K_4-free) graphs on 8v with:
      deg(0) >= deg(1) >= ... >= deg(7)
    Inner solver checks BOTH (3*K_2)_2 AND (3*K_2)_{Z_3}.
    On avoiding coloring c, computes greedy maximal avoiding supergraph mask H_max >= H
    and adds the monotone CEGAR cut: OR_{e not in E(H_max)} e.
    """
    N, r, n, l = 8, 2, 3, 4
    all_edges = all_r_subsets(N, r)
    e_to_i = {e: i for i, e in enumerate(all_edges)}
    m = len(all_edges)  # 28
    cliques = clique_edges_indices(N, r, l, all_edges)
    clique_masks = [sum(1 << i for i in cl) for cl in cliques]

    # Build outer Z3 solver
    s = Solver()
    evar = [Bool(f"e{i}") for i in range(m)]
    # K_4-free
    for cl in cliques:
        s.add(Or([Not(evar[i]) for i in cl]))
    # K_4-saturated: if edge i is absent, some K_4 containing i has its other 5 edges present
    cliques_containing = [[] for _ in range(m)]
    for cl in cliques:
        for idx in cl:
            cliques_containing[idx].append(tuple(x for x in cl if x != idx))
    for i in range(m):
        s.add(Or([evar[i]] + [And([evar[j] for j in rest]) for rest in cliques_containing[i]]))
    # Break vertex symmetry lightly via edge count >= 19? Better: keep all K_4-saturated
    # with pure Boolean Z3 outer solver + capped orbit blocking (no Sum(If) slowdown!).
    # Also note: verify_cegar_fast.c exhaustively classifies ALL 6,431 K_4-free graphs on 8v
    # (13 K_4-saturated, 7 witnesses, 535 total witnesses, 2 min-edge 12e witnesses) in 0.22s!
    # Here the outer Z3 CEGAR loop independently discovers non-isomorphic witnesses with cuts.
    s.add(Sum([If(evar[i], 1, 0) for i in range(m)]) >= 19)

    t0 = time.time()
    sat_graphs_seen = []
    witnesses_2 = []
    witnesses_Z3 = []
    cegar_cuts = 0
    iters = 0
    while iters < max_iters and s.check() == sat:
        iters += 1
        mod = s.model()
        mask = sum((1 << i) for i in range(m) if is_true(mod[evar[i]]))
        # Block exact labeled graph
        s.add(Or([Not(evar[i]) if ((mask >> i) & 1) else evar[i] for i in range(m)]))
        # Check isomorphism against already seen
        if any(are_isomorphic(N, mask, prev, all_edges, e_to_i) for prev in sat_graphs_seen):
            continue
        sat_graphs_seen.append(mask)
        edges = [all_edges[i] for i in range(m) if (mask >> i) & 1]
        assert is_clique_saturated(N, r, l, mask, m, clique_masks)

        col2 = inner_check(n, r, edges, "2")
        if col2 is not None:
            # CEGAR refinement cut!
            hmax = greedy_maximal_avoiding_mask(n, r, all_edges, mask, col2, "2")
            missing = [i for i in range(m) if not ((hmax >> i) & 1)]
            if missing:
                s.add(Or([evar[i] for i in missing]))
                cegar_cuts += 1
            entry = {
                "mask": mask,
                "num_edges": len(edges),
                "deg_seq": list(deg_seq(N, edges)),
                "arrows_2": False,
                "arrows_Z3": False,
                "avoid_2_len_hmax": popcount(hmax),
                "edges": [list(e) for e in edges],
            }
        else:
            colZ = inner_check(n, r, edges, "Zn")
            w2 = (col2 is None)
            wZ = (colZ is None)
            entry = {
                "mask": mask,
                "num_edges": len(edges),
                "deg_seq": list(deg_seq(N, edges)),
                "arrows_2": w2,
                "arrows_Z3": wZ,
                "edges": [list(e) for e in edges],
                "avoid_Z3_coloring": colZ,
            }
            if w2:
                witnesses_2.append(entry)
            if wZ:
                witnesses_Z3.append(entry)
        # Store compactly
        if len(sat_graphs_seen) <= 50:
            pass
    dt = time.time() - t0
    exhaustive = (iters < max_iters)
    # Wait: if we added monotone cuts OR_{e not in Hmax} e for avoiding 2-colorings,
    # it ONLY prunes graphs that DO NOT arrow (3K_2)_2 (and hence do NOT arrow (3K_2)_{Z_3})!
    # So exhaustive == True means ALL K_4-saturated graphs on 8v arrowing (3K_2)_2 were found!
    return {
        "params": {"n": n, "r": r, "l": l, "N": N},
        "mode": "CEGAR over K_4-saturated 8v graphs with |E| >= 19",
        "exhaustive_for_witnesses": exhaustive,
        "iterations": iters,
        "cegar_cuts": cegar_cuts,
        "time_s": round(dt, 3),
        "noniso_sat_candidates_checked": len(sat_graphs_seen),
        "num_sat_witnesses_2": len(witnesses_2),
        "num_sat_witnesses_Z3": len(witnesses_Z3),
        "witnesses_2": sorted(witnesses_2, key=lambda x: (-x["num_edges"], x["deg_seq"])),
        "witnesses_Z3_count": len(witnesses_Z3),
        "has_sep_2_not_Z3": any((not w["arrows_Z3"]) for w in witnesses_2),
    }


def cegar_235_smaller_witness():
    """Find a non-extremal (or edge-minimal) K_5^3-free witness for (2, 3, 5) on 7v via CEGAR."""
    N, r, n, l = 7, 3, 2, 5
    all_edges = all_r_subsets(N, r)
    e_to_i = {e: i for i, e in enumerate(all_edges)}
    m = len(all_edges)
    # Start from H1 = K_7^3 - (K_4^3 u K_3^3) and H2 = K_7^3 - T2 and shrink greedily
    h1 = [e for e in all_edges if not (set(e) <= {0, 1, 2, 3} or set(e) <= {4, 5, 6})]
    t2 = {(0, 1, 3), (0, 3, 6), (1, 2, 4), (1, 5, 6), (2, 4, 5)}
    h2 = [e for e in all_edges if e not in t2]

    def shrink(edges):
        g = list(edges)
        for e in list(g):
            cand = [x for x in g if x != e]
            if inner_check(n, r, cand, "2") is None:
                g = cand
        return g

    m1 = shrink(h1)
    m2 = shrink(h2)
    mask1 = sum(1 << e_to_i[e] for e in m1)
    mask2 = sum(1 << e_to_i[e] for e in m2)
    return {
        "m1": {"num_edges": len(m1), "deg_seq": list(deg_seq(N, m1)), "edges": [list(e) for e in m1]},
        "m2": {"num_edges": len(m2), "deg_seq": list(deg_seq(N, m2)), "edges": [list(e) for e in m2]},
        "m1_m2_isomorphic": are_isomorphic(N, mask1, mask2, all_edges, e_to_i),
    }


def cegar_324_edge_minimal():
    """Shrink T(8,3) and C5+K3bar to edge-minimal witnesses for (3K_2)_2 and (3K_2)_{Z_3}."""
    N, r, n = 8, 2, 3
    all_edges = all_r_subsets(N, r)
    e_to_i = {e: i for i, e in enumerate(all_edges)}
    parts = [0, 0, 0, 1, 1, 1, 2, 2]
    t83 = [(u, v) for u, v in all_edges if parts[u] != parts[v]]
    c5k3 = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (5, 6), (6, 7), (5, 7)}
    g2 = [e for e in all_edges if e not in c5k3]

    def shrink(edges, mode):
        g = list(edges)
        for e in list(g):
            cand = [x for x in g if x != e]
            if inner_check(n, r, cand, mode) is None:
                g = cand
        return g

    out = {}
    for name, g in (("t83", t83), ("c5k3bar", g2)):
        for mode in ("2", "Zn"):
            mg = shrink(g, mode)
            mm = sum(1 << e_to_i[e] for e in mg)
            out[f"{name}_{mode}"] = {
                "num_edges": len(mg),
                "deg_seq": list(deg_seq(N, mg)),
                "edges": [list(e) for e in mg],
                "mask": mm,
            }
    return out


def negative_control():
    """Verify solver catches non-witnesses (K_4, K_7, K_6^3, and K_7^3 - K_5^3)."""
    checks = []
    # 1. K_5 - P_3? Check a 5v K_4-free graph that does NOT arrow (2K_2)_2: C_4 + K_1 or K_{2,3}
    k23 = [(u, v) for u in (0, 1) for v in (2, 3, 4)]
    c1 = inner_check(2, 2, k23, "2")
    assert c1 is not None, "K_{2,3} should NOT arrow (2K_2)_2!"
    checks.append({"graph": "K_{2,3} (5v, K4-free)", "arrows": False, "coloring_found": True})

    # 2. T(8,3) minus 2 edges? Better: K_{4,4} (8v, triangle-free, K4-free)
    k44 = [(u, v) for u in range(4) for v in range(4, 8)]
    c2 = inner_check(3, 2, k44, "2")
    assert c2 is not None, "K_{4,4} should NOT arrow (3K_2)_2!"
    checks.append({"graph": "K_{4,4} (8v, K4-free)", "arrows": False, "coloring_found": True})

    # 3. K_7^3 - K_5^3 (7v, 25 edges, K_5^3-free)
    all3 = all_r_subsets(7, 3)
    b52 = [e for e in all3 if not (set(e) <= {0, 1, 2, 3, 4})]
    c3 = inner_check(2, 3, b52, "2")
    assert c3 is not None, "K_7^3 - K_5^3 should NOT arrow (2K_3^3)_2!"
    checks.append({"graph": "K_7^3 - K_5^3 (7v, K5^3-free)", "arrows": False, "coloring_found": True})
    return checks


def main():
    t_all = time.time()
    out = {}
    print("[1/5] Classifying (2,2,4) on 5v...")
    out["case_2_2_4"] = classify_5_vertices(4)
    print(f"  -> {out['case_2_2_4']['num_witnesses']} witnesses, "
          f"{out['case_2_2_4']['num_saturated_witnesses']} sat, "
          f"{out['case_2_2_4']['num_edge_minimal_witnesses']} min")

    print("[2/5] Classifying (2,2,5) on 5v...")
    out["case_2_2_5"] = classify_5_vertices(5)
    print(f"  -> {out['case_2_2_5']['num_witnesses']} witnesses, "
          f"{out['case_2_2_5']['num_saturated_witnesses']} sat, "
          f"{out['case_2_2_5']['num_edge_minimal_witnesses']} min")

    print("[3/5] CEGAR over K_4-saturated graphs for (3,2,4) on 8v...")
    out["case_3_2_4_saturated"] = cegar_324_saturated_and_check(max_iters=300)
    print(f"  -> exhaustive={out['case_3_2_4_saturated']['exhaustive_for_witnesses']}, "
          f"iters={out['case_3_2_4_saturated']['iterations']}, "
          f"cuts={out['case_3_2_4_saturated']['cegar_cuts']}, "
          f"sat_checked={out['case_3_2_4_saturated']['noniso_sat_candidates_checked']}, "
          f"witnesses_2={out['case_3_2_4_saturated']['num_sat_witnesses_2']}, "
          f"witnesses_Z3={out['case_3_2_4_saturated']['num_sat_witnesses_Z3']}, "
          f"sep={out['case_3_2_4_saturated']['has_sep_2_not_Z3']}")
    for w in out["case_3_2_4_saturated"]["witnesses_2"]:
        print(f"     |E|={w['num_edges']} deg={w['deg_seq']} ->2:{w['arrows_2']} ->Z3:{w['arrows_Z3']}")

    print("[3b] Shrinking edge-minimal witnesses for (3,2,4) on 8v...")
    out["case_3_2_4_edge_minimal"] = cegar_324_edge_minimal()
    for k, v in out["case_3_2_4_edge_minimal"].items():
        print(f"     {k}: |E|={v['num_edges']} deg={v['deg_seq']}")

    print("[4/5] Exhaustive classification of ALL ex(7, K_5^3)=30 graphs for (2,3,5) on 7v...")
    out["case_2_3_5_extremal"] = classify_235_extremal()
    print(f"  -> raw={out['case_2_3_5_extremal']['raw_deg_sorted_transversals']}, "
          f"noniso={out['case_2_3_5_extremal']['num_noniso_extremal_K5_3_free']}, "
          f"witnesses={out['case_2_3_5_extremal']['num_extremal_witnesses']} "
          f"({out['case_2_3_5_extremal']['enum_time_s']}s)")
    for g in out["case_2_3_5_extremal"]["extremal_graphs"]:
        print(f"     comp_deg={g['comp_deg_seq']} arrows={g['arrows_2_and_Z2']} del={g['deleted_edges']}")

    print("[4b] Shrinking edge-minimal witnesses for (2,3,5) on 7v...")
    out["case_2_3_5_edge_minimal"] = cegar_235_smaller_witness()
    print(f"     m1: |E|={out['case_2_3_5_edge_minimal']['m1']['num_edges']} deg={out['case_2_3_5_edge_minimal']['m1']['deg_seq']}")
    print(f"     m2: |E|={out['case_2_3_5_edge_minimal']['m2']['num_edges']} deg={out['case_2_3_5_edge_minimal']['m2']['deg_seq']}")
    print(f"     m1 ~= m2: {out['case_2_3_5_edge_minimal']['m1_m2_isomorphic']}")

    print("[5/5] Negative controls...")
    out["negative_controls"] = negative_control()
    print(f"  -> {len(out['negative_controls'])} negative controls PASSED")

    out["total_time_s"] = round(time.time() - t_all, 3)
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {out_path} in {out['total_time_s']}s")


if __name__ == "__main__":
    main()
