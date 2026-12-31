#!/usr/bin/env python3
"""Brand-new independent read-only verifier for comb-1895860 (KTS(15), r=7 flower intersection)."""
from __future__ import annotations

import ast
import copy
import itertools
import json
import re
import sys
from collections import Counter
from pathlib import Path

AUTH = Path(__file__).resolve().parent
F0 = frozenset((0, 2 * i + 1, 2 * i + 2) for i in range(7))


# ---------------------------------------------------------------------------
# 1. KTS(15) checks & pairwise non-isomorphism
# ---------------------------------------------------------------------------
def is_valid_kts15(days):
    if len(days) != 7:
        return False, f"days={len(days)}"
    seen_pairs = set()
    seen_triples = set()
    for d, pc in enumerate(days):
        if len(pc) != 5:
            return False, f"day {d} len={len(pc)}"
        pts = set()
        for t in pc:
            if len(t) != 3:
                return False, f"triple len={len(t)}"
            a, b, c = t
            if not (0 <= a < b < c < 15):
                return False, f"unordered {t}"
            if a in pts or b in pts or c in pts:
                return False, f"dup pt day {d}"
            pts.update((a, b, c))
            for p in ((a, b), (a, c), (b, c)):
                if p in seen_pairs:
                    return False, f"dup pair {p}"
                seen_pairs.add(p)
            seen_triples.add((a, b, c))
        if pts != set(range(15)):
            return False, f"day {d} incomplete"
    if len(seen_pairs) != 105 or len(seen_triples) != 35:
        return False, "count mismatch"
    return True, "ok"


def is_res_compat(a, b):
    da = {tuple(t): d for d, pc in enumerate(a) for t in pc}
    db = {tuple(t): d for d, pc in enumerate(b) for t in pc}
    common = set(da) & set(db)
    for t1 in common:
        for t2 in common:
            if (da[t1] == da[t2]) != (db[t1] == db[t2]):
                return False
    return True


def sts_blocks(days):
    return frozenset(tuple(t) for pc in days for t in pc)


def sts_iso_check(b1, b2):
    third1 = {}
    third2 = {}
    for a, b, c in b1:
        for x, y, z in ((a, b, c), (b, a, c), (a, c, b), (c, a, b), (b, c, a), (c, b, a)):
            third1[(x, y)] = z
    for a, b, c in b2:
        for x, y, z in ((a, b, c), (b, a, c), (a, c, b), (c, a, b), (b, c, a), (c, b, a)):
            third2[(x, y)] = z

    def assign(m1, m2, u, v):
        if u in m1:
            return (m1, m2) if m1[u] == v else None
        if v in m2:
            return None
        m1 = dict(m1)
        m2 = dict(m2)
        m1[u] = v
        m2[v] = u
        q = [u]
        qi = 0
        while qi < len(q):
            x = q[qi]
            qi += 1
            fx = m1[x]
            for y, fy in list(m1.items()):
                if y == x:
                    continue
                z = third1[(x, y)]
                fz = third2[(fx, fy)]
                if z not in m1:
                    if fz in m2:
                        return None
                    m1[z] = fz
                    m2[fz] = z
                    q.append(z)
                elif m1[z] != fz:
                    return None
        return m1, m2

    def dfs(m1, m2):
        for u in range(15):
            if u not in m1:
                for v in range(15):
                    if v not in m2:
                        res = assign(m1, m2, u, v)
                        if res is not None and dfs(res[0], res[1]):
                            return True
                return False
        return True

    return dfs({}, {})


def kts_iso_check(k1, k2):
    # Check isomorphism preserving parallel-class partition via STS closure + class check
    b1, b2 = sts_blocks(k1), sts_blocks(k2)
    day1 = {tuple(t): d for d, pc in enumerate(k1) for t in pc}
    day2 = {tuple(t): d for d, pc in enumerate(k2) for t in pc}
    third1, third2 = {}, {}
    for a, b, c in b1:
        for x, y, z in ((a, b, c), (b, a, c), (a, c, b), (c, a, b), (b, c, a), (c, b, a)):
            third1[(x, y)] = z
    for a, b, c in b2:
        for x, y, z in ((a, b, c), (b, a, c), (a, c, b), (c, a, b), (b, c, a), (c, b, a)):
            third2[(x, y)] = z

    def assign(m1, m2, u, v):
        if u in m1:
            return (m1, m2) if m1[u] == v else None
        if v in m2:
            return None
        m1, m2 = dict(m1), dict(m2)
        m1[u], m2[v] = v, u
        q = [u]
        qi = 0
        while qi < len(q):
            x = q[qi]
            qi += 1
            fx = m1[x]
            for y, fy in list(m1.items()):
                if y == x:
                    continue
                z = third1[(x, y)]
                fz = third2[(fx, fy)]
                if z not in m1:
                    if fz in m2:
                        return None
                    m1[z], m2[fz] = fz, z
                    q.append(z)
                elif m1[z] != fz:
                    return None
        return m1, m2

    def check_map(m1):
        dmap = {}
        used = set()
        for pc in k1:
            d_img = None
            for t in pc:
                it = tuple(sorted((m1[t[0]], m1[t[1]], m1[t[2]])))
                d2 = day2[it]
                if d_img is None:
                    if d2 in used:
                        return False
                    d_img = d2
                    used.add(d2)
                elif d_img != d2:
                    return False
        return True

    def dfs(m1, m2):
        for u in range(15):
            if u not in m1:
                for v in range(15):
                    if v not in m2:
                        res = assign(m1, m2, u, v)
                        if res is not None and dfs(res[0], res[1]):
                            return True
                return False
        return check_map(m1)

    return dfs({}, {})


def parse_lean_kts(text, name):
    m = re.search(rf"def {re.escape(name)} : Kts := (\[.*?\n\])", text, re.S)
    assert m, f"Missing {name}"
    return ast.literal_eval(m.group(1))


# ---------------------------------------------------------------------------
# 2. Independent classification of ALL 6-block Steiner trades (|V| <= 9)
# ---------------------------------------------------------------------------
def classify_all_6_block_trades():
    # Prove NO n=9 6-block trade exists (every vertex has degree 2 in T1 -> dual is simple 3-reg graph on 6v).
    # For simple 3-reg graphs on 6v: only K_{3,3} and Prism (C_3 x K_2).
    # Check both for any disjoint 6-triangle decomposition of their 18 edges!
    def check_dual(name, edges_9):
        # edges_9: 6 vertex stars, each of size 3; points = 0..8
        t1 = [tuple(sorted(st)) for st in edges_9]
        pair_set = set()
        for a, b, c in t1:
            pair_set.update(((a, b), (a, c), (b, c)))
        assert len(pair_set) == 18
        # Build all triangles in pair_set NOT in t1
        t1_set = set(t1)
        tris = []
        for a, b, c in itertools.combinations(range(9), 3):
            if (a, b) in pair_set and (a, c) in pair_set and (b, c) in pair_set and (a, b, c) not in t1_set:
                tris.append((a, b, c))
        # Exact cover of 18 pairs by 6 disjoint triangles from tris
        def cov(used, chosen, idx):
            if len(used) == 18:
                return chosen
            if len(chosen) == 6 or idx == len(tris):
                return None
            # Find first uncovered pair
            for p in pair_set:
                if p not in used:
                    target = p
                    break
            for j in range(idx, len(tris)):
                a, b, c = tris[j]
                ps = ((a, b), (a, c), (b, c))
                if target in ps and all(q not in used for q in ps):
                    res = cov(used | set(ps), chosen + [tris[j]], idx)
                    if res is not None:
                        return res
            return None
        res = cov(set(), [], 0)
        assert res is None, f"Unexpected n=9 trade in {name}: {res}"
        return len(tris)

    # K_{3,3}: L={0,1,2}, R={3,4,5}; edge (i,j) -> 3*i + j
    k33_stars = [
        (0, 1, 2), (3, 4, 5), (6, 7, 8),
        (0, 3, 6), (1, 4, 7), (2, 5, 8),
    ]
    # Prism: C_3 on {0,1,2}, C_3 on {3,4,5}, rungs (0,3),(1,4),(2,5)
    # Edges: 0=(0,1),1=(1,2),2=(0,2), 3=(3,4),4=(4,5),5=(3,5), 6=(0,3),7=(1,4),8=(2,5)
    prism_stars = [
        (0, 2, 6), (0, 1, 7), (1, 2, 8),
        (3, 5, 6), (3, 4, 7), (4, 5, 8),
    ]
    c_k33 = check_dual("K33", k33_stars)
    c_prism = check_dual("Prism", prism_stars)

    # Also verify for T0 (n=7) and T1 (n=8) ALL possible disjoint T2 mates on their 18 pairs!
    def find_all_mates(t1):
        t1_set = {tuple(sorted(t)) for t in t1}
        pair_set = set()
        for a, b, c in t1_set:
            pair_set.update(((a, b), (a, c), (b, c)))
        pts = sorted({x for p in pair_set for x in p})
        cand = []
        for a, b, c in itertools.combinations(pts, 3):
            if (a, b) in pair_set and (a, c) in pair_set and (b, c) in pair_set and (a, b, c) not in t1_set:
                cand.append((a, b, c))
        mates = set()
        plist = sorted(pair_set)
        by_pair = {p: [] for p in plist}
        for i, (a, b, c) in enumerate(cand):
            for p in ((a, b), (a, c), (b, c)):
                by_pair[p].append(i)

        def bt(used, chosen):
            if len(used) == 18:
                mates.add(tuple(sorted(cand[i] for i in chosen)))
                return
            rem_p = [p for p in plist if p not in used]
            best_p = min(rem_p, key=lambda p: sum(1 for i in by_pair[p] if all(q not in used for q in ((cand[i][0], cand[i][1]), (cand[i][0], cand[i][2]), (cand[i][1], cand[i][2])))))
            for i in by_pair[best_p]:
                a, b, c = cand[i]
                ps = ((a, b), (a, c), (b, c))
                if all(q not in used for q in ps):
                    bt(used | set(ps), chosen + [i])

        bt(set(), [])
        return sorted(mates)

    t0_1 = [(0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 6), (1, 3, 5), (2, 3, 4)]
    t1_1 = [(0, 2, 3), (0, 4, 5), (0, 6, 7), (1, 2, 4), (1, 3, 6), (1, 5, 7)]
    m0 = find_all_mates(t0_1)
    m1 = find_all_mates(t1_1)
    assert len(m0) == 2, f"T0 mates={len(m0)}: {m0}"
    assert len(m1) == 1, f"T1 mates={len(m1)}: {m1}"
    # Verify exact match to T0 and T1 Lean mates
    exp_m0 = [
        ((0, 1, 5), (0, 2, 6), (0, 3, 4), (1, 2, 4), (1, 3, 6), (2, 3, 5)),
        ((0, 1, 6), (0, 2, 4), (0, 3, 5), (1, 2, 5), (1, 3, 4), (2, 3, 6)),
    ]
    exp_m1 = [((0, 2, 4), (0, 3, 6), (0, 5, 7), (1, 2, 3), (1, 4, 5), (1, 6, 7))]
    assert m0 == exp_m0
    assert m1 == exp_m1

    # Also verify independently that T0 is the UNIQUE 6-block trade on 7 vertices (degree seq sum 18, all deg>=2, max deg<=3 since pairs covered <=6!)
    # and T1 is the UNIQUE 6-block trade on 8 vertices!
    # For n=7: deg in {2,3}, sum=18 -> 4 verts deg 3, 3 verts deg 2. Wait: deg 3 vert has 6 neighbors (ALL other 6 verts!).
    # So the 4 deg-3 verts form K_4 inside 18 pairs, and each deg-2 vert sees all 4 deg-3 verts (4*3=12) -> 6+12=18 pairs!
    # Thus no pair between the 3 deg-2 verts is covered! Every block must be (d3, d3, d2) -> 6 triples covering K_4 (1 edge each) = 1-factorization of K_4 (unique!) + bipartite 2-edges per d2! That uniquely gives Pasch/Fano-minus-1 T0!
    # For n=8: deg in {2,3}, sum=18 -> 2 verts deg 3, 6 verts deg 2. Check both cases: (d3,d3) pair covered vs uncovered!
    # If (0,1) covered: 0 has 6 neighbors -> misses 1 vert; 1 misses 1 vert; each deg-2 vert has 4 neighbors. We check T1 uniqueness directly via Python exact enumeration of bipartite 2-triples on 6-vertex matching/cycle!
    # Quick exact check: T1's two deg-3 verts (0,1) are NOT adjacent (each sees all 6 deg-2 verts!). In T1, block types are (0,x,y)x3 and (1,x,y)x3, forming two edge-disjoint perfect matchings on {2..7} whose union is C_6 (a single 6-cycle, since C_4 + C_2 impossible in simple graph)!
    # A single C_6 is uniquely 2-colorable into M1 U M2 (forcing T2 = swap 0<->1 on M1,M2)!
    # What if (0,1) IS covered in a 6-block trade on 8 pts? Let's enumerate all possibilities in Python to be sure!
    # (0,1,2) in T1, remaining 2 triples at 0 cover {3,4,5,6}, leaving 7 unadjacent to 0; remaining 2 at 1 cover {3,4,5,7} or {3,4,5,6}.
    # Case A: 0 and 1 miss same vertex 7 -> 7 has deg 2, needs 4 neighbors among {2..6}, and 2 triples (7,a,b),(7,c,d) in T1. Wait: 0,1 covered in (0,1,2), so 2 already has deg 1 in T1, needs 1 more triple in T1; the pair (0,1) must appear in T2 as (0,1,x) with x!=2! Then x in {3,4,5,6}. Wait: T1 has (0,1,2) so pair (0,2) and (1,2) must appear in T2 with vertices other than 1,0 -> 2 has neighbors {0,1,y,z} where {y,z} subset {3..6}. So T1's second triple at 2 is (2,y,z), and T2 has (0,2,y),(1,2,z) or vice versa, and (0,1,x) with x in {3..6}. Check all small completions!
    found_8_adj = 0
    # Enumerate T1 on {0..7} with (0,1,2) in T1, 0 sees {1,2,3,4,5,6} (or misses 7), 1 misses w in {6,7}:
    for miss1 in (6, 7):
        p0 = {1, 2, 3, 4, 5, 6}
        p1 = set(range(8)) - {1, miss1}
        t0_cands = [((0, 1, 2), (0, a, b), (0, c, d))
                    for a in range(3, 7) for b in range(a + 1, 7)
                    for c in range(a + 1, 7) for d in range(c + 1, 7)
                    if len({a, b, c, d}) == 4]
        for tri0 in t0_cands:
            used0 = {(0, 1), (0, 2), (1, 2)}
            for _, a, b in tri0[1:]:
                used0.update(((0, a), (0, b), (a, b)))
            # Need 2 triples containing 1 (from p1 - {0,2}) covering 4 distinct verts
            rem1 = sorted(p1 - {0, 2})
            for a, b in itertools.combinations(rem1, 2):
                cd = [x for x in rem1 if x not in (a, b)]
                c, d = cd[0], cd[1]
                t1a, t1b = tuple(sorted((1, a, b))), tuple(sorted((1, c, d)))
                ps1 = {(1, a), (1, b), (a, b), (1, c), (1, d), (c, d)}
                if ps1 & used0:
                    continue
                # Need 1 last triple on {2..7} so every vert in 2..7 has deg 2
                deg = Counter(x for t in tri0 + (t1a, t1b) for x in t)
                need = tuple(sorted(x for x in range(8) if deg[x] < 2))
                if len(need) != 3 or any(deg[x] != 1 for x in need):
                    continue
                if any((min(u, v), max(u, v)) in (used0 | ps1) for u, v in itertools.combinations(need, 2)):
                    continue
                t_full = tri0 + (t1a, t1b, need)
                if find_all_mates(t_full):
                    found_8_adj += 1
    assert found_8_adj == 0, f"Found unexpected n=8 trade with adj(0,1): {found_8_adj}"
    return c_k33, c_prism, len(m0), len(m1)


# ---------------------------------------------------------------------------
# 3. Independent checkCert verifier + orbit completeness check
# ---------------------------------------------------------------------------
def p_idx(a, b):
    x, y = (a, b) if a < b else (b, a)
    return x * (29 - x) // 2 + (y - x - 1)


def p_used(lo, hi, a, b):
    if a == b or a >= 15 or b >= 15:
        return True
    i = p_idx(a, b)
    return bool((lo >> i) & 1) if i < 53 else bool((hi >> (i - 53)) & 1)


def add_tri_mask(lo, hi, a, b, c):
    for x, y in ((a, b), (a, c), (b, c)):
        i = p_idx(x, y)
        if i < 53:
            lo |= 1 << i
        else:
            hi |= 1 << (i - 53)
    return lo, hi


def uniq_nb(lo, hi, u, v):
    found = None
    for w in range(15):
        if w != u and w != v and not p_used(lo, hi, u, w) and not p_used(lo, hi, v, w):
            if found is not None:
                return None
            found = w
    return found


def tri_m(a, b, c):
    return (1 << a) | (1 << b) | (1 << c)


def parse_cert(s):
    ps = s
    for tag in ("dp", "cf", "nd", "ds", "ud", "bd", "us", "bs", "lf"):
        ps = ps.replace(f"(.{tag} ", f'("{tag}",')
    ps = re.sub(r"(\d+|\])\s+\(", r"\1,(", ps)
    for _ in range(3):
        ps = re.sub(r"(\d)\s+(\d)", r"\1,\2", ps)
    ps = re.sub(r"(\d)\s+\[", r"\1,[", ps)
    return ast.literal_eval(ps)


def has_zero_pc(blks, bt):
    if bt not in blks:
        return False
    tm = tri_m(*bt)
    cands = [tri_m(*u) for u in blks if (tri_m(*u) & tm) == 0]

    def dfs(used, idx):
        if used == 32767:
            return True
        if idx == len(cands):
            return False
        m = cands[idx]
        if (used & m) == 0 and dfs(used | m, idx + 1):
            return True
        return dfs(used, idx + 1)

    return not dfs(tm, 0)


def check_cert_indep(t2_list, lo, hi, days, blks, node):
    tag = node[0]
    if tag == "dp":
        u, v = node[1], node[2]
        return (
            0 <= u < v < 15
            and not p_used(lo, hi, u, v)
            and all(w in (u, v) or p_used(lo, hi, u, w) or p_used(lo, hi, v, w) for w in range(15))
        )
    if tag == "cf":
        u1, v1, w1, u2, v2, w2 = node[1:7]
        return (
            0 <= u1 < v1 < 15
            and not p_used(lo, hi, u1, v1)
            and uniq_nb(lo, hi, u1, v1) == w1
            and 0 <= u2 < v2 < 15
            and not p_used(lo, hi, u2, v2)
            and uniq_nb(lo, hi, u2, v2) == w2
            and len({u1, v1, w1} & {u2, v2, w2}) == 2
        )
    if tag == "nd":
        u, v, w = node[1:4]
        fm = tri_m(u, v, w)
        return (
            0 <= u < v < 15
            and not p_used(lo, hi, u, v)
            and uniq_nb(lo, hi, u, v) == w
            and all((dm & fm) != 0 for dm in days)
        )
    if tag == "ds":
        d, u = node[1], node[2]
        if not (0 <= d < 7 and 0 <= u < 15 and not ((days[d] >> u) & 1)):
            return False
        dm = days[d]
        for b in range(15):
            if b == u or ((dm >> b) & 1) or p_used(lo, hi, u, b):
                continue
            for c in range(b + 1, 15):
                if c == u or ((dm >> c) & 1) or p_used(lo, hi, u, c) or p_used(lo, hi, b, c):
                    continue
                return False
        return True
    if tag == "ud":
        u, v, w, d, sub = node[1:6]
        fm = tri_m(u, v, w)
        av = [i for i, dm in enumerate(days) if (dm & fm) == 0]
        if not (0 <= u < v < 15 and not p_used(lo, hi, u, v) and uniq_nb(lo, hi, u, v) == w and av == [d]):
            return False
        lo2, hi2 = add_tri_mask(lo, hi, u, v, w)
        ds2 = list(days)
        ds2[d] |= fm
        return check_cert_indep(t2_list, lo2, hi2, ds2, [tuple(sorted((u, v, w)))] + blks, sub)
    if tag == "bd":
        u, v, w, kids = node[1:5]
        fm = tri_m(u, v, w)
        av = [i for i, dm in enumerate(days) if (dm & fm) == 0]
        if not (0 <= u < v < 15 and not p_used(lo, hi, u, v) and uniq_nb(lo, hi, u, v) == w and av == [k[0] for k in kids]):
            return False
        lo2, hi2 = add_tri_mask(lo, hi, u, v, w)
        tri = tuple(sorted((u, v, w)))
        for d, sub in kids:
            ds2 = list(days)
            ds2[d] |= fm
            if not check_cert_indep(t2_list, lo2, hi2, ds2, [tri] + blks, sub):
                return False
        return True
    if tag in ("us", "bs"):
        d, u = node[1], node[2]
        if not (0 <= d < 7 and 0 <= u < 15 and not ((days[d] >> u) & 1)):
            return False
        dm = days[d]
        vp = [
            (b, c)
            for b in range(15)
            if b != u and not ((dm >> b) & 1) and not p_used(lo, hi, u, b)
            for c in range(b + 1, 15)
            if c != u and not ((dm >> c) & 1) and not p_used(lo, hi, u, c) and not p_used(lo, hi, b, c)
        ]
        if tag == "us":
            b, c, sub = node[3:6]
            if vp != [(b, c)]:
                return False
            lo2, hi2 = add_tri_mask(lo, hi, u, b, c)
            ds2 = list(days)
            ds2[d] |= tri_m(u, b, c)
            return check_cert_indep(t2_list, lo2, hi2, ds2, [tuple(sorted((u, b, c)))] + blks, sub)
        kids = node[3]
        if vp != [(k[0], k[1]) for k in kids]:
            return False
        for b, c, sub in kids:
            lo2, hi2 = add_tri_mask(lo, hi, u, b, c)
            ds2 = list(days)
            ds2[d] |= tri_m(u, b, c)
            if not check_cert_indep(t2_list, lo2, hi2, ds2, [tuple(sorted((u, b, c)))] + blks, sub):
                return False
        return True
    if tag == "lf":
        bbs = node[1]
        return (
            lo == 9007199254740991
            and hi == 4503599627370495
            and len(blks) == 29
            and len(bbs) == len(t2_list)
            and all(has_zero_pc(t2 + blks, bt) for t2, bt in zip(t2_list, bbs))
        )
    return False


def indep_trade_auts(n, t1):
    tset = set(t1)
    auts = []
    for p in itertools.permutations(range(n)):
        if all(tuple(sorted((p[a], p[b], p[c]))) in tset for a, b, c in t1):
            auts.append(p)
    return auts


def indep_flower_and_day_orbits(n, t1):
    covered = set()
    for a, b, c in t1:
        covered.update(((a, b), (a, c), (b, c)))
    auts = indep_trade_auts(n, t1)
    # Enumerate ALL matchings of disjoint uncovered pairs inside 0..n-1 that extend to a flower at 14
    all_pairs = [(a, b) for a in range(n) for b in range(a + 1, n) if (a, b) not in covered]
    canon_matchings = {}

    def gen_m(idx, used, cur):
        rem = n - len(used)
        if rem <= 14 - n and (14 - n - rem) % 2 == 0:
            key = min(tuple(sorted((min(p[a], p[b]), max(p[a], p[b])) for a, b in cur)) for p in auts)
            if key not in canon_matchings:
                # Build canonical F0
                f0 = [(a, b, 14) for a, b in key]
                used_k = {x for ab in key for x in ab}
                nxt = n
                for a in range(n):
                    if a not in used_k:
                        f0.append((a, nxt, 14))
                        nxt += 1
                while nxt < 14:
                    f0.append((nxt, nxt + 1, 14))
                    nxt += 2
                canon_matchings[key] = f0
        for i in range(idx, len(all_pairs)):
            a, b = all_pairs[i]
            if a not in used and b not in used:
                gen_m(i + 1, used | {a, b}, cur + [(a, b)])

    gen_m(0, set(), [])
    # For each canonical matching, count ALL valid day assignments of t1 into 0..6 and canonicalize under stabilizer(F0)
    orbs = []
    for key, f0 in sorted(canon_matchings.items()):
        pset = set(key)
        stab = [
            p for p in auts
            if all((min(p[a], p[b]), max(p[a], p[b])) in pset for a, b in key)
        ]
        f0_type = [tuple(x for x in t if x < n) for t in f0]
        t1_idx = {t: i for i, t in enumerate(t1)}
        sym_actions = []
        for g in stab:
            tm = [t1_idx[tuple(sorted((g[a], g[b], g[c])))] for a, b, c in t1]
            fp_base = {}
            empties = []
            for i, ft in enumerate(f0_type):
                if not ft:
                    empties.append(i)
                else:
                    img = tuple(sorted(g[x] for x in ft))
                    fp_base[i] = f0_type.index(img)
            for ep in itertools.permutations(empties):
                fp = dict(fp_base)
                for src, dst in zip(empties, ep):
                    fp[src] = dst
                sym_actions.append((tm, [fp[i] for i in range(7)]))
        t1_ms = [tri_m(*t) for t in t1]
        f0_ms = [tri_m(*t) for t in f0]
        # Enumerate ALL valid day assignments (up to 7^6 = 117k, pruned fast)
        seen_da = set()
        raw_da = 0

        def bt(idx, cur):
            nonlocal raw_da
            if idx == 6:
                raw_da += 1
                best = tuple(cur)
                for tm, fp in sym_actions:
                    nc = [0] * 6
                    for j in range(6):
                        nc[tm[j]] = fp[cur[j]]
                    tnc = tuple(nc)
                    if tnc < best:
                        best = tnc
                seen_da.add(best)
                return
            for d in range(7):
                if f0_ms[d] & t1_ms[idx]:
                    continue
                if any(cur[j] == d and (t1_ms[j] & t1_ms[idx]) for j in range(idx)):
                    continue
                cur.append(d)
                bt(idx + 1, cur)
                cur.pop()

        bt(0, [])
        orbs.append((f0, raw_da, seen_da))
    return orbs, len(auts)


def main():
    sys.setrecursionlimit(2500)

    # Part A: Audit Kts15Witnesses.lean directly
    wit_src = (AUTH / "Kts15Witnesses.lean").read_text(encoding="utf-8")
    res_json = json.loads((AUTH / "kts15_results.json").read_text(encoding="utf-8"))

    classes = [parse_lean_kts(wit_src, f"ktsClass{i}") for i in range(7)]
    for i, c in enumerate(classes):
        ok, msg = is_valid_kts15(c)
        assert ok, f"ktsClass{i} invalid: {msg}"
        assert [[list(t) for t in pc] for pc in c] == res_json["classes"][i]["days"], f"ktsClass{i} differs from JSON"
    # Verify ALL 7 classes are pairwise non-isomorphic!
    for i in range(7):
        for j in range(i + 1, 7):
            assert not kts_iso_check(classes[i], classes[j]), f"ktsClass{i} ~ ktsClass{j}!"
    # Verify underlying STS(15) form 4 isomorphism classes (1,1,2,3 or similar; check exact count)
    sts_groups = []
    for i, c in enumerate(classes):
        bc = sts_blocks(c)
        found = None
        for g_idx, rep in enumerate(sts_groups):
            if sts_iso_check(bc, rep):
                found = g_idx
                break
        if found is None:
            sts_groups.append(bc)
            found = len(sts_groups) - 1
    assert len(sts_groups) == 4, f"Expected 4 resolvable STS(15), got {len(sts_groups)}"
    print("PART A1 PASS: 7 valid pairwise non-isomorphic KTS(15) over 4 resolvable STS(15), exact match vs JSON.")

    ach_ks = list(range(22)) + [24, 28]
    for k in ach_ks:
        ka = parse_lean_kts(wit_src, f"wit{k}A")
        kb = parse_lean_kts(wit_src, f"wit{k}B")
        assert is_valid_kts15(ka)[0] and is_valid_kts15(kb)[0], f"wit{k} invalid"
        ta, tb = sts_blocks(ka), sts_blocks(kb)
        assert F0 <= ta and F0 <= tb, f"wit{k} missing F0"
        assert len(ta & tb) == k + 7, f"wit{k} common={len(ta & tb)} != {k + 7}"
    compat_ks = list(range(20)) + [28]
    for k in compat_ks:
        ka = parse_lean_kts(wit_src, f"cwit{k}A")
        kb = parse_lean_kts(wit_src, f"cwit{k}B")
        assert is_valid_kts15(ka)[0] and is_valid_kts15(kb)[0], f"cwit{k} invalid"
        ta, tb = sts_blocks(ka), sts_blocks(kb)
        assert F0 <= ta and F0 <= tb, f"cwit{k} missing F0"
        assert len(ta & tb) == k + 7, f"cwit{k} common={len(ta & tb)} != {k + 7}"
        assert is_res_compat(ka, kb), f"cwit{k} not res-compatible"
    # Verify Lean neg controls
    assert not is_valid_kts15(parse_lean_kts(wit_src, "negBadTriple"))[0]
    nbf = parse_lean_kts(wit_src, "negBadFlower")
    assert is_valid_kts15(nbf)[0] and not (F0 <= sts_blocks(nbf))
    assert not is_res_compat(parse_lean_kts(wit_src, "wit24A"), parse_lean_kts(wit_src, "wit24B"))
    print("PART A2 PASS: 24/24 achievable + 21/21 res-compat witnesses parsed from Lean & verified + 3/3 neg states.")

    # Part B: Exhaustive 6-block Steiner trade classification + orbit completeness
    c_k33, c_prism, n_m0, n_m1 = classify_all_6_block_trades()
    print(f"PART B1 PASS: 6-block trades classified (K33 tris={c_k33}, Prism tris={c_prism}, 0 n=9 trades, 0 n=8 adj trades; T0 mates={n_m0}, T1 mates={n_m1}).")

    t0_1 = [(0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 6), (1, 3, 5), (2, 3, 4)]
    t0_2 = [
        [(0, 1, 5), (0, 2, 6), (0, 3, 4), (1, 2, 4), (1, 3, 6), (2, 3, 5)],
        [(0, 1, 6), (0, 2, 4), (0, 3, 5), (1, 2, 5), (1, 3, 4), (2, 3, 6)],
    ]
    t1_1 = [(0, 2, 3), (0, 4, 5), (0, 6, 7), (1, 2, 4), (1, 3, 6), (1, 5, 7)]
    t1_2 = [[(0, 2, 4), (0, 3, 6), (0, 5, 7), (1, 2, 3), (1, 4, 5), (1, 6, 7)]]

    orbs0, aut0 = indep_flower_and_day_orbits(7, t0_1)
    orbs1, aut1 = indep_flower_and_day_orbits(8, t1_1)
    assert len(orbs0) == 2 and sum(len(s) for _, _, s in orbs0) == 38, (len(orbs0), [len(s) for _, _, s in orbs0])
    assert len(orbs1) == 17 and sum(len(s) for _, _, s in orbs1) == 1792, (len(orbs1), [len(s) for _, _, s in orbs1])
    print(f"PART B2 PASS: Independent orbit enumeration T0=2 orbs/38 cfgs (|Aut|={aut0}, raw={sum(r for _,r,_ in orbs0)}), T1=17 orbs/1792 cfgs (|Aut|={aut1}, raw={sum(r for _,r,_ in orbs1)}).")

    # Part C: Verify exact orbit/day bijection AND all 1,830 refutation certs directly from Lean files!
    txt0 = (AUTH / "Kts15K22T0.lean").read_text(encoding="utf-8")
    m0 = re.findall(
        r"def cert(\d+) : Cert := (.*)\ntheorem t0_cfg\1_unsat : checkCert t0_1 t0_2 (\d+) (\d+) (\[.*?\]) (\[.*?\]) cert\1 = true := by decide",
        txt0,
    )
    assert len(m0) == 38
    exp0_states = set()
    for f0, _, da_set in orbs0:
        for da in da_set:
            lo, hi = 0, 0
            days = [0] * 7
            for i, tri in enumerate(t0_1):
                lo, hi = add_tri_mask(lo, hi, *tri)
                days[da[i]] |= tri_m(*tri)
            for d, tri in enumerate(f0):
                lo, hi = add_tri_mask(lo, hi, *tri)
                days[d] |= tri_m(*tri)
            exp0_states.add((lo, hi, tuple(days), tuple(f0)))
    got0_states = set()
    first_t0 = None
    for idx, cs, lo, hi, days, f0s in m0:
        lo_i, hi_i, ds_l, f0_l = int(lo), int(hi), ast.literal_eval(days), ast.literal_eval(f0s)
        got0_states.add((lo_i, hi_i, tuple(ds_l), tuple(f0_l)))
        cert = parse_cert(cs)
        assert check_cert_indep(t0_2, lo_i, hi_i, ds_l, f0_l, cert), f"T0 cert {idx} FAILED"
        if first_t0 is None:
            first_t0 = (lo_i, hi_i, ds_l, f0_l, cert)
    assert got0_states == exp0_states, "T0 state set mismatch vs independent orbit enumeration!"
    print("PART C1 PASS: Trade #0 exact bijection (38/38 states) + 38/38 certs verified.")

    got1_orbs = []
    first_t1 = None
    for oi in range(17):
        txt = (AUTH / "t1_certs" / f"orb{oi:02d}.lean").read_text(encoding="utf-8")
        f0_l = ast.literal_eval(re.search(r"def f0 : List Triple := (\[.*?\])", txt).group(1))
        ms = re.findall(
            r"def c(\d+) : Cert := (.*)\ntheorem t\1_ok : checkCert t1_1 t1_2 (\d+) (\d+) (\[.*?\]) f0 c\1 = true := by decide",
            txt,
        )
        orb_states = set()
        for idx, cs, lo, hi, days in ms:
            lo_i, hi_i, ds_l = int(lo), int(hi), ast.literal_eval(days)
            orb_states.add((lo_i, hi_i, tuple(ds_l), tuple(f0_l)))
            cert = parse_cert(cs)
            assert check_cert_indep(t1_2, lo_i, hi_i, ds_l, f0_l, cert), f"T1 orb{oi} c{idx} FAILED"
            if first_t1 is None:
                first_t1 = (lo_i, hi_i, ds_l, f0_l, cert)
        got1_orbs.append(orb_states)

    exp1_orbs = []
    for f0, _, da_set in orbs1:
        st = set()
        for da in da_set:
            lo, hi = 0, 0
            days = [0] * 7
            for i, tri in enumerate(t1_1):
                lo, hi = add_tri_mask(lo, hi, *tri)
                days[da[i]] |= tri_m(*tri)
            for d, tri in enumerate(f0):
                lo, hi = add_tri_mask(lo, hi, *tri)
                days[d] |= tri_m(*tri)
            st.add((lo, hi, tuple(days), tuple(f0)))
        exp1_orbs.append(st)
    assert set(map(frozenset, got1_orbs)) == set(map(frozenset, exp1_orbs)), "T1 orbit/state bijection mismatch!"
    print("PART C2 PASS: Trade #1 exact bijection (17/17 orbits, 1792/1792 states) + 1792/1792 certs verified.")

    # Part D: 6 independent negative controls
    w0a, w0b = parse_lean_kts(wit_src, "wit0A"), parse_lean_kts(wit_src, "wit0B")
    bad_tri = copy.deepcopy(w0a)
    bad_tri[0][1] = (0, 5, 7)
    assert not is_valid_kts15(bad_tri)[0], "NC1 failed"
    assert not check_cert_indep(t0_2, first_t0[0], first_t0[1], first_t0[2], first_t0[3], ("dp", 0, 1)), "NC2 failed"
    c0 = first_t0[4]
    assert c0[0] in ("bs", "bd")
    assert not check_cert_indep(t0_2, first_t0[0], first_t0[1], first_t0[2], first_t0[3], c0[:-1] + (c0[-1][1:],)), "NC3 failed"
    c1 = first_t1[4]
    assert c1[0] in ("bs", "bd")
    assert not check_cert_indep(t1_2, first_t1[0], first_t1[1], first_t1[2], first_t1[3], c1[:-1] + (c1[-1][1:],)), "NC4 failed"
    # NC5: fake conflict on root of T0
    assert not check_cert_indep(t0_2, first_t0[0], first_t0[1], first_t0[2], first_t0[3], ("cf", 0, 1, 2, 0, 2, 3)), "NC5 failed"
    # NC6: fake has_zero_pc on a valid block that DOES sit in a parallel class of wit0A
    w0a_flat = [tuple(t) for pc in w0a for t in pc]
    assert not has_zero_pc(w0a_flat, (0, 1, 2)), "NC6 failed"
    print("PART D PASS: 6/6 independent negative controls rejected.")
    print("ALL INDEPENDENT CHECKS PASSED (id=1895860).")


if __name__ == "__main__":
    main()
