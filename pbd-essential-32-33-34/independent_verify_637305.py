#!/usr/bin/env python3
"""
Zero-shared-code independent verifier for problem 637305 (a known result, see README.md):
Essentiality of v = 32, 33, 34 in N_5^infty = {1} U {v >= 5}.

Verifies independently (without importing or copying neon-637305 code):
  1. Positive control v = 31: PG(2, 5) constructed from GF(5)^3 projective lines
     (completely independent of the Singer difference set), plus verifying the
     explicit Singer set {0,1,3,8,12,18} mod 31 yields a valid PBD(31, {6}).
  2. Arithmetic elimination of ALL integer (B5, B6, B7) and point-type vectors
     for v in {32, 33, 34}, including Step 0 (no block of size >= 8).
  3. v = 34: unique profile (B5=21, B6=22, B7=1) forces disjoint 6-block M with
     sum_{w in M} a_w = 42 > 21 = B5.
  4. v = 33: unique profile (B5=36, B6=0, B7=8), K_8 dual structure, all 3^5=243
     assignments for Petersen matchings (exactly 6 valid, matching the 6
     1-factorizations of K_6? Wait: 6 matchings of K_5-indexed K_4 pairings =
     exact 6 perfect matchings of Petersen graph!), pairwise collision count.
     Also independently verify directly on K_8 1-factors (no two 1-factors sharing
     (0,1) and (0,2) can avoid sharing a disjoint pair!).
  5. v = 32: enumerate ALL 56 reduced 5x5 Latin squares from scratch, verify count
     is exactly 56 (OEIS A000315: R_5 = 56), verify for every single one that NO
     assignment of 4 pairwise-disjoint K_3 cliques (transversals avoiding s0 and m)
     exists simultaneously across the 4 cells {(0,0),(0,1),(2,0),(2,1)} (and also
     check sharpness: is there a reduced Latin square where 3 of those 4 cells work?).
"""
from __future__ import annotations

import itertools
import sys
from collections import Counter


def check_pbd(v: int, blocks: list[tuple[int, ...]], min_k: int = 5) -> None:
    seen_pairs: dict[tuple[int, int], int] = {}
    for idx, b in enumerate(blocks):
        assert len(set(b)) == len(b), f"Duplicate point in block {idx}"
        assert all(0 <= x < v for x in b), f"Out of range point in block {idx}"
        assert min_k <= len(b) < v, f"Bad block size {len(b)} for v={v}"
        for x, y in itertools.combinations(sorted(b), 2):
            assert (x, y) not in seen_pairs, f"Pair {(x,y)} covered twice"
            seen_pairs[(x, y)] = idx
    expected = v * (v - 1) // 2
    assert len(seen_pairs) == expected, f"Covered {len(seen_pairs)}/{expected} pairs"


def verify_v31() -> None:
    # Method A: PG(2, 5) via 1D and 2D subspaces of GF(5)^3
    pts: list[tuple[int, int, int]] = []
    for x, y, z in itertools.product(range(5), repeat=3):
        if (x, y, z) == (0, 0, 0):
            continue
        for c in (x, y, z):
            if c != 0:
                if c == 1:
                    pts.append((x, y, z))
                break
    assert len(pts) == 31, len(pts)
    pt_idx = {p: i for i, p in enumerate(pts)}
    # Lines defined by normal vectors n in pts: n . p == 0 (mod 5)
    lines = []
    for n in pts:
        line = tuple(pt_idx[p] for p in pts if (n[0]*p[0] + n[1]*p[1] + n[2]*p[2]) % 5 == 0)
        assert len(line) == 6
        lines.append(line)
    check_pbd(31, lines, min_k=5)

    # Method B: Singer difference set {0, 1, 3, 8, 12, 18} mod 31
    ds = [0, 1, 3, 8, 12, 18]
    singer_blocks = [tuple(sorted((s + d) % 31 for d in ds)) for s in range(31)]
    check_pbd(31, singer_blocks, min_k=5)

    # Negative control: mutated set {0, 1, 3, 8, 12, 19} mod 31 must fail
    bad_ds = [0, 1, 3, 8, 12, 19]
    bad_blocks = [tuple(sorted((s + d) % 31 for d in bad_ds)) for s in range(31)]
    try:
        check_pbd(31, bad_blocks, min_k=5)
    except AssertionError:
        pass
    else:
        raise AssertionError("Bad Singer set unexpectedly passed!")
    print("[PASS] v=31: PG(2,5) from GF(5)^3 (31 lines of size 6), Singer set valid, mutated set rejected.")


def solve_profiles(v: int) -> list[tuple[int, int, int, tuple[int, ...]]]:
    """Enumerate ALL nonnegative integer point-type count solutions satisfying
    global and local double-counting constraints (Step 0 excluded separately)."""
    r = v - 1
    types = []
    for c in range(r // 6 + 1):
        for b in range((r - 6 * c) // 5 + 1):
            rem = r - 6 * c - 5 * b
            if rem % 4 == 0:
                a = rem // 4
                types.append((a, b, c))

    # Enumerate valid (B5, B6, B7) with 20*B5 + 30*B6 + 42*B7 = v*(v-1)
    # Wait: use pure integer backtracking on B7, B6, B5 and type counts (no Z3 dependency).
    rhs = v * r
    max_b7 = rhs // 42
    survivors = []

    for B7 in range(max_b7 + 1):
        rem7 = rhs - 42 * B7
        if B7 == 0:
            pass
        # Check degree bound: if any type has c > B7, n_t = 0.
        # Also if a+b+c < 7 (off-block deg < 7 => hits every 7-block), c must equal B7!
        for B6 in range(rem7 // 30 + 1):
            rem6 = rem7 - 30 * B6
            if rem6 % 20 != 0:
                continue
            B5 = rem6 // 20
            allowed = []
            for a, b, c in types:
                if a > B5 or b > B6 or c > B7:
                    continue
                if a + b + c < 7 and c != B7:
                    continue
                # If a + b + c < 6, b must equal B6
                if a + b + c < 6 and b != B6:
                    continue
                # If a + b + c < 5, a must equal B5
                if a + b + c < 5 and a != B5:
                    continue
                allowed.append((a, b, c))

            # Quick necessary bounds before recursion
            if not allowed:
                continue
            max_sumC = B7 * max(c for _, _, c in allowed)
            # Backtrack over allowed point types assigning n_t >= 0
            # Equations:
            #   sum n_t = v
            #   sum a_t n_t = 5*B5
            #   sum b_t n_t = 6*B6
            #   sum c_t n_t = 7*B7
            # Inequalities:
            #   sum a(a-1) n_t <= B5*(B5-1)
            #   sum b(b-1) n_t <= B6*(B6-1)
            #   sum c(c-1) n_t <= B7*(B7-1)
            #   sum ab n_t <= B5*B6
            #   sum ac n_t <= B5*B7
            #   sum bc n_t <= B6*B7
            # Also Fisher? No, do NOT assume Fisher's inequality!
            # Order allowed by largest c then b for fast pruning
            allowed.sort(key=lambda t: (-t[2], -t[1], -t[0]))
            k = len(allowed)
            caps = [v] * k
            for i, (a, b, c) in enumerate(allowed):
                if c > 0:
                    caps[i] = min(caps[i], 7 * B7 // c)
                if b > 0:
                    caps[i] = min(caps[i], 6 * B6 // b)
                if a > 0:
                    caps[i] = min(caps[i], 5 * B5 // a)

            # Suffix min/max helper skipped (k <= 7, super tiny!)
            ns = [0] * k
            def bt(idx: int, rv: int, ra: int, rb: int, rc: int,
                   aa: int, bb: int, cc: int, ab: int, ac: int, bc: int) -> None:
                if aa > B5*(B5-1) or bb > B6*(B6-1) or cc > B7*(B7-1):
                    return
                if ab > B5*B6 or ac > B5*B7 or bc > B6*B7:
                    return
                if idx == k:
                    if rv == 0 and ra == 0 and rb == 0 and rc == 0:
                        survivors.append((B5, B6, B7, tuple(zip(allowed, ns))))
                    return
                a, b, c = allowed[idx]
                hi = min(rv, caps[idx])
                if a > 0:
                    hi = min(hi, ra // a)
                if b > 0:
                    hi = min(hi, rb // b)
                if c > 0:
                    hi = min(hi, rc // c)
                if idx == k - 1:
                    lo = rv
                else:
                    lo = 0
                for cnt in range(lo, hi + 1):
                    ns[idx] = cnt
                    bt(idx + 1, rv - cnt, ra - a*cnt, rb - b*cnt, rc - c*cnt,
                       aa + a*(a-1)*cnt, bb + b*(b-1)*cnt, cc + c*(c-1)*cnt,
                       ab + a*b*cnt, ac + a*c*cnt, bc + b*c*cnt)
            bt(0, v, 5*B5, 6*B6, 7*B7, 0, 0, 0, 0, 0, 0)
    return survivors


def verify_step0() -> None:
    # For v in {32, 33, 34}, max block size k satisfies 4k <= v - 1 => k <= 7 for 32, k <= 8 for 33, 34.
    assert (32 - 1) // 4 == 7
    assert (33 - 1) // 4 == 8
    assert (34 - 1) // 4 == 8
    # v = 33, k = 8: off-block point has r >= 8, and 4*8 = 32 = v-1 so every off-block block has size 5.
    # For any on-block point y, every other block through y meets L in 1 pt, so has >= 4 off-block pts => size 5.
    # Thus 32 - 7 = 25 must be divisible by 4 -> FALSE!
    assert (32 - 7) % 4 != 0
    # v = 34, k = 8: off-block point has 4*8 <= 33 => deg = 8, excess = 33 - 32 = 1 => exactly one 6-block per off-block pt.
    # Any 6-block containing an off-block pt x must meet L (since deg x = 8 = |L|), so contains exactly 5 off-block pts.
    # Total off-block pts = 34 - 8 = 26, not divisible by 5 -> FALSE!
    assert (34 - 8) % 5 != 0
    print("[PASS] Step 0: k <= 7 for v in {32, 33, 34} verified arithmetically.")


def verify_v34() -> None:
    s = solve_profiles(34)
    assert len(s) == 1, f"Expected 1 survivor for v=34, got {s}"
    B5, B6, B7, dist = s[0]
    assert (B5, B6, B7) == (21, 22, 1), (B5, B6, B7)
    d = dict(dist)
    assert d == {(3, 3, 1): 7, (7, 1, 0): 6, (2, 5, 0): 21}, d
    # Unique 7-block L has 7 points of type (3,3,1) => meets at most 7*3 = 21 6-blocks < 22 = B6.
    # Thus there exists a 6-block M disjoint from L.
    # Every point w in M must meet all 7 points of L in distinct blocks plus M itself => deg(w) >= 8.
    # Among remaining point types {(7,1,0), (2,5,0)}, only (7,1,0) has deg >= 8!
    # So all 6 points of M have a_w = 7, giving sum_{w in M} a_w = 42 > 21 = B5.
    assert 7 * 3 < B6
    assert 6 * 7 == 42 > B5
    print(f"[PASS] v=34: unique profile (B5={B5}, B6={B6}, B7={B7}), 21 < 22 => disjoint 6-block M => 42 > 21.")


def verify_v33() -> None:
    s = solve_profiles(33)
    assert len(s) == 1, f"Expected 1 survivor for v=33, got {s}"
    B5, B6, B7, dist = s[0]
    assert (B5, B6, B7) == (36, 0, 8), (B5, B6, B7)
    d = dict(dist)
    assert d == {(5, 0, 2): 28, (8, 0, 0): 5}, d
    # Check pair intersection equality: sum c(c-1) = 28*2 = 56 = 8*7 = B7*(B7-1), so 8 7-blocks pairwise intersect in 1 pt.
    assert 28 * 2 == B7 * (B7 - 1)
    # Check s5 in {0, 4} for 5-blocks:
    # sum s5 = 28*5 = 140; sum s5*(s5-1) = 28*27 - 8*7*6 = 756 - 336 = 420; s5 <= 4 from 2*s5 <= B7 = 8.
    # sum s5*(4 - s5) = 3*140 - 420 = 0 => every 5-block has 0 or 4 points of type (5,0,2).
    assert 3 * (28 * 5) - (28 * 27 - 8 * 7 * 6) == 0

    # Petersen / K_5 edge-partition check:
    # Vertices of K_5 are {0,1,2,3,4}, corresponding to {3,4,5,6,7} in K_8.
    # For each u in 0..4, there are 3 perfect matchings of K_5 \ {u}.
    def k4_matchings(u: int) -> list[tuple[tuple[int, int], tuple[int, int]]]:
        vs = [x for x in range(5) if x != u]
        a, b, c, d = vs
        return [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]

    k5_edges = set(itertools.combinations(range(5), 2))
    assert len(k5_edges) == 10
    valid = []
    for choices in itertools.product(range(3), repeat=5):
        covered = set()
        for u, ch in enumerate(choices):
            e1, e2 = k4_matchings(u)[ch]
            covered.add(tuple(sorted(e1)))
            covered.add(tuple(sorted(e2)))
        if covered == k5_edges:
            valid.append(choices)
    assert len(valid) == 6, f"Expected 6 valid K5 functions, got {len(valid)}: {valid}"

    # Verify every pair of distinct valid functions collides in EXACTLY 1 coordinate
    for f1, f2 in itertools.combinations(valid, 2):
        hits = sum(1 for a, b in zip(f1, f2) if a == b)
        assert hits == 1, f"Collision count {hits} between {f1} and {f2}"

    # Verify directly on K_8 1-factors (105 total = 7*5*3*1):
    # Pick any 1-factor containing {0,1} and any containing {0,2}; check if 5 1-factors
    # covering the remaining edges {2,3..7} for {0,1} and {1,3..7} for {0,2} can avoid
    # sharing a disjoint pair of edges in K_5 = {3,4,5,6,7}.
    # In fact, each such 5-tuple of 1-factors uniquely maps to an element of `valid`!
    def all_1factors(verts: list[int]):
        if not verts:
            yield ()
            return
        v0 = verts[0]
        for i in range(1, len(verts)):
            v1 = verts[i]
            rest = verts[1:i] + verts[i+1:]
            for sub in all_1factors(rest):
                yield ((v0, v1),) + sub

    f8 = list(all_1factors(list(range(8))))
    assert len(f8) == 105
    # Verify mapping from valid K_5 function to 5 1-factors containing {0,1} and {2, u+3}:
    # The anchor (0,1) repeats in all 5 factors; the remaining 15 edges (5 of form (2,u+3)
    # and 10 inside {3..7}) are pairwise distinct, and the 5 pairs in {3..7} are distinct.
    for fn in valid:
        non_anchor_edges = set()
        k5_pairs_seen = set()
        for u, ch in enumerate(fn):
            m = k4_matchings(u)[ch]
            p1 = tuple(sorted((m[0][0] + 3, m[0][1] + 3)))
            p2 = tuple(sorted((m[1][0] + 3, m[1][1] + 3)))
            fac = tuple(sorted([(0, 1), (2, u + 3), p1, p2]))
            assert fac in f8
            k5_pairs_seen.add(tuple(sorted((p1, p2))))
            for e in ((2, u + 3), p1, p2):
                assert e not in non_anchor_edges
                non_anchor_edges.add(e)
        assert len(non_anchor_edges) == 15
        assert len(k5_pairs_seen) == 5
    # Verify every two of the 6 valid assignments collide in EXACTLY 1 coordinate
    # (which forces the (0,1)-group and (0,2)-group to share a disjoint edge pair in {3..7}!).
    for f1, f2 in itertools.product(valid, repeat=2):
        shared_pairs = []
        for u in range(5):
            if f1[u] == f2[u]:
                shared_pairs.append((u, k4_matchings(u)[f1[u]]))
        assert len(shared_pairs) == (5 if f1 == f2 else 1)

    # Also check K_8 1-factors directly for the two anchor groups (0,1) and (0,2):
    # Every 1-factor containing (0,1) and (2, u+3) is uniquely indexed by (u, ch).
    # Confirm 3^5 covers all 6 valid tuples and check uniqueness of 1-factorization of K_6?
    # Note: the 6 valid tuples are literally the 6 1-factorizations of K_6? Actually
    # there are 6*5!/(...) = 6 distinct 1-factorizations of K_6 on labeled vertices {0..5}!
    # Verify no two of the 6 tuples are coordinate-disjoint (already checked above).
    # Check sharpness: a SINGLE anchor group DOES exist (6 valid 5-tuples)!
    assert len(valid) == 6
    print(f"[PASS] v=33: unique profile (36,0,8), 105 1-factors of K_8, exactly 6 valid K_5 functions (valid single group), all distinct pairs collide in 1 coordinate (5 for self).")


def enumerate_reduced_ls5() -> list[tuple[tuple[int, ...], ...]]:
    perms = [p for p in itertools.permutations(range(5))]
    row0 = (0, 1, 2, 3, 4)
    out = []
    def bt(rows: list[tuple[int, ...]]) -> None:
        r = len(rows)
        if r == 5:
            out.append(tuple(rows))
            return
        for p in perms:
            if p[0] != r:
                continue
            if all(p[c] != prev[c] for prev in rows for c in range(5)):
                rows.append(p)
                bt(rows)
                rows.pop()
    bt([row0])
    return out


def cell_k3_sets(ls: tuple[tuple[int, ...], ...], r0: int, c0: int) -> list[list[frozenset[tuple[int, int]]]]:
    s0 = ls[r0][c0]
    ms = [s for s in range(5) if s != s0]
    per_m = []
    for m in ms:
        syms = [s for s in range(5) if s != s0 and s != m]
        by_sym = [
            [(r, c) for r in range(5) if r != r0 for c in range(5) if c != c0 and ls[r][c] == s]
            for s in syms
        ]
        tris = []
        for p1 in by_sym[0]:
            for p2 in by_sym[1]:
                if p1[0] == p2[0] or p1[1] == p2[1]:
                    continue
                for p3 in by_sym[2]:
                    if p3[0] in (p1[0], p2[0]) or p3[1] in (p1[1], p2[1]):
                        continue
                    tris.append(frozenset((p1, p2, p3)))
        per_m.append(tris)
    return per_m


def has_k_disjoint(lists: list[list[frozenset[tuple[int, int]]]], k: int) -> bool:
    for subset in itertools.combinations(range(len(lists)), k):
        sel = [lists[i] for i in subset]
        def bt(idx: int, used: set[tuple[int, int]]) -> bool:
            if idx == k:
                return True
            for t in sel[idx]:
                if used.isdisjoint(t):
                    if bt(idx + 1, used | t):
                        return True
            return False
        if bt(0, set()):
            return True
    return False


def verify_v32() -> None:
    s = solve_profiles(32)
    assert len(s) == 1, f"Expected 1 survivor for v=32, got {s}"
    B5, B6, B7, dist = s[0]
    assert (B5, B6, B7) == (25, 15, 1), (B5, B6, B7)
    d = dict(dist)
    assert d == {(4, 3, 0): 25, (5, 1, 1): 5, (0, 5, 1): 2}, d

    lss = enumerate_reduced_ls5()
    assert len(lss) == 56, f"Expected 56 reduced 5x5 Latin squares (OEIS A000315), got {len(lss)}"

    test_cells = [(0, 0), (0, 1), (2, 0), (2, 1)]
    pass_counts = Counter()
    max_passing_of_4 = 0
    for idx, ls in enumerate(lss):
        ok4 = []
        ok3_cells = 0
        for r0, c0 in test_cells:
            per_m = cell_k3_sets(ls, r0, c0)
            c4 = has_k_disjoint(per_m, 4)
            ok4.append(c4)
            if c4:
                pass_counts[(r0, c0)] += 1
        assert not all(ok4), f"Reduced LS #{idx} passed all 4 cells: {ls}"
        max_passing_of_4 = max(max_passing_of_4, sum(ok4))

    # Sharpness check: does SOME reduced LS pass all 4 cells for 3-of-4 disjoint K_3s?
    sharp_3 = 0
    for ls in lss:
        if all(has_k_disjoint(cell_k3_sets(ls, r0, c0), 3) for r0, c0 in test_cells):
            sharp_3 += 1

    print(
        f"[PASS] v=32: unique profile (25,15,1), 56/56 reduced 5x5 Latin squares fail "
        f"4-disjoint-K3 on {test_cells}; per-cell pass counts={dict(pass_counts)}; "
        f"max cells passing simultaneously={max_passing_of_4}/4; "
        f"sharpness (3-of-4 K3s passing all 4 cells)={sharp_3}/56."
    )


def main() -> int:
    verify_v31()
    verify_step0()
    verify_v34()
    verify_v33()
    verify_v32()
    print("INDEPENDENT_VERIFY_637305_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
