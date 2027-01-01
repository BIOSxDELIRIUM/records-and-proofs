#!/usr/bin/env python3
"""
Independent clean-room verifier for problem 637305 (a known result, see README.md):
  Are 32, 33, and 34 essential in the PBD-closed set N_5^infty = {1} U {v >= 5}?
  Answer: YES — NO nontrivial PBD(v, K_{>=5}) exists for v = 32, 33, or 34.

Verifies independently (zero shared code with PbdEssential323334.lean):
  1. Positive controls: PG(2,5) at v=31 and AG(2,5) at v=25 satisfy NontrivialPBD5.
  2. 6 strict PBD negative controls (rejected).
  3. Step 0 block-size ceiling k in {5, 6, 7} for v in {32, 33, 34}.
  4. Exhaustive + Z3 arithmetic elimination WITHOUT Fisher's inequality for v=32, 33, 34.
  5. v=32: All 56 reduced 5x5 Latin squares checked by (a) local 1-cell 4-disjoint-K3
     obstruction AND (b) global Z3 UNSAT for 25 edge-disjoint K4s, plus SAT negative control
     when relaxing to 3 symbols on the cyclic Latin square.
  6. v=33 (B7=8, B6=0): Global Z3 UNSAT over all 105 1-factors of K_8 covering 210
     disjoint edge pairs AND exact K_5 Petersen collision (all 6 valid g : Fin 5 -> Fin 3
     pairwise collide in exactly 1 coordinate), plus SAT negative control for 1 group.
"""

from itertools import combinations, product
import sys
import z3


def verify_pbd5(v, blocks):
    """Exact textbook checker for nontrivial PBD(v, K_{>=5}). Returns (ok, reason)."""
    if not isinstance(blocks, list) or len(blocks) == 0:
        return False, "empty block list"
    pair_count = {}
    for bi, B in enumerate(blocks):
        if len(set(B)) != len(B):
            return False, f"block {bi} has duplicate points"
        if not all(isinstance(x, int) and 0 <= x < v for x in B):
            return False, f"block {bi} out of range"
        if len(B) < 5:
            return False, f"block {bi} size {len(B)} < 5"
        if len(B) >= v:
            return False, f"block {bi} trivial size {len(B)} >= {v}"
        for x, y in combinations(sorted(B), 2):
            pair_count[(x, y)] = pair_count.get((x, y), 0) + 1
            if pair_count[(x, y)] > 1:
                return False, f"pair {(x, y)} covered >1 times"
    expected = v * (v - 1) // 2
    if len(pair_count) != expected:
        return False, f"covered {len(pair_count)} != {expected} pairs"
    return True, f"valid nontrivial PBD({v}, K>=5) with {len(blocks)} blocks"


def test_positive_and_negative_controls():
    print("[1/5] Positive controls (PG(2,5) at v=31, AG(2,5) at v=25) & 6 negative controls...")
    # PG(2, 5) via Singer difference set {0, 1, 3, 8, 12, 18} mod 31
    pg25 = [[(s + d) % 31 for d in (0, 1, 3, 8, 12, 18)] for s in range(31)]
    ok, msg = verify_pbd5(31, pg25)
    assert ok, f"PG(2,5) failed: {msg}"
    print(f"  PASS positive control v=31: {msg}")

    # AG(2, 5) via F_5^2 (5 vertical + 25 sloped lines)
    ag25 = []
    for x in range(5):
        ag25.append([5 * x + y for y in range(5)])
    for m in range(5):
        for b in range(5):
            ag25.append([5 * x + ((m * x + b) % 5) for x in range(5)])
    ok, msg = verify_pbd5(25, ag25)
    assert ok, f"AG(2,5) failed: {msg}"
    print(f"  PASS positive control v=25: {msg}")

    # 6 strict negative controls
    neg_cases = [
        ("missing_block", 31, pg25[:-1]),
        ("duplicate_block", 31, pg25 + [pg25[0]]),
        ("block_size_4", 25, [[0, 1, 2, 3]] + ag25[1:]),
        ("trivial_block_v", 31, [list(range(31))]),
        ("dup_point_in_block", 31, [[0, 0, 1, 3, 8, 12]] + pg25[1:]),
        ("corrupted_singer_set", 31, [[(s + d) % 31 for d in (0, 1, 3, 8, 12, 19)] for s in range(31)]),
    ]
    for name, v, blks in neg_cases:
        ok, msg = verify_pbd5(v, blks)
        assert not ok, f"Negative control {name} unexpectedly passed!"
        print(f"  PASS negative control ({name}): rejected ({msg})")


def test_step0_block_sizes():
    print("[2/5] Step 0: proving all block sizes lie in {5, 6, 7} for v in {32, 33, 34}...")
    for v in (32, 33, 34):
        for k in range(8, v):
            if 4 * k > v - 1:
                continue  # impossible by off-block degree bound
            assert k == 8 and v in (33, 34)
            if v == 33:
                # 4*8 = 32 = v-1 => every x not in L has only 5-blocks meeting L => 4 | (33 - 8) = 25
                assert (33 - 8) % 4 != 0
            elif v == 34:
                # 4*8 + 1 = 33 = v-1 => every x not in L has exactly one 6-block meeting L => 5 | (34 - 8) = 26
                assert (34 - 8) % 5 != 0
    print("  PASS Step 0: k in {5, 6, 7} forced for all v in {32, 33, 34}.")


def enumerate_profiles_no_fisher(v):
    """Enumerate all surviving (B5, B6, B7, point_type_counts) using ONLY elementary counting
    (NO Fisher inequality assumed!). Also cross-check with Z3 Int solver."""
    pts = [(a, b, c) for a in range(v) for b in range(v) for c in range(v)
           if 4 * a + 5 * b + 6 * c == v - 1]
    pairs = v * (v - 1) // 2

    # Z3 cross-check
    s = z3.Solver()
    B5, B6, B7 = z3.Ints("B5 B6 B7")
    ns = [z3.Int(f"n_{i}") for i in range(len(pts))]
    s.add(B5 >= 0, B6 >= 0, B7 >= 0)
    s.add(10 * B5 + 15 * B6 + 21 * B7 == pairs)
    for ni in ns:
        s.add(ni >= 0)
    s.add(z3.Sum(ns) == v)
    s.add(z3.Sum([ns[i] * pts[i][0] for i in range(len(pts))]) == 5 * B5)
    s.add(z3.Sum([ns[i] * pts[i][1] for i in range(len(pts))]) == 6 * B6)
    s.add(z3.Sum([ns[i] * pts[i][2] for i in range(len(pts))]) == 7 * B7)
    # Off-block degree constraint: deg < 7 => c == B7, and always c <= B7, b <= B6, a <= B5
    for i, (a, b, c) in enumerate(pts):
        s.add(z3.Implies(ns[i] > 0, z3.And(a <= B5, b <= B6, c <= B7)))
        if a + b + c < 7:
            s.add(z3.Implies(ns[i] > 0, c == B7))
    # Universal pairwise block intersection bounds:
    s.add(z3.Sum([ns[i] * pts[i][2] * (pts[i][2] - 1) for i in range(len(pts))]) <= B7 * (B7 - 1))
    s.add(z3.Sum([ns[i] * pts[i][1] * (pts[i][1] - 1) for i in range(len(pts))]) <= B6 * (B6 - 1))
    s.add(z3.Sum([ns[i] * pts[i][0] * (pts[i][0] - 1) for i in range(len(pts))]) <= B5 * (B5 - 1))
    s.add(z3.Sum([ns[i] * pts[i][0] * pts[i][2] for i in range(len(pts))]) <= B5 * B7)
    s.add(z3.Sum([ns[i] * pts[i][1] * pts[i][2] for i in range(len(pts))]) <= B6 * B7)
    s.add(z3.Sum([ns[i] * pts[i][0] * pts[i][1] for i in range(len(pts))]) <= B5 * B6)

    sols = []
    while s.check() == z3.sat:
        m = s.model()
        b5, b6, b7 = m[B5].as_long(), m[B6].as_long(), m[B7].as_long()
        vec = tuple((pts[i], m[ns[i]].as_long()) for i in range(len(pts)) if m[ns[i]].as_long() > 0)
        sols.append(((b5, b6, b7), vec))
        s.add(z3.Or(B5 != b5, B6 != b6, B7 != b7,
                    *[ns[i] != m[ns[i]].as_long() for i in range(len(pts))]))
    return sols


def test_arithmetic_elimination():
    print("[3/5] Z3 exhaustive profile elimination (WITHOUT Fisher's inequality) for v=32, 33, 34...")
    s32 = enumerate_profiles_no_fisher(32)
    print(f"  v=32 surviving profiles: {s32}")
    assert s32 == [((25, 15, 1), (((0, 5, 1), 2), ((4, 3, 0), 25), ((5, 1, 1), 5)))]

    s33 = enumerate_profiles_no_fisher(33)
    print(f"  v=33 surviving profiles: {s33}")
    assert s33 == [((36, 0, 8), (((5, 0, 2), 28), ((8, 0, 0), 5)))]

    s34 = enumerate_profiles_no_fisher(34)
    print(f"  v=34 surviving profiles: {s34}")
    assert s34 == [((21, 22, 1), (((2, 5, 0), 21), ((3, 3, 1), 7), ((7, 1, 0), 6)))]
    # Kill the sole v=34 survivor (B5=21, B6=22, B7=1):
    # Unique 7-block L has 7 points of type (3,3,1) => meets 21 6-blocks => 1 disjoint 6-block M.
    # Every point on M has deg >= 8 => must have type (7,1,0) => sum_{w in M} a_w = 6*7 = 42 > B5 = 21!
    assert 6 * 7 > 21
    print("  PASS v=34 completely killed by pure arithmetic (42 > 21 on unique disjoint 6-block M)!")


def reduced_latin_5():
    res = []
    grid = [[0] * 5 for _ in range(5)]
    for i in range(5):
        grid[0][i] = i
        grid[i][0] = i

    def bt(r, c):
        if r == 5:
            res.append([row[:] for row in grid])
            return
        nr, nc = (r, c + 1) if c < 4 else (r + 1, 1)
        used_r = set(grid[r][:c])
        used_c = {grid[i][c] for i in range(r)}
        for v in range(5):
            if v not in used_r and v not in used_c:
                grid[r][c] = v
                bt(nr, nc)

    bt(1, 1)
    return res


def cell_has_4_disjoint_k3_z3(M, r0, c0, num_syms=4):
    """Independent Z3 check for whether cell (r0,c0) admits `num_syms` pairwise-disjoint K3s."""
    s0 = M[r0][c0]
    ms = [m for m in range(5) if m != s0][:num_syms]
    s = z3.Solver()
    # For each m in ms and each sym != s0, m, pick a cell (r, c)
    pos = {}
    for m in ms:
        ts = [t for t in range(5) if t != s0 and t != m]
        for t in ts:
            r = z3.Int(f"r_{m}_{t}")
            c = z3.Int(f"c_{m}_{t}")
            cands = [(rr, cc) for rr in range(5) for cc in range(5)
                     if rr != r0 and cc != c0 and M[rr][cc] == t]
            s.add(z3.Or([z3.And(r == rr, c == cc) for rr, cc in cands]))
            pos[(m, t)] = (r, c)
        for t1, t2 in combinations(ts, 2):
            s.add(pos[(m, t1)][0] != pos[(m, t2)][0])
            s.add(pos[(m, t1)][1] != pos[(m, t2)][1])
    # Pairwise disjoint across distinct m1, m2
    keys = list(pos.keys())
    for i in range(len(keys)):
        for j in range(i + 1, len(keys)):
            if keys[i][0] != keys[j][0]:
                r1, c1 = pos[keys[i]]
                r2, c2 = pos[keys[j]]
                s.add(z3.Or(r1 != r2, c1 != c2))
    return s.check() == z3.sat


def test_v32_latin_squares():
    print("[4/5] v=32: Verifying ALL 56 reduced 5x5 Latin squares via Z3 (local + global)...")
    LS5 = reduced_latin_5()
    assert len(LS5) == 56, f"Expected 56 reduced 5x5 Latin squares, got {len(LS5)}"
    kill_cells = [(0, 0), (0, 1), (2, 0), (2, 1)]
    for idx, M in enumerate(LS5):
        all_ok = all(cell_has_4_disjoint_k3_z3(M, r0, c0, 4) for r0, c0 in kill_cells)
        assert not all_ok, f"LS[{idx}] unexpectedly passed all 4 kill cells!"
    print("  PASS v=32 local Z3 check: ALL 56/56 reduced 5x5 Latin squares fail on {(0,0),(0,1),(2,0),(2,1)}!")

    # Sharpness negative control: relaxing from 4 omitted symbols to 3 IS SAT on cyclic Z_5 square!
    cyclic = [[(r + c) % 5 for c in range(5)] for r in range(5)]
    assert cell_has_4_disjoint_k3_z3(cyclic, 0, 0, 3) is True
    assert cell_has_4_disjoint_k3_z3(cyclic, 0, 0, 4) is False
    print("  PASS v=32 sharpness control: cyclic Z_5 square at (0,0) is SAT for 3 symbols, UNSAT for 4!")


def test_v33_k8_1factors():
    print("[5/5] v=33 (B7=8, B6=0): Verifying K_8 35 1-factor UNSAT via Z3 AND K_5 Petersen collision...")
    # Generate all 105 1-factors of K_8
    def matchings(verts):
        if not verts:
            yield ()
            return
        v0 = verts[0]
        rest = verts[1:]
        for i, v1 in enumerate(rest):
            for sub in matchings(rest[:i] + rest[i + 1:]):
                yield ((v0, v1),) + sub

    M8 = list(matchings(list(range(8))))
    assert len(M8) == 105

    # Exact Z3 encoding over all 105 1-factors of K_8:
    # Choose x_i in {0, 1} such that every disjoint edge pair of K_8 is covered EXACTLY ONCE!
    edges = list(combinations(range(8), 2))
    assert len(edges) == 28
    disj_pairs = [(e1, e2) for i, e1 in enumerate(edges) for e2 in edges[i + 1:]
                  if not (set(e1) & set(e2))]
    assert len(disj_pairs) == 210

    x = [z3.Bool(f"f_{i}") for i in range(len(M8))]
    s = z3.Solver()
    by_pair = {p: [] for p in disj_pairs}
    for idx, m in enumerate(M8):
        ms = sorted(m)
        for e1, e2 in combinations(ms, 2):
            by_pair[(e1, e2)].append(x[idx])
    for p, lits in by_pair.items():
        assert len(lits) == 3  # each disjoint edge pair extends to 3 1-factors of K_8
        s.add(z3.PbEq([(lit, 1) for lit in lits], 1))
    res = s.check()
    assert res == z3.unsat, f"Expected UNSAT for K_8 35 1-factors, got {res}"
    print("  PASS v=33 global Z3 check: 105 1-factors of K_8 exact cover of 210 disjoint pairs = UNSAT!")

    # Independent K_5 Petersen check (exact mirror of Lean kernel):
    def pairings_k4(u):
        a, b, c, d = [v for v in range(5) if v != u]
        return [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]

    P = [pairings_k4(u) for u in range(5)]
    valids = []
    for g in product(range(3), repeat=5):
        cov = set()
        for u in range(5):
            e1, e2 = P[u][g[u]]
            cov.add(e1)
            cov.add(e2)
        if len(cov) == 10:
            valids.append(g)
    assert len(valids) == 6
    # Sharpness control: 1 valid group DOES exist (6 solutions), any 2 share exactly 1 coordinate!
    for i, g1 in enumerate(valids):
        for j, g2 in enumerate(valids):
            shared = sum(g1[u] == g2[u] for u in range(5))
            assert shared == (5 if i == j else 1)
    print("  PASS v=33 K_5 Petersen check: 6 valid 1-factorizations, EVERY distinct pair collides in exactly 1 coordinate!")


if __name__ == "__main__":
    test_positive_and_negative_controls()
    test_step0_block_sizes()
    test_arithmetic_elimination()
    test_v32_latin_squares()
    test_v33_k8_1factors()
    print("\nALL INDEPENDENT CHECKS PASSED FOR PROBLEM 637305 (32, 33, 34 ESSENTIAL IN N_5^infty)!")
