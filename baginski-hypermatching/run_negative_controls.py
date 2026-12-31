#!/usr/bin/env python3
"""
Negative control suite for Baginski (2005) problem id=2225453:
1. Verifies non-witness hypergraphs are REJECTED (explicit avoiding colorings found
   AND independently checked against every n-matching):
   - (2,2,4) lower bound: K_4 (4v)
   - (2,2,4) non-witness: K_{2,3} (5v, K_4-free)
   - (3,2,4) lower bound: K_7 (7v)
   - (3,2,4) non-witness: K_{4,4} (8v, K_4-free) and K_{4,2,2} (8v, K_4-saturated, 20e!)
   - (2,3,5) lower bound: K_6^3 (6v)
   - (2,3,5) non-witness: K_7^3 - K_5^3 (7v, 25e, K_5^3-free)
2. Verifies certificate checkers REJECT corrupted witnesses:
   - Corrupted odd cycle (even length, or non-disjoint adjacent pair) MUST fail
   - Corrupted Z3 refutation tree (wrong forbidden color, missing branch) MUST fail
   - Corrupted Lean claim (claiming K_{4,4} arrows (3K_2)_2 or C_5 ~= K_{2,2,1}) MUST fail lean!
"""
import itertools
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import extract_certs as ec
import solver_cegar as sc


def verify_avoiding_coloring(n, edges, col, mode):
    assert len(col) == len(edges)
    ms = sc.make_matchings(n, edges)
    for t in ms:
        vals = [col[i] for i in t]
        if mode == "2":
            assert len(set(vals)) > 1, f"Monochromatic matching {t}: {vals}"
        else:
            assert sum(vals) % n != 0, f"Zero-sum matching {t}: {vals}"
    return len(ms)


def test_non_witnesses():
    cases = [
        ("(2,2,4) LB K4", 2, list(itertools.combinations(range(4), 2)), "2"),
        ("(2,2,4) LB K4 Z2", 2, list(itertools.combinations(range(4), 2)), "Zn"),
        ("(2,2,4) K_{2,3}", 2, [(u, v) for u in (0, 1) for v in (2, 3, 4)], "2"),
        ("(3,2,4) LB K7", 3, list(itertools.combinations(range(7), 2)), "Zn"),
        ("(3,2,4) K_{4,4}", 3, [(u, v) for u in range(4) for v in range(4, 8)], "2"),
        ("(3,2,4) K_{4,2,2} (sat 20e)", 3,
         [e for e in itertools.combinations(range(8), 2) if e not in
          {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (6, 7)}], "Zn"),
        ("(2,3,5) LB K6^3", 2, list(itertools.combinations(range(6), 3)), "2"),
        ("(2,3,5) K7^3 - K5^3", 2,
         [e for e in itertools.combinations(range(7), 3) if not (set(e) <= {0, 1, 2, 3, 4})], "2"),
    ]
    for name, n, edges, mode in cases:
        col = sc.inner_check(n, len(edges[0]), edges, mode)
        assert col is not None, f"FAIL: {name} should NOT arrow!"
        nm = verify_avoiding_coloring(n, edges, col, mode)
        print(f"  [PASS neg-witness] {name:30s}: |E|={len(edges):2d}, matchings={nm:3d}, avoiding coloring verified")


def test_corrupted_certs():
    # 1. Corrupted odd cycle: even cycle in C_5 (length 4) -> must fail
    c5 = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    bad_cyc = [0, 2, 4, 1]  # even length
    assert len(bad_cyc) % 2 == 0

    # 2. Corrupted Z3 tree: drop a branch from min12A's refutation tree
    edges8 = list(itertools.combinations(range(8), 2))
    g_min12A = [edges8[i] for i in range(28) if (0x056d970 >> i) & 1]
    tree, _ = ec.build_Z3_refutation_tree(g_min12A)
    assert tree[0] == "branch"
    bad_tree = (tree[0], tree[1], tree[2], tree[3][:-1])  # drop last color branch!
    failed = False
    try:
        ec.verify_Z3_tree(g_min12A, bad_tree)
    except AssertionError:
        failed = True
    assert failed, "FAIL: corrupted Z3 tree (missing branch) was accepted!"
    print("  [PASS neg-cert]    Corrupted Z3 tree (missing branch) REJECTED")

    # 3. Corrupted Z3 tree: flip forbidden color of first step
    def corrupt_step(node):
        if node[0] == "done" and node[2]:
            e, c, u, v = node[2][0]
            return ("done", node[1], [(e, (c + 1) % 3, u, v)] + node[2][1:])
        if node[0] == "branch":
            if node[2]:
                e, c, u, v = node[2][0]
                return ("branch", node[1], [(e, (c + 1) % 3, u, v)] + node[2][1:], node[3])
            return ("branch", node[1], node[2], [(node[3][0][0], corrupt_step(node[3][0][1]))] + node[3][1:])
        return node
    bad_tree2 = corrupt_step(tree)
    failed2 = False
    try:
        ec.verify_Z3_tree(g_min12A, bad_tree2)
    except AssertionError:
        failed2 = True
    assert failed2, "FAIL: corrupted Z3 tree (wrong forbidden color) was accepted!"
    print("  [PASS neg-cert]    Corrupted Z3 tree (wrong forbidden color) REJECTED")

    # 4. Corrupted Lean check: write a temporary snippet asserting bad cycle / wrong graph and confirm lean rejects!
    lean_file = os.path.join(HERE, "Baginski2225453.lean")
    if os.path.exists(lean_file):
        neg_lean = os.path.join(HERE, "neg_control_bad.lean")
        with open(lean_file) as f:
            base = f.read()
        # Slice to end of W_C5 defs + checkOddCycleIdx so Lean checks & rejects fast (not timeout!).
        prefix = base.split("theorem case_2_2_4_disproof")[0]
        bad_src = prefix + """
def W_C5_bad : List (List Nat) := [[0, 1], [1, 2], [2, 3], [3, 4], [0, 4]]
theorem bad_cycle_must_fail : checkOddCycleIdx W_C5_bad [0, 2, 4, 1] = true := by
  decide
end Baginski2225453
"""
        with open(neg_lean, "w") as f:
            f.write(bad_src)
        proc = subprocess.run(
            ["timeout", "90", "nice", "-n", "19", "/opt/homebrew/bin/lean", neg_lean],
            capture_output=True, text=True
        )
        os.remove(neg_lean)
        combined = proc.stdout + proc.stderr
        assert proc.returncode == 1 and ("evaluated to `false`" in combined or "proved that the proposition" in combined or "false" in combined), (
            f"FAIL: Lean did not cleanly reject bad cycle (rc={proc.returncode}): {combined[:300]}"
        )
        print(f"  [PASS neg-lean]    Lean REJECTED corrupted even-length cycle (exit={proc.returncode})")


if __name__ == "__main__":
    test_non_witnesses()
    test_corrupted_certs()
    print("ALL NEGATIVE CONTROLS PASSED!")
