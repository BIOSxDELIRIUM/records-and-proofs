#!/usr/bin/env python3
"""Negative control tests for Problem id=6644180.

Each test constructs a deliberately corrupted certificate / false claim and
verifies that our independent verifier (and Lean 4.36 compiler) REJECTS it.
"""

from __future__ import annotations
from pathlib import Path
import subprocess
import sys
import tempfile

from metric_dim_z3 import (
    all_pairs_dist,
    attach_pendants,
    is_resolving_set,
    verify_counterexample,
    verify_planar_polytope,
)

W5_ADJ = [
    [1, 2, 3, 4, 5],
    [0, 5, 2],
    [0, 1, 3],
    [0, 2, 4],
    [0, 3, 5],
    [0, 4, 1],
]


def expect_fail(label: str, fn) -> None:
    try:
        fn()
    except (AssertionError, ValueError, RuntimeError) as exc:
        print(f"PASS (rejected as expected): {label} -> {exc}")
        return
    raise SystemExit(f"FAIL (corrupted claim was ACCEPTED!): {label}")


def main() -> None:
    # 1. False claim: W_5' (triangular face [0,1,2]) has dim(G') = 2
    expect_fail(
        "W_5' false dim(G') = 2",
        lambda: verify_counterexample("bad_dim", W5_ADJ, [0, 1, 2], 2, 2),
    )

    # 2. False claim: W_5 with pentagonal face (H_5) has dim(G') = 3
    expect_fail(
        "H_5 false dim(G') = 3",
        lambda: verify_counterexample("bad_h5", W5_ADJ, [1, 5, 4, 3, 2], 2, 3),
    )

    # 3. Non-facial cycle [0, 1, 3] (diagonal!)
    expect_fail(
        "Non-facial cycle [0, 1, 3]",
        lambda: verify_counterexample("bad_face", W5_ADJ, [0, 1, 3], 2, 3),
    )

    # 4. Non-3-connected graph (delete spoke (0,1) -> no, delete (0,1) and (0,2)? Check 2-cut)
    not_3conn = [
        [1, 2],        # 0 deg 2
        [0, 2, 3],
        [0, 1, 3],
        [1, 2, 4, 5],
        [3, 5],
        [3, 4],
    ]
    expect_fail(
        "Non-3-connected graph",
        lambda: verify_planar_polytope(not_3conn),
    )

    # 5. Corrupted rotation system (swap two neighbors of vertex 0 -> non-planar Euler != 2)
    bad_rot = [list(a) for a in W5_ADJ]
    bad_rot[0] = [1, 3, 2, 4, 5]
    expect_fail(
        "Corrupted rotation system (wrong genus)",
        lambda: verify_planar_polytope(bad_rot),
    )

    # 6. Fake resolving set of size 2 for W_5' (triangular outer face)
    dist_gp = all_pairs_dist(attach_pendants(W5_ADJ, [0, 1, 2]))
    for bad_w in ([0, 1], [1, 2], [6, 7], [7, 8], [3, 4], [1, 8], [7, 2]):
        if is_resolving_set(dist_gp, bad_w):
            raise SystemExit(f"FAIL: {bad_w} unexpectedly resolves W_5'")
    print("PASS (rejected as expected): all 7 candidate 2-subsets fail to resolve W_5'")

    # 7. Lean negative control (if Proof6644180.lean exists and --with-lean passed)
    if "--with-lean" in sys.argv:
        here = Path(__file__).resolve().parent
        lean_src = (here / "Proof6644180_full.lean").read_text()
        target = "theorem w5_dim_Gp : HasDim (pendDist w5Dist w5Outer) 3"
        assert target in lean_src, f"Target not found in Proof6644180_full.lean: {target}"
        mutated = lean_src.replace(target, "theorem w5_dim_Gp : HasDim (pendDist w5Dist w5Outer) 2")
        with tempfile.NamedTemporaryFile(suffix=".lean", mode="w", delete=False) as tf:
            tf.write(mutated)
            tmp_path = Path(tf.name)
        try:
            proc = subprocess.run(
                ["nice", "-n", "19", "/opt/homebrew/bin/lean", str(tmp_path)],
                capture_output=True,
                text=True,
                timeout=60,
            )
            if proc.returncode == 0:
                raise SystemExit("FAIL: mutated Lean file unexpectedly compiled!")
            print(f"PASS (Lean rejected mutated theorem, exit={proc.returncode})")
        finally:
            tmp_path.unlink(missing_ok=True)

    print("ALL NEGATIVE CONTROLS PASSED")


if __name__ == "__main__":
    main()
