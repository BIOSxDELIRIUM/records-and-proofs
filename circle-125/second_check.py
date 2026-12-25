#!/usr/bin/env python3
# Written by Gemini 4 Neon from the statement alone. One change by us: a solver setting that was given twice is given once.
"""Verify non-existence of 5-AP-free subsets A of Z/125Z with |A| >= GOAL and |Z| <= 8."""

from __future__ import annotations

import argparse
import json
import math
import multiprocessing
import os
from pathlib import Path
import time
from typing import Any

from ortools.sat.python import cp_model

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')

FULL_MASK_25 = (1 << 25) - 1

# Worker-local read-only state initialized once per process.
_PROGS125: list[tuple[int, tuple[int, int, int, int, int]]] = []
_PROGS25: list[tuple[int, tuple[int, ...]]] = []
_GOAL: int = 64
_TIME_LIMIT: float = 0.0


def build_progs_mod_125() -> list[tuple[int, tuple[int, int, int, int, int]]]:
    """Build all 5-term arithmetic progressions modulo 125 from the definition."""
    progs: set[tuple[int, int, int, int, int]] = set()
    for a in range(125):
        for d in range(1, 125):
            p = tuple(sorted((a + i * d) % 125 for i in range(5)))
            assert len(set(p)) == 5
            progs.add(p)
    assert len(progs) == 7525, f"Expected 7525 progressions mod 125, got {len(progs)}"

    result: list[tuple[int, tuple[int, int, int, int, int]]] = []
    for p in sorted(progs):
        z_mask = 0
        for r in p:
            z_mask |= 1 << (r % 25)
        result.append((z_mask, p))
    return result


def build_progs_mod_25() -> list[tuple[int, tuple[int, ...]]]:
    """Build all 5-term arithmetic progressions modulo 25 and their 25-element lifts."""
    progs25: set[tuple[int, int, int, int, int]] = set()
    for a in range(25):
        for d in range(1, 25):
            p = tuple(sorted((a + i * d) % 25 for i in range(5)))
            assert len(set(p)) == 5
            progs25.add(p)
    assert len(progs25) == 255, f"Expected 255 progressions mod 25, got {len(progs25)}"

    result: list[tuple[int, tuple[int, ...]]] = []
    for p in sorted(progs25):
        p_mask = 0
        lifted: list[int] = []
        for y in p:
            p_mask |= 1 << y
            for k in range(5):
                lifted.append(y + 25 * k)
        result.append((p_mask, tuple(lifted)))
    return result


def build_mult_tables() -> tuple[tuple[list[int], list[int]], ...]:
    """Precompute lookup tables for y -> u*y (mod 25) on 25-bit masks for all u in (Z/25Z)*."""
    tables: list[tuple[list[int], list[int]]] = []
    for u in range(1, 25):
        if u % 5 == 0:
            continue
        low = [0] * (1 << 13)
        for b in range(13):
            step = 1 << b
            bit_img = 1 << ((u * b) % 25)
            for i in range(step):
                low[i | step] = low[i] | bit_img
        high = [0] * (1 << 12)
        for j in range(12):
            step = 1 << j
            bit_img = 1 << ((u * (13 + j)) % 25)
            for i in range(step):
                high[i | step] = high[i] | bit_img
        tables.append((low, high))
    assert len(tables) == 20
    return tuple(tables)


def canonicalize_subset(
    mask: int, mult_tables: tuple[tuple[list[int], list[int]], ...]
) -> tuple[int, int]:
    """Return (canonical_min_mask, orbit_size) under the 500 maps y -> u*y + c (mod 25).

    For any non-empty subset S of Z/25Z, the minimum integer bitmask in the orbit of S
    must contain 0 (otherwise translating by -min(S) strictly decreases the integer mask).
    The maps sending some a in S to 0 are precisely y -> u*(y - a) (mod 25) for a in S
    and u in (Z/25Z)*, and the number of such maps achieving the minimum equals |Stab(S)|.
    """
    if mask == 0:
        return 0, 1

    best = FULL_MASK_25 + 1
    stab_count = 0
    t = mask
    while t:
        lsb = t & -t
        a = lsb.bit_length() - 1
        t ^= lsb
        rot = ((mask >> a) | (mask << (25 - a))) & FULL_MASK_25
        lo = rot & 0x1FFF
        hi = rot >> 13
        for low_tbl, high_tbl in mult_tables:
            img = low_tbl[lo] | high_tbl[hi]
            if img < best:
                best = img
                stab_count = 1
            elif img == best:
                stab_count += 1

    assert stab_count > 0 and 500 % stab_count == 0
    return best, 500 // stab_count


def enumerate_orbits(max_size: int = 8) -> dict[int, list[tuple[int, int]]]:
    """Enumerate AGL(1, Z/25Z) orbits on subsets of Z/25Z of sizes 0..max_size."""
    mult_tables = build_mult_tables()
    orbits: dict[int, list[tuple[int, int]]] = {0: [(0, 1)]}
    assert sum(sz for _, sz in orbits[0]) == math.comb(25, 0)

    for size in range(1, max_size + 1):
        seen: dict[int, int] = {}
        for prev_mask, _ in orbits[size - 1]:
            for y in range(25):
                bit = 1 << y
                if prev_mask & bit:
                    continue
                cand = prev_mask | bit
                canon, orbit_size = canonicalize_subset(cand, mult_tables)
                if canon not in seen:
                    seen[canon] = orbit_size
                else:
                    assert seen[canon] == orbit_size

        total = sum(seen.values())
        expected = math.comb(25, size)
        assert total == expected, (
            f"Orbit size sum mismatch for |Z|={size}: got {total}, expected {expected}"
        )
        orbits[size] = sorted(seen.items())

    return orbits


def mask_to_list(mask: int) -> list[int]:
    """Decode a 25-bit bitmask into a sorted list of residues modulo 25."""
    return [y for y in range(25) if (mask >> y) & 1]


def _init_worker(
    progs125: list[tuple[int, tuple[int, int, int, int, int]]],
    progs25: list[tuple[int, tuple[int, ...]]],
    goal: int,
    time_limit: float,
) -> None:
    global _PROGS125, _PROGS25, _GOAL, _TIME_LIMIT
    _PROGS125 = progs125
    _PROGS25 = progs25
    _GOAL = goal
    _TIME_LIMIT = time_limit


def _solve_case(case: tuple[int, int, int]) -> dict[str, Any]:
    """Build and solve the CP-SAT model for one orbit representative Z."""
    z_size, z_mask, orbit_size = case
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x_{i}") for i in range(125)]

    non_z: list[int] = []
    for y in range(25):
        fiber = [y + 25 * k for k in range(5)]
        if (z_mask >> y) & 1:
            for r in fiber:
                model.Add(x[r] == 0)
        else:
            non_z.append(y)
            model.AddLinearConstraint(sum(x[r] for r in fiber), 1, 4)

    # Symmetry breaking via kernel maps x -> (1 + 25*k)*x + 25*b (mod 125), which fix every
    # residue class mod 25 and act independently as cyclic shifts on two fibers y0, y1 with
    # y0 != y1 (mod 5). Since each non-Z fiber has at least one missing element, we may WLOG
    # assume y0 not in A and y1 not in A.
    y0 = non_z[0]
    y1 = next(y for y in non_z[1:] if y % 5 != y0 % 5)
    model.Add(x[y0] == 0)
    model.Add(x[y1] == 0)

    # No 5-term arithmetic progression modulo 125 is contained in A.
    for p_zmask, p in _PROGS125:
        if (p_zmask & z_mask) == 0:
            model.AddBoolOr([x[r].Not() for r in p])

    # Valid cut (Brouwer-Schrijver / Jamison bound in AG(2, 5)): for every 5-AP P mod 25,
    # A has at most 16 elements in the 25-element preimage of P.
    for p_mask, lifted in _PROGS25:
        if (p_mask & z_mask) == 0:
            model.Add(sum(x[r] for r in lifted) <= 16)

    # Cardinality requirement |A| >= GOAL.
    model.Add(sum(x) >= _GOAL)

    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    if _TIME_LIMIT > 0.0:
        solver.parameters.max_time_in_seconds = _TIME_LIMIT

    t0 = time.perf_counter()
    status = solver.Solve(model)
    elapsed = time.perf_counter() - t0

    assert status != cp_model.MODEL_INVALID, f"Invalid CP-SAT model for z_mask={z_mask}"

    a_list: list[int] | None = None
    if status == cp_model.INFEASIBLE:
        status_str = "INFEASIBLE"
    elif status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        status_str = "FEASIBLE"
        a_list = [i for i in range(125) if solver.Value(x[i]) == 1]
    else:
        status_str = "UNDECIDED"

    return {
        "goal": _GOAL,
        "z_size": z_size,
        "z_mask": z_mask,
        "z": mask_to_list(z_mask),
        "orbit_size": orbit_size,
        "status": status_str,
        "elapsed_s": round(elapsed, 4),
        "A": a_list,
    }


def verify_solution_from_definition(
    a_list: list[int], goal: int, expected_z: list[int] | None = None
) -> None:
    """Independently check conditions (a), (b), (c) directly from the definition."""
    assert all(isinstance(v, int) and 0 <= v < 125 for v in a_list), (
        "A must consist of integers in 0..124"
    )
    a_set = set(a_list)
    assert len(a_set) == len(a_list), "A contains duplicate elements"

    # (a) No five terms a, a+d, a+2d, a+3d, a+4d (mod 125) with d != 0.
    for a in a_set:
        for d in range(1, 125):
            if all((a + i * d) % 125 in a_set for i in range(5)):
                prog = [(a + i * d) % 125 for i in range(5)]
                raise AssertionError(
                    f"Definition check (a) failed: A contains 5-AP {prog} (a={a}, d={d})"
                )

    # (b) |A| >= GOAL.
    assert len(a_set) >= goal, (
        f"Definition check (b) failed: |A|={len(a_set)} < GOAL={goal}"
    )

    # (c) |Z| <= 8 where Z = {y mod 25 : A has no element congruent to y mod 25}.
    present_mod25 = {v % 25 for v in a_set}
    z_actual = sorted(set(range(25)) - present_mod25)
    assert len(z_actual) <= 8, (
        f"Definition check (c) failed: |Z|={len(z_actual)} > 8 (Z={z_actual})"
    )
    if expected_z is not None:
        assert z_actual == sorted(expected_z), (
            f"Empty classes Z mismatch: got {z_actual}, expected {sorted(expected_z)}"
        )


def load_log(log_path: Path, goal: int) -> dict[int, dict[str, Any]]:
    """Load previously completed cases matching `goal` from the JSONL log file."""
    completed: dict[int, dict[str, Any]] = {}
    if not log_path.exists():
        return completed

    with log_path.open("r", encoding="utf-8") as fh:
        for line_no, raw_line in enumerate(fh, start=1):
            line = raw_line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError as exc:
                raise ValueError(
                    f"Malformed JSON in {log_path} at line {line_no}: {exc}"
                ) from exc
            if rec.get("goal") == goal:
                completed[int(rec["z_mask"])] = rec
    return completed


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Verify by CP-SAT that no 5-AP-free subset A of Z/125Z has |A| >= GOAL "
            "and at most 8 empty residue classes modulo 25."
        )
    )
    parser.add_argument(
        "--goal",
        type=int,
        default=64,
        help="Minimum required size |A| >= GOAL (default: 64).",
    )
    parser.add_argument(
        "--processes",
        "--workers",
        "-j",
        type=int,
        default=os.cpu_count() or 1,
        help="Number of parallel processes, 1 CP-SAT worker each (default: CPU count).",
    )
    parser.add_argument(
        "--log",
        type=Path,
        default=None,
        help="Path to log file (default: mod125_goal<GOAL>.log).",
    )
    parser.add_argument(
        "--time-limit",
        type=float,
        default=0.0,
        help="Optional CP-SAT time limit in seconds per case; 0 means no limit (default: 0).",
    )
    args = parser.parse_args()
    if args.goal < 0:
        parser.error("--goal must be non-negative")
    if args.processes < 1:
        parser.error("--processes must be at least 1")
    if args.log is None:
        args.log = Path(f"mod125_goal{args.goal}.log")
    return args


def main() -> None:
    args = parse_args()
    start_time = time.perf_counter()

    # 1. Build all 5-term progressions modulo 125 from the definition and assert 7525.
    progs125 = build_progs_mod_125()
    progs25 = build_progs_mod_25()
    print(f"Built {len(progs125)} five-term progressions mod 125 (verified == 7525).")

    # 2. Enumerate orbits for |Z| = 0..8 and assert sum of orbit sizes == C(25, |Z|).
    orbits = enumerate_orbits(max_size=8)
    for size in range(9):
        orbit_count = len(orbits[size])
        subset_total = sum(sz for _, sz in orbits[size])
        print(
            f"  |Z| = {size}: {orbit_count:4d} orbits, "
            f"sum of sizes = {subset_total} == C(25, {size})"
        )

    # Order cases easiest (largest |Z|) first.
    all_cases: list[tuple[int, int, int]] = []
    for size in range(8, -1, -1):
        for z_mask, orbit_size in orbits[size]:
            all_cases.append((size, z_mask, orbit_size))

    # Load existing log and skip already logged cases.
    results_by_mask = load_log(args.log, args.goal)
    pending_cases = [case for case in all_cases if case[1] not in results_by_mask]
    skipped_count = len(all_cases) - len(pending_cases)

    print(
        f"Total orbit cases: {len(all_cases)} | "
        f"Skipped from log ({args.log}): {skipped_count} | "
        f"Pending: {len(pending_cases)} | "
        f"Processes: {args.processes}"
    )

    if pending_cases:
        args.log.parent.mkdir(parents=True, exist_ok=True)
        solved_now = 0
        with args.log.open("a", encoding="utf-8") as log_fh:
            if args.processes == 1:
                _init_worker(progs125, progs25, args.goal, args.time_limit)
                for case in pending_cases:
                    rec = _solve_case(case)
                    log_fh.write(json.dumps(rec, separators=(",", ":")) + "\n")
                    log_fh.flush()
                    results_by_mask[rec["z_mask"]] = rec
                    solved_now += 1
                    if rec["status"] == "FEASIBLE" or solved_now % 100 == 0 or solved_now == len(pending_cases):
                        print(
                            f"Progress: {skipped_count + solved_now}/{len(all_cases)} "
                            f"(last |Z|={rec['z_size']}, status={rec['status']}, {rec['elapsed_s']}s)"
                        )
            else:
                with multiprocessing.Pool(
                    processes=args.processes,
                    initializer=_init_worker,
                    initargs=(progs125, progs25, args.goal, args.time_limit),
                ) as pool:
                    for rec in pool.imap_unordered(_solve_case, pending_cases, chunksize=1):
                        log_fh.write(json.dumps(rec, separators=(",", ":")) + "\n")
                        log_fh.flush()
                        results_by_mask[rec["z_mask"]] = rec
                        solved_now += 1
                        if rec["status"] == "FEASIBLE" or solved_now % 100 == 0 or solved_now == len(pending_cases):
                            print(
                                f"Progress: {skipped_count + solved_now}/{len(all_cases)} "
                                f"(last |Z|={rec['z_size']}, status={rec['status']}, {rec['elapsed_s']}s)"
                            )

    # 5. Final summary and verification from the definition for any feasible case.
    infeasible = 0
    feasible_records: list[dict[str, Any]] = []
    undecided = 0

    for _, z_mask, _ in all_cases:
        rec = results_by_mask[z_mask]
        status = rec["status"]
        if status == "INFEASIBLE":
            infeasible += 1
        elif status == "FEASIBLE":
            feasible_records.append(rec)
        else:
            undecided += 1

    total_elapsed = time.perf_counter() - start_time
    print(f"\nFinished in {total_elapsed:.2f}s (GOAL={args.goal}).")
    print(f"Infeasible: {infeasible}")
    print(f"Feasible:   {len(feasible_records)}")
    print(f"Undecided:  {undecided}")

    for rec in feasible_records:
        a_list = rec["A"]
        z_list = rec["z"]
        assert a_list is not None, f"Feasible record missing A: {rec}"
        verify_solution_from_definition(a_list, args.goal, expected_z=z_list)
        print(
            f"\nFeasible case |Z|={rec['z_size']}, Z={z_list}, |A|={len(a_list)} "
            f"(verified from definition):"
        )
        print(f"A = {sorted(a_list)}")


if __name__ == "__main__":
    main()
