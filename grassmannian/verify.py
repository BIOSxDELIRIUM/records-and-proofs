#!/usr/bin/env python3
"""Recompute every packing in points/ and small/ from its coordinates, with 40-digit decimal arithmetic. Needs only Python.

  python3 grassmannian/verify.py                 all of them, about two minutes of processor time
  python3 grassmannian/verify.py 4-2-91 9-1-94   only these (m-n-N)
  python3 grassmannian/verify.py --live          all of them, then count those that still beat the table as it is now
  python3 grassmannian/verify.py --txt FOLDER    write m-n-N.txt files in the format of the table
"""
import html
import json
import os
import re
import sys
import urllib.request
from concurrent.futures import ProcessPoolExecutor
from decimal import Decimal, getcontext
from pathlib import Path

ROWS = 1064  # how many packings this page claims: a missing file is a failure, not a shorter list
SMALL_ROWS = 404  # the same for small/, where the smaller gains are kept apart
GAIN = Decimal("1e-6")
SMALL_GAIN = Decimal("1e-9")  # still more than the ten digits the table prints
TABLE = "https://cohn.mit.edu/grassmannian"
POINTS = Path(__file__).resolve().parent / "points"
SMALL = POINTS.with_name("small")
getcontext().prec = 40


def need(condition, message):
    if not condition:
        raise ValueError(message)


def orthonormal(vectors):
    basis = []
    for vector in vectors:
        v = [Decimal(x) for x in vector]
        size = sum(a * a for a in v).sqrt()
        for _ in range(2):  # Gram-Schmidt twice, so that rounding does not matter at this precision
            for q in basis:
                s = sum(a * b for a, b in zip(v, q))
                v = [a - s * b for a, b in zip(v, q)]
        length = sum(a * a for a in v).sqrt()
        need(length > size * Decimal("1e-12"), "the vectors of a subspace are dependent")
        basis.append([a / length for a in v])
    return basis


def smallest_squared_distance(m, n, N, vectors):
    """Minimum of n - tr(PQ) over all pairs of the N subspaces; n consecutive vectors span one subspace."""
    need(N > 1 and 0 < n < m, "wrong parameters")
    need(len(vectors) == n * N and all(len(v) == m for v in vectors), "wrong number of vectors or coordinates")
    S = [orthonormal(vectors[i * n:(i + 1) * n]) for i in range(N)]
    return min(n - sum(sum(a * b for a, b in zip(u, v)) ** 2 for u in S[i] for v in S[j])
               for i in range(N) for j in range(i + 1, N))


def table_value(p):
    """the value of the table that the packing was compared with; the key in the file names the day of that copy"""
    return p[max(k for k in p if k.startswith("table_"))]


def check(path):
    try:
        p = json.loads(path.read_text())
        need(path.stem == f"{p['m']}-{p['n']}-{p['N']}", "the file name does not match its content")
        d = smallest_squared_distance(p["m"], p["n"], p["N"], [v.split(",") for v in p["vectors"]])
        need(abs(d - Decimal(p["squared_distance"])) < Decimal("1e-11"), f"stated {p['squared_distance']}, computed {d}")
        gain = SMALL_GAIN if path.parent == SMALL else GAIN
        need(d > Decimal(table_value(p)) + gain, f"{d} does not beat the table by more than {gain}")
        return None
    except (ValueError, ArithmeticError, KeyError) as error:
        return f"FAILED {path.stem}: {error}"


def live_table():
    """{(m, n, N): (squared distance as printed, marked as meeting the bound)} from the page as it is right now."""
    request = urllib.request.Request(TABLE, headers={"User-Agent": "Mozilla/5.0 (table check)"})
    page = urllib.request.urlopen(request, timeout=60).read().decode("utf-8", "replace")
    table = {}
    for row in re.split(r"<tr[^>]*>", page)[1:]:
        cells = [" ".join(html.unescape(re.sub(r"<[^>]+>", " ", c)).split()) for c in re.findall(r"<td[^>]*>(.*?)</td>", row, re.S)]
        if len(cells) > 3:
            m = cells[0].lstrip("*\u2217").strip()
            star = m != cells[0]
            if all(c.isdigit() for c in [m] + cells[1:3]) and re.fullmatch(r"\d+\.\d+", cells[3]):
                table[int(m), int(cells[1]), int(cells[2])] = cells[3], star
    need(len(table) > 3000, "the page of the table has changed, cannot read it")
    return table


def compare_with_live_table(files):
    table, stands, copied = live_table(), 0, 0
    for path in files:
        p = json.loads(path.read_text())
        now, _ = table.get((p["m"], p["n"], p["N"]), (None, None))
        copied += now == table_value(p)
        stands += now is not None and Decimal(p["squared_distance"]) > Decimal(now) + (SMALL_GAIN if path.parent == SMALL else GAIN)
    closed = sum(star for _, star in table.values())
    print(f"{len(table)} rows in the table now, {closed} of them meet the bound; {copied} of our {len(files)} rows still have the value we copied; {stands} of our packings are still better")


def main(args):
    files = sorted(POINTS.glob("*.json")) + sorted(SMALL.glob("*.json"))
    compare = args == ["--live"]
    args = [] if compare else args
    if args[:1] == ["--txt"] and len(args) == 2:
        out = Path(args[1])
        out.mkdir(parents=True, exist_ok=True)
        for path in sorted(files, key=lambda f: Decimal(json.loads(f.read_text())["squared_distance"])):  # the best of a row last
            (out / f"{path.stem}.txt").write_text("\n".join(json.loads(path.read_text())["vectors"]) + "\n")
        print(f"wrote {len({f.stem for f in files})} files to {out}")
        return 0
    chosen = [f for f in files if f.stem in args] if args else files
    with ProcessPoolExecutor(int(os.environ.get("WORKERS", 0)) or None) as pool:
        failures = [r for r in pool.map(check, chosen, chunksize=8) if r]
    if args:
        missing = set(args) - {f.stem for f in chosen}
        if missing:
            failures.append(f"FAILED: no file for {', '.join(sorted(missing))}")
    else:
        for folder, expected in ((POINTS, ROWS), (SMALL, SMALL_ROWS)):
            found = sum(f.parent == folder for f in files)
            if found != expected:
                failures.append(f"FAILED: expected {expected} packings in {folder.name}/, found {found}")
    print("\n".join(failures + [f"checked {len(chosen)} packings, {len(failures)} problems"]))
    if compare and not failures:
        compare_with_live_table(files)
    return 1 if failures or not chosen else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
