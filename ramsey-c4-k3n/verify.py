#!/usr/bin/env python3
"""One-command check of the results on R(C4, K_{3,n}), R(C4, K_{4,n}) and R(C4, K_{m,n}).

  python3 verify.py             the graphs in points/ and the polarity graphs, a clean Lean build, statements, axioms
  python3 verify.py points      only the graphs: no Lean, a few seconds
  python3 verify.py kernels     everything, then two more kernels: nanoda and leanchecker --fresh (about 10 minutes more)

Needs Python 3.8+ and, for the Lean part, elan (https://github.com/leanprover/elan), Lean's version manager.  The first
run downloads Lean 4.36.0 and the prebuilt Mathlib v4.36.0 (about 8 GB on disk).  Last line on success: ALL CHECKS PASSED.
"""
import glob, itertools, json, os, re, shutil, subprocess, sys

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "lean")
TOOLCHAIN = "+leanprover/lean4:v4.36.0"
FORBIDDEN = r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|csimp|opaque|skipKernelTC)\b"
AXIOMS = "[propext, Classical.choice, Quot.sound]"
STATEMENTS = """
set_option pp.funBinderTypes true

-- definitions
#print graphRamsey
#print Arrows
#print ramseyC4K3
#print IsRegularGirth5
#print RegularGirth5
#print IsMoore
#print MooreExists
#check @arrows_iff_simpleGraph
#check @ramseyC4K3_eq_graphRamsey

-- Theorem A, Corollary 1, the second bound in (1)
#check @simpleGraph_good_iff_regular
#check @graphRamsey_eq_HM_iff
#check @arrows_of_parity
#check @arrows_HM

-- Theorem B, Corollary 2
#check @not_arrows_lower
#check @graphRamsey_C4_K3
#check @graphRamsey_C4_K3_even
#check @arrows_iff_le
#check @ramsey_C4_K3

-- Theorem C, Corollary 3
#check @good_iff_moore_minus_vertex
#check @simpleGraph_iff_moore
#check @MooreExists.degree
#check @mooreExists_iff_degree
#check @graphRamsey_C4_K3_le_sq
#check @graphRamsey_C4_K3_31
#check @graphRamsey_C4_K3_3081
#check @ramsey_le_of_no_moore
/-- the last case of Corollary 3 -/
theorem at_most_3249 (h : ¬ MooreExists 57) :
    graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) ≤ 3249 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_le_of_no_moore 56 (by omega) h
#check @at_most_3249
#print axioms at_most_3249

-- Corollary 4 and the known values in Remark (i)
#check @graphRamsey_C4_K3_13
#check @graphRamsey_C4_K3_24
#check @graphRamsey_C4_K3_32
#check @ramsey_3
#check @ramsey_9

-- Theorem D
#print Forces
#check @graphRamsey_C4_K4_all
#check @harborth_mengersen_equality_all
#check @forces_C4_K4_all
#check @graphRamsey_C4_K4_4
#check @graphRamsey_C4_K4
#check @harborth_mengersen_equality
#check @forces_C4_K4
#check @not_forces_C4_Kmn
#check @graphRamsey_C4_K4_8
#check @graphRamsey_C4_K4_14
#check @graphRamsey_C4_K4_32

-- Theorem E
#check @forces_C4_K4_low
#check @forces_C4_K4_high
#check @graphRamsey_C4_K4_27
#check @ramsey_C4_Kmn_upper
#check @ramsey_C4_Kmn_lower
#check @forces_C4_Kmn_large
#check @forces_H_even
#check @graphRamsey_H_even
#check @forces_H_odd
#check @graphRamsey_H_odd
#check @forces_I_large
#check @ramsey_I_upper
#check @ramsey_I_upper_nu
#check @ramsey_I_lower
#check @ramsey_books_upper
#check @graphRamsey_C4_Kmn
#check @graphRamsey_C4_Kmn_explicit
#check @forces_C4_Kmn
"""
THEOREMS = """
ramsey_C4_K3
ramsey_C4_K3_all
arrows_iff_le
arrows_HM
good_iff_regular
not_arrows_iff_regular
ramsey_eq_HM_iff
arrows_of_parity
arrows_upper
not_arrows_lower
not_arrows_iff_moore
good_iff_moore_minus_vertex
MooreExists.degree
mooreExists_iff_degree
not_arrows_iff
ramsey_le_of_no_moore
ramsey_le_sq
ramsey_eq_iff
ramsey_dichotomy
arrows_iff_simpleGraph
ramseyC4K3_eq_graphRamsey
graphRamsey_C4_K3
graphRamsey_C4_K3_even
simpleGraph_good_iff_regular
graphRamsey_eq_HM_iff
simpleGraph_iff_moore
graphRamsey_C4_K3_le_sq
graphRamsey_C4_K3_3081
graphRamsey_C4_K3_4
graphRamsey_C4_K3_16
graphRamsey_C4_K3_36
graphRamsey_C4_K3_64
graphRamsey_C4_K3_24
graphRamsey_C4_K3_31
graphRamsey_C4_K3_32
ramsey_3
ramsey_9
ramsey_7
ramsey_13
graphRamsey_C4_K3_7
graphRamsey_C4_K3_13
graphRamsey_C4_K4
harborth_mengersen_equality
forces_C4_K4
not_forces_C4_Kmn
graphRamsey_C4_K4_8
graphRamsey_C4_K4_14
graphRamsey_C4_K4_32
graphRamsey_C4_K4_44
graphRamsey_C4_K4_58
graphRamsey_C4_K4_all
harborth_mengersen_equality_all
forces_C4_K4_all
graphRamsey_C4_K4_4
forces_C4_K4_low
forces_C4_K4_high
graphRamsey_C4_K4_27
ramsey_C4_Kmn_upper
ramsey_C4_Kmn_lower
forces_C4_Kmn_large
forces_H_even
graphRamsey_H_even
forces_H_odd
graphRamsey_H_odd
forces_I_large
ramsey_I_upper
ramsey_I_upper_nu
ramsey_I_lower
ramsey_books_upper
graphRamsey_C4_Kmn
graphRamsey_C4_Kmn_explicit
forces_C4_Kmn
""".split()


def fail(why):
    sys.exit("FAILED: " + why)


def step(title):
    print("\n== " + title, flush=True)


def popcount(x):
    return bin(x).count("1")


# ---------------------------------------------------------------- graphs

def measure(N, nb, m):
    """Largest number of common neighbours of 2 vertices, and of common non-neighbours of m vertices outside them."""
    common = max(popcount(nb[a] & nb[b]) for a, b in itertools.combinations(range(N), 2))
    closed = [nb[a] | 1 << a for a in range(N)]
    least = N
    for T in itertools.combinations(range(N), m - 1):
        cover = 0
        for i in T:
            cover |= closed[i]
        for j in range(T[-1] + 1, N):
            k = popcount(cover | closed[j])
            if k < least:
                least = k
    return common, N - least


def check_points():
    """Every graph in points/: no two vertices with two common neighbours (no C4), and every m vertices have at most
    n-1 common non-neighbours (no K_{m,n} in the complement).  Hence R(C4, K_{m,n}) > N."""
    files = sorted(glob.glob(os.path.join(HERE, "points", "*.json")))
    if not files:
        fail("points/ is empty")
    for path in files:
        g = json.load(open(path))
        N, m, n = g["N"], g["m"], g["n"]
        if os.path.basename(path) != "K%d_%d-gt-%d.json" % (m, n, N) or g["claim"].split(" (")[0] != "R(C4,K_{%d,%d}) > %d" % (m, n, N):
            fail("the name, the claim and the numbers of %s do not agree" % path)
        nb = [0] * N
        for a, b in g["edges"]:
            if not (0 <= a < N and 0 <= b < N and a != b and not nb[a] >> b & 1):
                fail("bad edge %s in %s" % ((a, b), path))
            nb[a] |= 1 << b
            nb[b] |= 1 << a
        common, non = measure(N, nb, m)
        if common > 1 or non > n - 1:
            fail(path)
        print("R(C4,K_{%d,%d}) > %d: %3d edges, common neighbours of a pair <= %d, common non-neighbours of %d vertices <= %d = n-%d"
              % (m, n, N, len(g["edges"]), common, m, non, n - non))
    print("%d graphs checked" % len(files))


def field(q):
    """Elements 0..q-1 as coefficient vectors base p (q = p, p^2 or p^3); the addition and multiplication tables."""
    p = next(d for d in range(2, q + 1) if q % d == 0)
    k = next(k for k in range(1, 10) if p ** k >= q)
    assert p ** k == q and k <= 3
    dec = lambda a: [a // p ** i % p for i in range(k)]
    enc = lambda v: sum(x % p * p ** i for i, x in enumerate(v))
    for low in itertools.product(range(p), repeat=k):  # x^k + low, irreducible if it has no root (k <= 3)
        if k == 1 or all((x ** k + sum(c * x ** i for i, c in enumerate(low))) % p for x in range(p)):
            break
    add = [[enc([x + y for x, y in zip(dec(a), dec(b))]) for b in range(q)] for a in range(q)]
    mul = [[0] * q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            v = [0] * (2 * k - 1)
            for i, x in enumerate(dec(a)):
                for j, y in enumerate(dec(b)):
                    v[i + j] += x * y
            for d in range(2 * k - 2, k - 1, -1):
                for i in range(k):
                    v[d - k + i] -= v[d] * low[i]
            mul[a][b] = enc(v[:k])
    assert all(sorted(mul[a]) == list(range(q)) for a in range(1, q))  # a field: every row is a permutation
    return add, mul


def polarity(q):
    """The graph of Theorem B: points of PG(2,q), different orthogonal points joined, minus (0,0,1), (1,t,0), (-t,1,0),
    where 1+t^2 is a non-square if q is odd and t = 0 if q is even."""
    add, mul = field(q)
    neg = [next(b for b in range(q) if add[a][b] == 0) for a in range(q)]
    inv = [None] + [next(b for b in range(q) if mul[a][b] == 1) for a in range(1, q)]
    squares = {mul[a][a] for a in range(q)}
    t = next(t for t in range(q) if add[1][mul[t][t]] not in squares) if q % 2 else 0

    def norm(v):
        lead = next(x for x in v if x)
        return tuple(mul[inv[lead]][x] for x in v)

    def dot(v, w):
        s = 0
        for x, y in zip(v, w):
            s = add[s][mul[x][y]]
        return s

    pts = [(1, a, b) for a in range(q) for b in range(q)] + [(0, 1, a) for a in range(q)] + [(0, 0, 1)]
    triangle = {norm((0, 0, 1)), norm((1, t, 0)), norm((neg[t], 1, 0))}
    V = [v for v in pts if v not in triangle]
    nb = [sum(1 << j for j, w in enumerate(V) if w != v and dot(v, w) == 0) for v in V]
    common, non = measure(len(V), nb, 3)
    if len(V) != q * q + q - 2 or common > 1 or non != (q - 1) ** 2 - 1:
        fail("polarity graph for q = %d" % q)
    print("q=%2d: %3d vertices, common neighbours of a pair <= %d, common non-neighbours of a triple <= %d = (q-1)^2-1, so R(C4,K_{3,%d}) >= %d"
          % (q, len(V), common, non, (q - 1) ** 2, q * q + q - 1), flush=True)
    if q <= 8:  # all points, sets of four vertices: the lower bound in Theorem D
        nb = [sum(1 << j for j, w in enumerate(pts) if w != v and dot(v, w) == 0) for v in pts]
        common, non = measure(len(pts), nb, 4)
        if len(pts) != q * q + q + 1 or common > 1 or non != q * q - 3 * q + 3:
            fail("full polarity graph for q = %d" % q)
        print("      %3d vertices, common neighbours of a pair <= %d, common non-neighbours of four vertices <= %d = q^2-3q+3, so R(C4,K_{4,%d}) >= %d"
              % (len(pts), common, non, q * q - 3 * q + 4, q * q + q + 2), flush=True)


# ---------------------------------------------------------------- Lean

def run(args, **kw):
    return subprocess.run(args, cwd=LEAN, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8", errors="replace", **kw)


def lean(kernels):
    if not shutil.which("lake"):
        fail("lake not found: install elan first, or run  python3 verify.py points")
    step("Lean sources contain no escape hatch")
    for path in sorted(glob.glob(os.path.join(LEAN, "*.lean"))):
        for i, line in enumerate(open(path, encoding="utf-8"), 1):
            if re.search(FORBIDDEN, line):
                fail("%s:%d: %s" % (path, i, line.strip()))
    print("no sorry, admit, native_decide, axiom, unsafe, implemented_by, extern, csimp, opaque, skipKernelTC")

    step("clean build with Lean 4.36.0 and Mathlib v4.36.0")
    if not os.path.exists(os.path.join(LEAN, ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean")):
        print("downloading Mathlib (several minutes)", flush=True)
        for args in (["lake", TOOLCHAIN, "update"], ["lake", TOOLCHAIN, "exe", "cache", "get"]):
            r = run(args)
            if r.returncode:
                fail(" ".join(args) + "\n" + r.stdout[-3000:])
    shutil.rmtree(os.path.join(LEAN, ".lake/build"), ignore_errors=True)
    r = run(["lake", TOOLCHAIN, "build"])
    if r.returncode:
        fail("lake build\n" + r.stdout[-5000:])
    for l in r.stdout.splitlines():
        if ("warning" in l and "module system" not in l) or "Build completed" in l:
            print(l)

    step("statements and axioms")
    text = "import RamseyC4K3\n" + STATEMENTS + "\n" + "".join("#print axioms %s\n" % t for t in THEOREMS)
    r = run(["lake", TOOLCHAIN, "env", "lean", "--stdin"], input=text)
    print(r.stdout)
    if r.returncode or "error" in r.stdout:
        fail("statements")
    for t in THEOREMS:
        if "'%s' depends on axioms: %s\n" % (t, AXIOMS) not in r.stdout:
            fail("unexpected axioms for " + t)
    print("%d theorems, only the axioms propext, Classical.choice, Quot.sound" % len(THEOREMS))
    if not kernels:
        return

    bin_dir = os.path.join(run(["lean", TOOLCHAIN, "--print-prefix"]).stdout.strip().splitlines()[-1], "bin")
    out = os.path.join(LEAN, ".lake", "export")
    os.makedirs(out, exist_ok=True)
    step("nanoda, an independent kernel in Rust, on the exported proofs")
    with open(os.path.join(out, "main.export"), "w") as f:
        r = subprocess.run(["lake", TOOLCHAIN, "env", os.path.join(bin_dir, "leanexport"), "RamseyC4K3", "--"] + THEOREMS,
                           cwd=LEAN, stdout=f, stderr=subprocess.PIPE, encoding="utf-8")
    if r.returncode:
        fail("leanexport\n" + r.stderr[-2000:])
    json.dump({"export_file_path": os.path.join(out, "main.export"), "use_stdin": False,
               "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": True,
               "nat_extension": True, "string_extension": True, "pp_declars": ["graphRamsey_C4_K3", "harborth_mengersen_equality_all", "graphRamsey_C4_Kmn"],
               "pp_to_stdout": True, "print_success_message": True}, open(os.path.join(out, "nanoda.json"), "w"))
    r = run([os.path.join(bin_dir, "nanoda_bin"), os.path.join(out, "nanoda.json")])
    print(r.stdout.strip()[-1500:])
    if r.returncode or not re.search(r"Checked \d+ declarations with no errors", r.stdout):
        fail("nanoda")
    step("leanchecker --fresh: the Lean kernel replays the whole import closure, Mathlib included (about 10 minutes)")
    r = run(["lake", TOOLCHAIN, "env", os.path.join(bin_dir, "leanchecker"), "--fresh", "RamseyC4K3"])
    print(r.stdout.strip()[-2000:])
    if r.returncode:
        fail("leanchecker")
    print("leanchecker --fresh RamseyC4K3: exit code 0")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    if mode not in ("all", "points", "kernels"):
        sys.exit(__doc__)
    step("graphs in points/, by brute force from the definition")
    check_points()
    step("graphs of Theorem B and of the lower bound in Theorem D for small q")
    for q in (3, 4, 5, 7, 8, 9, 11):
        polarity(q)
    if mode != "points":
        lean(mode == "kernels")
    print("\nALL CHECKS PASSED" + (" (graphs only)" if mode == "points" else ""))
