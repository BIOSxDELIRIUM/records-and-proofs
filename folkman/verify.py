#!/usr/bin/env python3
"""Exact check, standard library only, of the theorems K_{R-3k} + C_5 + ... + C_5 -> (a,b) with k pentagons, R = R(a,b).

A colouring of the edges is good if it has no red K_a and no blue K_b. By Lemma 1 of the README every vertex v of K_{R-3k} sends
one colour to all of some pentagon. Put v into one class (pentagon, colour) of this kind; a vertex that fits several classes goes
into any one of them, and classes may be empty. For every choice of the class sizes, up to exchanging the pentagons (and the colours
if a = b), this program writes the conditions for a good colouring from the definition, adds the normalisation of the README
(rows in lexicographic order, pentagons rotated), and checks a step-by-step refutation (LRAT, written by the SAT solver CaDiCaL)
from proofs/. Nothing in proofs/ is trusted: every step is recomputed here.

Controls. K_{R-3k-1} + C_5 + ... + C_5 does have a good colouring; the stored one is checked from the definition. Random colourings
of the edges between K_{R-3k} and the pentagons are normalised as the README says and must satisfy the clauses of the
normalisation. A refutation with one step left out must be refused.

    python3 folkman/verify.py                      the theorems whose refutations are in proofs/, and the colourings
    python3 folkman/verify.py 3 5 2                one theorem: a b k
    python3 folkman/verify.py --run 3 5 3          find the refutations with CaDiCaL (1.7 or newer) and check every step, nothing is stored
    python3 folkman/verify.py --write 3 5 2        write proofs/ again
"""
import itertools, json, lzma, os, random, subprocess, sys, tempfile, time

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')

HERE = os.path.dirname(os.path.abspath(__file__))
R = {(3, 5): 14, (4, 4): 18}                                   # Greenwood and Gleason 1955
CASES = [(3, 5, 2), (4, 4, 2), (3, 5, 3), (4, 4, 3)]


class Join:
    """K_m on 0..m-1, then k pentagons; vertices of different parts are adjacent. Variable i > 0: edge number i is red."""
    def __init__(s, a, b, m, k):
        s.a, s.b, s.m, s.k, s.n = a, b, m, k, m + 5 * k
        s.part = lambda v: -1 if v < m else (v - m) // 5
        s.adj = lambda u, w: s.part(u) != s.part(w) or s.part(u) == -1 or (u - w) % 5 in (1, 4)
        s.E = [(u, w) for u, w in itertools.combinations(range(s.n), 2) if s.adj(u, w)]
        s.ix = {e: i + 1 for i, e in enumerate(s.E)}
        s.C = [list(range(m + 5 * i, m + 5 * i + 5)) for i in range(k)]

    def cliques(s, q):
        r = [(v,) for v in range(s.n)]
        for _ in range(q - 1):
            r = [c + (w,) for c in r for w in range(c[-1] + 1, s.n) if all(s.adj(x, w) for x in c)]
        return r

    def good(s):
        """No red K_a: some edge is blue. No blue K_b: some edge is red."""
        return [[-s.ix[e] for e in itertools.combinations(c, 2)] for c in s.cliques(s.a)] + \
               [[s.ix[e] for e in itertools.combinations(c, 2)] for c in s.cliques(s.b)]

    def sizes(s):
        """Class sizes (red to C_1, blue to C_1, red to C_2, ...), one representative up to the symmetries."""
        def split(left, slots):
            if slots == 1:
                yield (left,)
                return
            for i in range(left + 1):
                for t in split(left - i, slots - 1):
                    yield (i,) + t
        out = set()
        for t in split(s.m, 2 * s.k):
            pairs = [t[i:i + 2] for i in range(0, 2 * s.k, 2)]
            o = [sum(sorted(pairs, reverse=True), ())]
            if s.a == s.b:
                o.append(sum(sorted((p[::-1] for p in pairs), reverse=True), ()))
            out.add(max(o))
        return sorted(out, reverse=True)

    def normal(s, t):
        """The clauses of the classes and of the normalisation."""
        F, v, turned = [], 0, set()
        for j, c in enumerate(t):
            own, red = j // 2, j % 2 == 0
            nxt = (own + 1) % s.k                                       # the first pentagon to compare
            cols = [x for q in range(1, s.k) for x in s.C[(own + q) % s.k]][:7]
            for x in range(v, v + c):
                F += [[s.ix[x, w] if red else -s.ix[x, w]] for w in s.C[own]]
                if x > v:                                               # row of x-1 <= row of x, red > blue
                    X, Y = [s.ix[x - 1, w] for w in cols], [s.ix[x, w] for w in cols]
                    for i in range(len(cols)):
                        for p in itertools.product((1, -1), repeat=i):
                            F.append([y for q in range(i) for y in (-p[q] * X[q], -p[q] * Y[q])] + [-X[i], Y[i]])
            if c and nxt not in turned:                                 # pentagon nxt is turned so that the last row is greatest
                turned.add(nxt)
                for bits in itertools.product((0, 1), repeat=5):
                    if bits != max(tuple(bits[(d * i + r) % 5] for i in range(5)) for r in range(5) for d in (1, -1)):
                        F.append([-s.ix[v + c - 1, w] if y else s.ix[v + c - 1, w] for w, y in zip(s.C[nxt], bits)])
            v += c
        return F


def normalise(g, t, rnd):
    """A random colouring with class sizes t, brought to normal form as in the README; returns the true literals."""
    rows = [[tuple((1 - j % 2,) * 5 if q == j // 2 else (rnd.randrange(2) for _ in range(5))) for q in range(g.k)] for j, c in enumerate(t) for _ in range(c)]
    turned, v = set(), 0
    for j, c in enumerate(t):
        nxt = (j // 2 + 1) % g.k
        if c and nxt not in turned:
            turned.add(nxt)
            _, r, d = max((tuple(rows[x][nxt][(d * i + r) % 5] for i in range(5)), r, d) for x in range(v, v + c) for r in range(5) for d in (1, -1))
            for x in rows:
                x[nxt] = tuple(x[nxt][(d * i + r) % 5] for i in range(5))
        v += c
    v = 0
    for j, c in enumerate(t):
        rows[v:v + c] = sorted(rows[v:v + c], key=lambda x: [x[(j // 2 + q) % g.k] for q in range(1, g.k)])
        v += c
    return {g.ix[x, w] * (1 if y else -1) for x, row in enumerate(rows) for q in range(g.k) for w, y in zip(g.C[q], row[q])}


def refuted(F, steps):
    """LRAT: each new clause must follow by unit propagation from the clauses named in its hints; the last one is empty.
    Returns the number of steps, or 0 if a step is wrong or the end is missing. A step without a clause forgets clauses."""
    db, count = {i + 1: c for i, c in enumerate(F)}, 0
    for num, clause, hints in steps:
        if clause is None:
            for h in hints:
                db.pop(h, None)
            continue
        true = {-x for x in clause}                                     # assume that the new clause is false
        done = False
        for h in hints:
            left = [x for x in db.get(h, (0, 0)) if -x not in true]
            if not left:
                done = True
                break
            if len(left) > 1 or left[0] == 0:
                return 0
            true.add(left[0])
        if not done or num in db:
            return 0
        db[num] = clause
        count += 1
        if not clause:
            return count
    return 0


def read(file):
    """The steps of a proof file of CaDiCaL."""
    with open(file) as f:
        for l in f:
            w = l.split()
            if w[1] == "d":
                yield int(w[0]), None, [int(x) for x in w[2:-1]]
            else:
                z = w.index("0", 1)
                yield int(w[0]), [int(x) for x in w[1:z]], [int(x) for x in w[z + 1:-1]]


def solve(F, nv, keep=True):
    """CaDiCaL on the clauses F. The red edges of a solution, or the steps that are needed, or (keep=False) the number of checked steps."""
    with tempfile.TemporaryDirectory() as d:
        with open(d + "/f", "w") as f:
            f.write("p cnf %d %d\n" % (nv, len(F)) + "".join(" ".join(map(str, c)) + " 0\n" for c in F))
        r = subprocess.run(["cadical", "-q", "--lrat", "--no-binary", d + "/f", d + "/p"], capture_output=True, text=True)
        if r.returncode == 10:
            return "SAT", {int(x) for l in r.stdout.splitlines() if l.startswith("v") for x in l.split()[1:] if int(x) > 0}
        assert r.returncode == 20, r.stdout + r.stderr
        if not keep:
            return "UNSAT", refuted(F, read(d + "/p"))
        steps = [s for s in read(d + "/p") if s[1] is not None]
    need, out = set(), []
    for s in reversed(steps):
        if not s[1] or s[0] in need:
            out.append(s)
            need.update(s[2])
    return "UNSAT", out[::-1]


def path(a, b, k):
    return os.path.join(HERE, "proofs", "K%d_%dC5-%d_%d.json.xz" % (R[a, b] - 3 * k, k, a, b))


def case(job):
    a, b, k, t, keep = job
    g = Join(a, b, R[a, b] - 3 * k, k)
    s, p = solve(g.good() + g.normal(t), len(g.E), keep)
    assert s == "UNSAT", t
    return t, p


def write(a, b, k):
    import multiprocessing
    g, m = Join(a, b, R[a, b] - 3 * k, k), R[a, b] - 3 * k
    os.makedirs(os.path.join(HERE, "proofs"), exist_ok=True)
    with multiprocessing.Pool() as pool, lzma.open(path(a, b, k), "wt", preset=9 | lzma.PRESET_EXTREME) as f:
        for t, p in pool.imap(case, [(a, b, k, t, True) for t in g.sizes()], 1):
            f.write(json.dumps([t, p], separators=(",", ":")) + "\n")
        f.write(json.dumps(control(a, b, k)) + "\n")


def control(a, b, k):
    """A colouring of the graph with one vertex less."""
    h = Join(a, b, R[a, b] - 3 * k - 1, k)
    s, red = solve(h.good(), len(h.E))
    assert s == "SAT"
    return [e for e in h.E if h.ix[e] in red]


def is_good(n, adj, red, a, b):
    """From the definition: red consists of edges, there is no red K_a and no blue K_b."""
    if not all(0 <= u < w < n and adj(u, w) for u, w in red):
        return False
    for q, colour in ((a, True), (b, False)):
        for c in itertools.combinations(range(n), q):
            es = list(itertools.combinations(c, 2))
            if all(adj(*e) for e in es) and all((e in red) == colour for e in es):
                return False
    return True


def colourings():
    """K_7 + Q and K_2 + 4 C_5 do not have the property for (3,5)."""
    for name, m, size, k, steps in (("K7_Q", 7, 13, 1, (2, 3, 4, 6, 7, 9, 10, 11)), ("K2_4C5", 2, 5, 4, (1, 4))):
        part = lambda v: -1 if v < m else (v - m) // size
        adj = lambda u, w: part(u) != part(w) or part(u) == -1 or (u - w) % size in steps
        with open(os.path.join(HERE, name + ".json")) as f:
            red = {tuple(e) for e in json.load(f)["red"]}
        if not is_good(m + size * k, adj, red, 3, 5):
            sys.exit("FAILED: the colouring in %s.json is not good" % name)
        print("%s.json: a colouring of the %d edges without a red K_3 and a blue K_5" % (name, sum(adj(u, w) for u, w in itertools.combinations(range(m + size * k), 2))), flush=True)


def check(a, b, k, run):
    t0, m = time.time(), R[a, b] - 3 * k
    g = Join(a, b, m, k)
    F, want, total, damaged, rnd = g.good(), g.sizes(), 0, 0, random.Random(1)
    for t in want:
        N = g.normal(t)
        for _ in range(20):
            true = normalise(g, t, rnd)
            if not all(any(x in true for x in c) for c in N):
                sys.exit("FAILED: a normalised colouring violates the normalisation")
    if run:
        import multiprocessing
        with multiprocessing.Pool() as pool:
            for i, (t, steps) in enumerate(pool.imap_unordered(case, [(a, b, k, t, False) for t in want], 1)):
                if not steps:
                    sys.exit("FAILED: no valid refutation for class sizes %s" % (t,))
                total += steps
                if i % 10 == 9:
                    print("  %d of %d choices refuted, %d steps checked, %.0f s" % (i + 1, len(want), total, time.time() - t0), flush=True)
        red = control(a, b, k)
    else:
        total, damaged, red = stored(a, b, k, g, F, want)
    print("K_%d + %d C5 -> (%d,%d): %d vertices, largest clique %d, %d edges, %d cliques to avoid; %d choices of class sizes, all refuted, %d steps checked%s, %.0f s"
          % (m, k, a, b, g.n, m + 2 * k, len(g.E), len(F), len(want), total, ", %d damaged refutations refused" % damaged if damaged else "", time.time() - t0), flush=True)
    h = Join(a, b, m - 1, k)
    if not is_good(h.n, h.adj, {tuple(e) for e in red}, a, b):
        sys.exit("FAILED: the control colouring is not good")
    print("  control: K_%d + %d C5 has a good colouring" % (m - 1, k), flush=True)


def stored(a, b, k, g, F, want):
    total = damaged = 0
    with lzma.open(path(a, b, k), "rt") as f:
        for t in want:
            u, p = json.loads(f.readline())
            G = F + g.normal(t)
            if tuple(u) != t or not refuted(G, p):
                sys.exit("FAILED: no valid refutation for class sizes %s" % (t,))
            total += len(p)
            if len(p) > 1:
                damaged += 1
                if refuted(G, p[:len(p) // 2] + p[len(p) // 2 + 1:]):
                    sys.exit("FAILED: a refutation with a missing step was accepted")
        return total, damaged, json.loads(f.readline())


if __name__ == "__main__":
    arg = [int(x) for x in sys.argv[1:] if x.isdigit()]
    todo = [tuple(arg)] if arg else CASES
    for c in todo:
        if "--write" not in sys.argv and "--run" not in sys.argv and not os.path.exists(path(*c)):
            print("K_%d + %d C5 -> (%d,%d): not checked now, the refutations are too large for this repository; run verify.py --run %d %d %d"
                  % (R[c[:2]] - 3 * c[2], c[2], c[0], c[1], *c), flush=True)
            continue
        if "--write" in sys.argv:
            write(*c)
        check(*c, "--run" in sys.argv)
    if not arg:
        colourings()
    print("NO CHECK FAILED")
