#!/usr/bin/env python3
"""Check, standard library only, the counterexamples to Ziolo's conjecture on TT_n-maximal digraphs.

A digraph here has no loops and at most one arc from u to v; the arcs u->v and v->u may both be present. It contains TT_n if
some n vertices can be ordered so that every arc from an earlier to a later one is present. It is TT_n-maximal if it does not
contain TT_n and every new arc creates one. sat(m, n) is the least number of arcs of a TT_n-maximal digraph on m vertices.
Ziolo (2000) conjectured sat(m, n) = (2m - n)(n - 2) for 3 <= n <= m.

What this program checks.
1. The digraphs of Table 1 are TT_n-maximal, from the definition. For Theorem 1: the conditions (F), (S) and the condition of
   Lemma E for D_n, n = 5..10, and that D_n with 0, 1, 2 copies of the vertex 6 is TT_n-maximal with (2m-n)(n-2) - 1 arcs,
   tested by Lemma B (spans_tt) and, for n = 5 and the first case of n = 6, also by the search over orderings.
2. The families of Theorem 2: a core C with k outer vertices that have the same in- and out-neighbours in C and no arcs among
   themselves. By the lemma of the README the digraph with k >= 2 outer vertices is TT_n-maximal if and only if the ones with
   one and two outer vertices are; the program checks one, two and three.
3. Lower bounds: sat(m, n) > K for (m, n, K) = (6, 4, 14), and with --run also (7, 4, 18), (8, 4, 21), (7, 5, 25).
   The conditions "TT_n-maximal, at most K arcs, and the smallest of its relabelings" are written here as clauses, from the
   definition, and a step-by-step refutation (LRAT, found by the SAT solver CaDiCaL) is checked step by step. The refutation
   for the first one, and those of the calibration, are in points/; nothing there is trusted. With --run the program calls CaDiCaL (1.7 or newer) and checks
   every step of its refutation at once.
Controls: the digraphs of Table 1, relabeled to their smallest form, satisfy the clauses with K = their number of arcs, and a
refutation with one step left out is refused.

    python3 tt-maximal-digraphs/verify.py           under a minute
    python3 tt-maximal-digraphs/verify.py --run     also (7, 4, 18), (8, 4, 21) and (7, 5, 25), needs CaDiCaL, a few minutes
"""
import itertools, json, os, subprocess, sys, tempfile, time

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')

HERE = os.path.dirname(os.path.abspath(__file__))


def conj(m, n):
    return (2 * m - n) * (n - 2)


def has_tt(m, A, n):
    """An ordered n-tuple of vertices with all forward arcs in A, or None."""
    for S in itertools.combinations(range(m), n):
        for o in itertools.permutations(S):
            if all((o[i], o[j]) in A for i in range(n) for j in range(i + 1, n)):
                return o
    return None


def maximal(m, n, arcs):
    """None if the digraph is TT_n-maximal, otherwise the reason."""
    A = set(arcs)
    if len(A) != len(arcs) or not all(u != v and 0 <= u < m and 0 <= v < m for u, v in A):
        return "not a digraph on %d vertices" % m
    t = has_tt(m, A, n)
    if t:
        return "contains TT_%d on %s" % (n, t)
    for u in range(m):
        for v in range(m):
            if u != v and (u, v) not in A and not has_tt(m, A | {(u, v)}, n):
                return "the arc %s can be added" % ((u, v),)
    return None


def spans_tt(S, A):
    """Lemma B, used for any digraph: S spans TT_|S| iff all pairs in S are joined and the one-way arcs inside S have no cycle."""
    S = list(S)
    if any((a, b) not in A and (b, a) not in A for a, b in itertools.combinations(S, 2)):
        return False
    return acyclic(S, {(a, b) for a in S for b in S if a != b and (a, b) in A and (b, a) not in A})


def acyclic(vertices, R):
    """True if the arcs of R inside the given vertices have no directed cycle (remove sources until none is left)."""
    left = set(vertices)
    E = {(a, b) for a, b in R if a in left and b in left}
    while left:
        src = {x for x in left if not any(b == x for _, b in E)}
        if not src:
            return False
        left -= src
        E = {(a, b) for a, b in E if a in left and b in left}
    return True


def maximal_fast(m, n, arcs):
    """The same test as maximal(), with spans_tt() in place of the search over orderings."""
    A = set(arcs)
    for S in itertools.combinations(range(m), n):
        if spans_tt(S, A):
            return "contains TT_%d on %s" % (n, S)
    for u in range(m):
        for v in range(m):
            if u != v and (u, v) not in A:
                B, rest = A | {(u, v)}, [w for w in range(m) if w not in (u, v)]
                if not any(spans_tt(T + (u, v), B) for T in itertools.combinations(rest, n - 2)):
                    return "the arc %s can be added" % ((u, v),)
    return None


# Theorem 1: D_5 is semicomplete on 0..6 with these one-way arcs; all other pairs are joined in both directions.
D5_ONE_WAY = [(0, 3), (0, 5), (1, 0), (1, 2), (2, 0), (2, 4), (2, 6), (3, 2), (3, 4), (4, 5), (4, 6), (5, 1), (5, 6), (6, 0), (6, 1), (6, 3)]
Z = 6                                                                       # the vertex that is copied
B3 = (0, 1, 3)                                                              # three vertices other than Z that meet all cycles


def semicomplete(N, R):
    return {(u, v) for u in range(N) for v in range(N) if u != v and (v, u) not in R}


def chain(n):
    """One-way arcs of D_n: those of D_5 with 0->3 replaced by the path 0 -> 7 -> 8 -> ... -> n+1 -> 3."""
    path = [0] + list(range(7, n + 2)) + [3]
    return n + 2, (set(D5_ONE_WAY) - {(0, 3)}) | set(zip(path, path[1:]))


def copies(N, A, z, k):
    """A together with k-1 copies N, ..., N+k-2 of the vertex z; no arcs among z and its copies."""
    B = set(A)
    for t in range(N, N + k - 1):
        B |= {(a, t) for a, b in A if b == z} | {(t, b) for a, b in A if a == z}
    return B


def conditions(N, R):
    """(F), (S) of Lemma C and the condition of Lemma E, checked on the one-way arcs R; None if all hold."""
    V = range(N)
    for a, b in itertools.combinations(V, 2):
        if acyclic([v for v in V if v not in (a, b)], R):
            return "(F) fails: %s meets all cycles" % ((a, b),)
    for u, v in R:
        if not any(acyclic([x for x in V if x not in (a, b)], R - {(u, v)}) for a, b in itertools.combinations([x for x in V if x not in (u, v)], 2)):
            return "(S) fails for %s" % ((u, v),)
    if Z in B3 or not acyclic([v for v in V if v not in B3], R):
        return "%s does not meet all cycles" % (B3,)
    return None


# Table 1: TT_n-maximal digraphs with fewer arcs than (2m - n)(n - 2). The first four have the least possible number.
TABLE = [
    (6, 4, [(0, 2), (0, 4), (1, 0), (1, 5), (2, 1), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), (4, 1), (4, 3), (5, 0), (5, 3), (5, 4)]),
]

# Theorem 2: (n, size of the core, arcs of the core, in-neighbours P and out-neighbours Q of every outer vertex).
FAMILIES = [
    (4, 5, [(0, 1), (0, 2), (1, 2), (1, 4), (2, 3), (2, 4), (3, 0), (3, 1), (3, 4), (4, 0), (4, 3)], [0, 4], [2, 3]),
    (4, 7, [(0, 1), (0, 2), (0, 5), (1, 3), (1, 5), (2, 1), (2, 3), (2, 4), (3, 0), (3, 5), (3, 6), (4, 3), (4, 6), (5, 2),
            (5, 4), (5, 6), (6, 0), (6, 2)], [2, 6], [0, 3]),
    (5, 6, [(0, 3), (0, 4), (0, 5), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (2, 4), (2, 5), (3, 1), (3, 2), (3, 4), (3, 5),
            (4, 0), (4, 1), (4, 5), (5, 1), (5, 2), (5, 3)], [2, 4, 5], [0, 1, 3]),
]


def family(c, core, P, Q, k):
    A = list(core)
    for x in range(c, c + k):
        A += [(p, x) for p in P] + [(x, q) for q in Q]
    return A


def clauses(m, n, K):
    """TT_n-maximal digraphs on m vertices with at most K arcs whose 0/1 vector is not larger than that of the digraph with
    two vertices exchanged. Variable i (1 <= i <= m(m-1)): the arc arcs[i-1], in the order (0,1), (0,2), ..., (m-1,m-2)."""
    V = range(m)
    arcs = [(u, v) for u in V for v in V if u != v]
    X = {a: i + 1 for i, a in enumerate(arcs)}
    F, top = [], [len(arcs)]

    def new():
        top[0] += 1
        return top[0]

    for o in itertools.permutations(V, n):                                 # no TT_n: some forward arc is missing
        F.append([-X[o[i], o[j]] for i in range(n) for j in range(i + 1, n)])
    for u, v in arcs:                                                       # the arc u->v is present, or it completes a TT_n
        alt = [X[u, v]]
        for rest in itertools.permutations([w for w in V if w not in (u, v)], n - 2):
            for i, j in itertools.combinations(range(n), 2):
                o = list(rest)
                o.insert(i, u)
                o.insert(j, v)
                y = new()                                                   # y: all forward arcs of o except u->v are present
                alt.append(y)
                F += [[-y, X[o[a], o[b]]] for a in range(n) for b in range(a + 1, n) if (a, b) != (i, j)]
        F.append(alt)
    s = [[new() for _ in range(K)] for _ in arcs]                           # s[i][j]: among the first i+1 arcs at least j+1 present
    for i in range(len(arcs)):
        x = i + 1
        F.append([-x, s[i][0]])
        if i:
            F += [[-s[i - 1][j], s[i][j]] for j in range(K)]
            F += [[-x, -s[i - 1][j - 1], s[i][j]] for j in range(1, K)]
            F.append([-x, -s[i - 1][K - 1]])
    for a, b in itertools.combinations(V, 2):                               # x <= (x with a and b exchanged), lexicographically
        p = lambda w: b if w == a else a if w == b else w
        e = None                                                            # e: all earlier positions agree
        for u, v in arcs:
            xi, yi = X[u, v], X[p(u), p(v)]
            if xi == yi:
                continue
            pre = [] if e is None else [-e]
            F.append(pre + [-xi, yi])
            e2 = new()
            F += [pre + [xi, yi, e2], pre + [-xi, -yi, e2]]
            e = e2
    return F, top[0], arcs


def smallest_form(m, arcs):
    """The relabeling of the digraph with the lexicographically smallest 0/1 vector."""
    order = [(u, v) for u in range(m) for v in range(m) if u != v]
    best = None
    for p in itertools.permutations(range(m)):
        B = {(p[u], p[v]) for u, v in arcs}
        vec = tuple(a in B for a in order)
        if best is None or vec < best[0]:
            best = (vec, B)
    return best[1]


def satisfies(m, n, K, arcs):
    """Extend the digraph to all variables as their comments say and test every clause."""
    F, top, order = clauses(m, n, K)
    A = set(arcs)
    val = {i + 1: order[i] in A for i in range(len(order))}
    V = range(m)
    X = {a: i + 1 for i, a in enumerate(order)}
    nxt = len(order) + 1
    for u, v in order:
        for rest in itertools.permutations([w for w in V if w not in (u, v)], n - 2):
            for i, j in itertools.combinations(range(n), 2):
                o = list(rest)
                o.insert(i, u)
                o.insert(j, v)
                val[nxt] = all(val[X[o[a], o[b]]] for a in range(n) for b in range(a + 1, n) if (a, b) != (i, j))
                nxt += 1
    count = 0
    for i in range(len(order)):
        count += val[i + 1]
        for j in range(K):
            val[nxt + i * K + j] = count >= j + 1
    nxt += len(order) * K
    for a, b in itertools.combinations(V, 2):
        p = lambda w: b if w == a else a if w == b else w
        equal = True
        for u, v in order:
            xi, yi = X[u, v], X[p(u), p(v)]
            if xi == yi:
                continue
            equal = equal and val[xi] == val[yi]
            val[nxt] = equal
            nxt += 1
    assert nxt == top + 1
    return all(any(val[abs(l)] == (l > 0) for l in c) for c in F)


def refuted(F, steps):
    """LRAT: each new clause must follow by unit propagation from the clauses named in its hints; the last one is empty.
    Returns the number of steps, or 0 if a step is wrong or the end is missing. A step without a clause forgets clauses."""
    db, count = {i + 1: c for i, c in enumerate(F)}, 0
    for num, clause, hints in steps:
        if clause is None:
            for h in hints:
                db.pop(h, None)
            continue
        true = {-x for x in clause}                                         # assume that the new clause is false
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


def read(lines):
    for l in lines:
        w = l.split()
        if w[1] == "d":
            yield int(w[0]), None, [int(x) for x in w[2:-1]]
        else:
            z = w.index("0", 1)
            yield int(w[0]), [int(x) for x in w[1:z]], [int(x) for x in w[z + 1:-1]]


def proof_path(m, n, K):
    return os.path.join(HERE, "points", "m%d_n%d_K%d.json" % (m, n, K))


def lower_bound(m, n, K, run):
    t0 = time.time()
    F, top, _ = clauses(m, n, K)
    if run:
        with tempfile.TemporaryDirectory() as d:
            with open(d + "/f", "w") as f:
                f.write("p cnf %d %d\n" % (top, len(F)) + "".join(" ".join(map(str, c)) + " 0\n" for c in F))
            r = subprocess.run(["cadical", "-q", "--lrat", "--no-binary", d + "/f", d + "/p"], capture_output=True, text=True)
            if r.returncode != 20:
                sys.exit("FAILED: CaDiCaL did not refute (%d,%d,%d): %s" % (m, n, K, r.stdout[:200]))
            with open(d + "/p") as f:
                steps = refuted(F, read(f))
    else:
        with open(proof_path(m, n, K)) as f:
            d = json.load(f)
        if (d["m"], d["n"], d["K"]) != (m, n, K):
            sys.exit("FAILED: %s is not the refutation for (%d,%d,%d)" % (proof_path(m, n, K), m, n, K))
        steps = [(a, c, h) for a, c, h in d["steps"]]
        if refuted(F, steps[:-2] + steps[-1:]):
            sys.exit("FAILED: a refutation with a step left out was accepted")
        steps = refuted(F, steps)
    if not steps:
        sys.exit("FAILED: no valid refutation for m=%d, n=%d, K=%d" % (m, n, K))
    print("sat(%d,%d) > %d: %d variables, %d clauses, %d steps checked, %.0f s" % (m, n, K, top, len(F), steps, time.time() - t0), flush=True)


# Calibration: the clauses reproduce the two theorems of Ziolo, sat(m, 3) = 2m - 3 and sat(n + 1, n) = n^2 - 4, and the
# value (2m - n)(n - 2) for m = n = 4 and 5. Each digraph here is TT_n-maximal with the stated number of arcs.
CALIBRATION = [
    (3, 3, [(0, 2), (1, 0), (2, 1)]),
    (4, 3, [(0, 2), (0, 3), (1, 0), (2, 1), (3, 1)]),
    (5, 3, [(0, 2), (0, 3), (0, 4), (1, 0), (2, 1), (3, 1), (4, 1)]),
    (6, 3, [(0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (2, 1), (3, 1), (4, 1), (5, 1)]),
    (4, 4, [(0, 2), (0, 3), (1, 0), (1, 3), (2, 0), (2, 1), (3, 1), (3, 2)]),
    (5, 4, [(0, 2), (0, 3), (0, 4), (1, 0), (1, 3), (1, 4), (2, 0), (2, 1), (3, 1), (3, 2), (4, 1), (4, 2)]),
    (5, 5, [(0, 2), (0, 3), (0, 4), (1, 0), (1, 3), (1, 4), (2, 0), (2, 1), (2, 4), (3, 0), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3)]),
    (6, 5, [(0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 4), (1, 5), (2, 1), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), (4, 0), (4, 2),
            (4, 3), (4, 5), (5, 0), (5, 1), (5, 3), (5, 4)]),
]


def main():
    run = "--run" in sys.argv
    t0 = time.time()
    for m, n, arcs in TABLE:
        why = maximal(m, n, arcs)
        if why:
            sys.exit("FAILED: Table 1, m=%d n=%d: %s" % (m, n, why))
        print("Table 1: m=%d n=%d, %d arcs, TT_%d-maximal; (2m-n)(n-2) = %d" % (m, n, len(arcs), n, conj(m, n)), flush=True)
    witness = {(m, n): arcs for m, n, arcs in TABLE}
    for n, c, core, P, Q in FAMILIES:
        for k in (1, 2, 3):
            A, m = family(c, core, P, Q, k), c + k
            why = maximal(m, n, A)
            if why:
                sys.exit("FAILED: family n=%d core %d, k=%d: %s" % (n, c, k, why))
            if (m, n) not in witness or len(A) < len(witness[m, n]):
                witness[m, n] = A
            print("Theorem 2: n=%d, core of %d vertices and %d arcs, k=%d outer vertices: m=%d, %d arcs, TT_%d-maximal; (2m-n)(n-2) = %d"
                  % (n, c, len(core), k, m, len(A), n, conj(m, n)), flush=True)
    D5 = semicomplete(7, set(D5_ONE_WAY))
    if D5 != set(family(*FAMILIES[2][1:], 1)):
        sys.exit("FAILED: D_5 is not the digraph F_1 of family C")
    for n in range(5, 11):
        N, R = chain(n)
        why = conditions(N, R)
        if why:
            sys.exit("FAILED: D_%d: %s" % (n, why))
        z_arcs = sum(Z in e for e in semicomplete(N, R))
        if len(R) != n + 11 or z_arcs != 2 * (n - 2):
            sys.exit("FAILED: D_%d has %d one-way arcs, vertex %d has %d arcs" % (n, len(R), Z, z_arcs))
        for k in (1, 2, 3):
            A, m = copies(N, semicomplete(N, R), Z, k), N + k - 1
            why = maximal_fast(m, n, A) or (n <= 5 or (n == 6 and k == 1)) and maximal(m, n, sorted(A))
            if why or len(A) != conj(m, n) - 1:
                sys.exit("FAILED: D_%d with %d copies: %s, %d arcs" % (n, k - 1, why, len(A)))
        print("Theorem 1: D_%d satisfies (F), (S) and Lemma E; with 0, 1, 2 copies of vertex %d: TT_%d-maximal on m = %d, %d, %d vertices, "
              "(2m-n)(n-2) - 1 arcs" % (n, Z, n, N, N + 1, N + 2), flush=True)
    for m, n, arcs in CALIBRATION:
        why = maximal(m, n, arcs)
        if why:
            sys.exit("FAILED: calibration digraph m=%d n=%d: %s" % (m, n, why))
        witness[m, n] = arcs
    jobs = [(m, n, len(a) - 1, "calibration") for m, n, a in CALIBRATION] + [(6, 4, 14, "new")]
    if run:
        jobs += [(7, 4, 18, "new"), (8, 4, 21, "new"), (7, 5, 25, "new")]
    for m, n, K, kind in jobs:
        A = witness[m, n]
        if len(A) != K + 1 or not satisfies(m, n, K + 1, sorted(smallest_form(m, A))):
            sys.exit("FAILED: control, the digraph with %d arcs does not satisfy the clauses for (%d,%d,%d)" % (len(A), m, n, K + 1))
        lower_bound(m, n, K, run and kind == "new")
        print("  so sat(%d,%d) = %d (%s); (2m-n)(n-2) = %d" % (m, n, K + 1, kind, conj(m, n)), flush=True)
    print("all checks passed, %.0f s" % (time.time() - t0))


if __name__ == "__main__":
    main()
