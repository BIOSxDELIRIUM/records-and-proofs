#!/usr/bin/env python3
"""Upper bounds R(C4,K_{m,n}) <= N for a few small m and n: exhaustive case lists, SAT solver, checked proofs.

  python3 verify.py                 all bounds of the README
  python3 verify.py 3 11 22         one bound: R(C4,K_{3,11}) <= 22

For every bound the program lists all possible neighbourhoods of a vertex of minimum degree in a graph on N vertices
without C4 and without K_{m,n} in its complement (README, "The cases").  Each neighbourhood becomes one CNF formula.
CaDiCaL shows that it is unsatisfiable and writes a DRAT proof, and drat-trim checks the proof.  As a test that the
formulas are not empty of meaning, the same program is run with N-1 in place of N: there it must find a graph, which is
then checked by brute force from the definition.
Needs Python 3.8+, git, make and a C++ compiler.  CaDiCaL and drat-trim are downloaded and compiled in ./tools."""
import concurrent.futures as cf
import hashlib
import itertools
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS, WORK = os.path.join(HERE, "tools"), os.path.join(HERE, "work")
CADICAL, DRAT = os.path.join(TOOLS, "cadical/build/cadical"), os.path.join(TOOLS, "drat-trim/drat-trim")
STOP = os.path.join(WORK, "stop")
BOUNDS = [(3, 11, 22), (3, 14, 26), (2, 22, 32), (3, 15, 27)]


def get_tools():
    os.makedirs(TOOLS, exist_ok=True)
    if not os.path.exists(CADICAL):
        subprocess.run(["git", "clone", "-q", "--depth", "1", "--branch", "rel-2.1.3", "https://github.com/arminbiere/cadical",
                        os.path.join(TOOLS, "cadical")], check=True)
        subprocess.run("./configure > /dev/null && make -j4 > /dev/null", shell=True, check=True, cwd=os.path.join(TOOLS, "cadical"))
    if not os.path.exists(DRAT):
        subprocess.run(["git", "clone", "-q", "--depth", "1", "https://github.com/marijnheule/drat-trim", os.path.join(TOOLS, "drat-trim")], check=True)
        subprocess.run("cc -O2 -o drat-trim drat-trim.c 2> /dev/null", shell=True, check=True, cwd=os.path.join(TOOLS, "drat-trim"))


# ---------------------------------------------------------------- the cases: all neighbourhoods

def shapes(N, m, k, d, maxr):
    """All (t, S, P): t pairs of matched neighbours with values P = ((r,r'),...), and unmatched neighbours with values S."""
    rmin = max(0, k - d + 1) if m == 2 else (max(0, k - d + 2 - maxr) if d >= 2 else 0)   # necessary, only to save time

    def pairs(cnt, last, left):
        if cnt == 0:
            yield ()
            return
        for a in range(min(maxr, left), rmin - 1, -1):
            for b in range(min(a, left - a), rmin - 1, -1):
                if (a, b) <= last:
                    for rest in pairs(cnt - 1, (a, b), left - a - b):
                        yield ((a, b),) + rest

    def singles(cnt, last, left):
        if cnt == 0:
            yield ()
            return
        for x in range(min(last, left), rmin - 1, -1):
            for rest in singles(cnt - 1, x, left - x):
                yield (x,) + rest

    for t in range(d // 2 + 1):
        for P in pairs(t, (N, N), N - 1 - d):
            for S in singles(d - 2 * t, maxr, N - 1 - d - sum(a + b for a, b in P)):
                yield t, S, P


def possible(m, k, d, S, P):
    """The conditions |U(T)| >= k for all m-sets T inside N[v]."""
    v = []
    for a, b in P:
        i = len(v)
        v += [(a, i + 1), (b, i)]
    v += [(x, None) for x in S]

    def out(T):   # partners outside T
        return sum(1 for x in T if v[x][1] is not None and v[x][1] not in T)
    if m == 2:
        return (all(d - 1 + x[0] >= k for x in v) and
                all(1 + out(T) + v[T[0]][0] + v[T[1]][0] >= k for T in itertools.combinations(range(d), 2)))
    return (all(d - 2 + v[i][0] + v[j][0] >= k for i, j in itertools.combinations(range(d), 2)) and
            all(1 + out(T) + sum(v[x][0] for x in T) >= k for T in itertools.combinations(range(d), 3)))


def cases(m, n, N):
    """The set D of possible degrees and the possible neighbourhoods of a vertex of minimum degree."""
    k = N - m - (n - 1)            # at most n-1 of the N-m vertices outside T are not in U(T)
    D = set(range(N))
    while True:
        T = {}
        for d in sorted(D):
            T[d] = []
            for t, S, P in shapes(N, m, k, d, max(max(D) - 1, 0)):
                nb = [(2 + a, 1) for p in P for a in p] + [(1 + x, 0) for x in S]     # degrees of the neighbours, 1 = in a triangle
                if all(e in D for e, _ in nb) and possible(m, k, d, S, P):
                    T[d].append((t, S, P, sorted(nb)))
        while True:                # a neighbour of degree e must itself have a possible neighbourhood with a neighbour of degree d
            seen = {(d, e, f) for d in T for ty in T[d] for e, f in ty[3]}
            new = {d: [ty for ty in T[d] if all((e, d, f) in seen for e, f in ty[3])] for d in T}
            if new == T:
                break
            T = new
        E = {d for d in T if T[d]}
        if E == D:
            break
        D = E
    todo = [(d, t, S, P, [e for e in sorted(D) if e >= d]) for d in sorted(D) for t, S, P, nb in T[d] if all(e >= d for e, _ in nb)]
    return sorted(D), todo


# ---------------------------------------------------------------- one case as a CNF formula

class CNF:
    def __init__(self):
        self.nv, self.cl = 0, []

    def new(self):
        self.nv += 1
        return self.nv

    def atmost(self, x, k):        # sequential counter: at most k of the literals x are true
        if k >= len(x):
            return
        if k == 0:
            self.cl += [[-a] for a in x]
            return
        s = [[self.new() for _ in range(k)] for _ in x[:-1]]
        self.cl += [[-x[0], s[0][0]]] + [[-s[0][j]] for j in range(1, k)]
        for i in range(1, len(x) - 1):
            self.cl += [[-x[i], s[i][0]], [-s[i - 1][0], s[i][0]]]
            for j in range(1, k):
                self.cl += [[-x[i], -s[i - 1][j - 1], s[i][j]], [-s[i - 1][j], s[i][j]]]
            self.cl.append([-x[i], -s[i - 1][k - 1]])
        self.cl.append([-x[-1], -s[-1][k - 1]])

    def count(self, x):            # returns g with g[j] <-> at least j+1 of the literals x are true
        g = []
        for a in x:
            c = [self.new() for _ in range(len(g) + 1)]
            for j in range(len(c)):
                p = g[j] if j < len(g) else None
                q = g[j - 1] if j else None
                self.cl.append([-c[j], a] + ([p] if p else []))
                if j:
                    self.cl.append([-c[j], q] + ([p] if p else []))
                    self.cl.append([-a, -q, c[j]])
                else:
                    self.cl.append([-a, c[j]])
                if p:
                    self.cl.append([-p, c[j]])
            g = c
        return g


def encode(m, n, N, case):
    d, t, S, P, degs = case
    F = CNF()
    var = {p: F.new() for p in itertools.combinations(range(N), 2)}

    def e(a, b):
        return var[(a, b) if a < b else (b, a)]
    # no C4: three 4-cycles on every four vertices
    for a, b, c, f in itertools.combinations(range(N), 4):
        for p, q, r, s in ((a, b, c, f), (a, b, f, c), (a, c, b, f)):
            F.cl.append([-e(p, q), -e(q, r), -e(r, s), -e(s, p)])
    # no K_{m,n} in the complement: at most n-1 common non-neighbours of every m vertices
    for T in itertools.combinations(range(N), m):
        y = []
        for v in range(N):
            if v not in T:
                y.append(F.new())
                F.cl.append([e(u, v) for u in T] + [y[-1]])
        F.atmost(y, n - 1)
    # all degrees are in degs
    for v in range(N):
        g = F.count([e(v, u) for u in range(N) if u != v])
        for f in range(N):
            if f not in degs:      # the degree is not f
                F.cl.append(([-g[f - 1]] if f else []) + ([g[f]] if f < N - 1 else []))
    # vertex 0 has degree d, neighbours 1..d with the matching (1,2),(3,4),..., then their blocks of further neighbours
    r = [a for p in P for a in p] + list(S)
    match = {(2 * i + 1, 2 * i + 2) for i in range(t)}
    blocks, nxt = [], d + 1
    for x in r:
        blocks.append(range(nxt, nxt + x))
        nxt += x
    far = range(nxt, N)
    fix = {(0, j): j <= d for j in range(1, N)}
    fix.update({p: p in match for p in itertools.combinations(range(1, d + 1), 2)})
    fix.update({(i + 1, w): w in blocks[i] for i in range(d) for w in range(d + 1, N)})
    F.cl += [[e(*p) if val else -e(*p)] for p, val in fix.items()]
    # symmetry: inside a block the rows of the adjacency matrix are in decreasing lexicographic order (columns i, j omitted)
    for B in blocks + [far]:
        for i, j in itertools.combinations(B, 2):
            eq = None
            for c in (c for c in range(N) if c != i and c != j):
                a, b, pre = e(i, c), e(j, c), ([-eq] if eq else [])
                ne = F.new()
                F.cl += [pre + [a, -b], pre + [-a, -b, ne], pre + [a, b, ne]]
                eq = ne
    return F, var


def run_case(job):
    m, n, N, i, case, want = job
    if want == "sat" and os.path.exists(STOP):
        return "?", None
    F, var = encode(m, n, N, case)
    base = os.path.join(WORK, "K%d_%d_N%d_%d" % (m, n, N, i))
    text = "p cnf %d %d\n" % (F.nv, len(F.cl)) + "".join(" ".join(map(str, c)) + " 0\n" for c in F.cl)
    open(base + ".cnf", "w").write(text)
    sha, size = hashlib.sha256(text.encode()).hexdigest()[:16], (F.nv, len(F.cl))
    del F, text
    t = time.time()
    out = subprocess.run([CADICAL, "-q", base + ".cnf"] + ([base + ".drat"] if want == "unsat" else []), capture_output=True, text=True).stdout
    t1 = time.time() - t
    res, graph = "?", None
    if "s UNSATISFIABLE" in out:
        res = "unsatisfiable"
        if want == "unsat":
            chk = subprocess.run([DRAT, base + ".cnf", base + ".drat", "-t", "20000"], capture_output=True, text=True).stdout
            res += ", proof verified" if "s VERIFIED" in chk else ", PROOF NOT VERIFIED"
    elif "s SATISFIABLE" in out:
        true = {int(x) for l in out.splitlines() if l.startswith("v ") for x in l.split()[1:]}
        res, graph = "satisfiable", [p for p in var if var[p] in true]
    for x in (".cnf", ".drat"):
        if os.path.exists(base + x):
            os.remove(base + x)
    d, tr, S, P, _ = case
    if want == "sat" and os.path.exists(STOP):
        return res, graph
    print("   degree %d, matched %s, unmatched %s: %d variables, %d clauses, CNF %s, %.0f s: %s" % (d, list(P), list(S), size[0], size[1], sha, t1, res), flush=True)
    return res, graph


def brute(m, n, N, edges):
    nb = [0] * N
    for a, b in edges:
        nb[a] |= 1 << b
        nb[b] |= 1 << a
    c4 = all(bin(nb[a] & nb[b]).count("1") <= 1 for a, b in itertools.combinations(range(N), 2))
    full, big = (1 << N) - 1, 0
    for T in itertools.combinations(range(N), m):
        u = 0
        for a in T:
            u |= nb[a] | 1 << a
        big = max(big, bin(full & ~u).count("1"))
    return c4 and big <= n - 1


def bound(m, n, N):
    if m not in (2, 3):
        sys.exit("only K_{2,n} and K_{3,n}: the list of cases uses conditions on pairs and triples and proves nothing for m = %d" % m)
    ok = True
    with cf.ProcessPoolExecutor(int(os.environ.get("JOBS", os.cpu_count() or 1))) as pool:
        D, todo = cases(m, n, N)
        print("\nR(C4,K_{%d,%d}) <= %d: possible degrees %s, %d cases" % (m, n, N, D, len(todo)), flush=True)
        for res, _ in pool.map(run_case, [(m, n, N, i, c, "unsat") for i, c in enumerate(todo)]):
            ok &= res == "unsatisfiable, proof verified"
        print("R(C4,K_{%d,%d}) <= %d: %s" % (m, n, N, "PROVED, every case unsatisfiable, every proof verified" if ok else "NOT PROVED"), flush=True)
        D, todo = cases(m, n, N - 1)
        print("Test on %d vertices, where a graph exists: %d cases, stop at the first graph" % (N - 1, len(todo)), flush=True)
        found = False
        jobs = {pool.submit(run_case, (m, n, N - 1, 1000 + i, c, "sat")) for i, c in enumerate(todo)}
        for f in cf.as_completed(jobs):
            res, graph = f.result()
            if graph:
                found = brute(m, n, N - 1, graph)
                print("Graph with %d edges on %d vertices, checked from the definition: %s, so R(C4,K_{%d,%d}) >= %d" % (len(graph), N - 1, found, m, n, N), flush=True)
                break
        open(STOP, "w").close()    # the other cases of the test are not needed
        for f in jobs:
            f.cancel()
        while not all(f.done() for f in jobs):
            subprocess.run(["pkill", "-f", CADICAL])
            time.sleep(1)
        os.remove(STOP)
    return ok and found


if __name__ == "__main__":
    a = [int(x) for x in sys.argv[1:]]
    get_tools()
    os.makedirs(WORK, exist_ok=True)
    if os.path.exists(STOP):
        os.remove(STOP)
    good = [bound(*b) for b in ([tuple(a)] if a else BOUNDS)]
    print("\nALL CHECKS PASSED" if all(good) else "\nFAILED")
    sys.exit(0 if all(good) else 1)
