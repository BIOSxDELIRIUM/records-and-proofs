#!/usr/bin/env python3
"""Independent check of a Kochen-Specker set in R^3 with a rotation of order 5.  Standard library only;
it shares no code with the search.

Input file: one ray per line, three coordinates in Z[phi], phi = (1+sqrt5)/2, written  a+b*phi  (a, b integers),
e.g.  "1+0*phi  -1+1*phi  2+0*phi".  Lines starting with # are ignored.

Checks, all in exact integer arithmetic of Z[phi] (no floating point):
 1. the rays are pairwise distinct as lines;
 2. R = 1/2 [[phi-1, -phi, 1], [phi, 1, phi-1], [-1, phi-1, phi]] is a rotation (R^T R = I, det 1) of order 5 with trace phi
    (angle 72 degrees), and R maps the set of lines onto itself;
 3. orthogonality graph and orthogonal triples;
 4. no 0/1 colouring with exactly one 1 in every orthogonal triple and never two orthogonal 1s:
    (a) backtracking with unit propagation (own code), (b) optionally the SAT solver CaDiCaL through python-sat, if installed.
usage: python3 check.py rays.txt"""
import sys, re, itertools

# ---------- Z[phi]: pairs (a, b) = a + b*phi, phi^2 = phi + 1 ----------
def add(x, y): return (x[0]+y[0], x[1]+y[1])
def sub(x, y): return (x[0]-y[0], x[1]-y[1])
def mul(x, y): return (x[0]*y[0]+x[1]*y[1], x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
Z = (0, 0)
def dot(u, v): return add(add(mul(u[0], v[0]), mul(u[1], v[1])), mul(u[2], v[2]))
def cross(u, v): return (sub(mul(u[1], v[2]), mul(u[2], v[1])), sub(mul(u[2], v[0]), mul(u[0], v[2])), sub(mul(u[0], v[1]), mul(u[1], v[0])))
def parallel(u, v): return all(c == Z for c in cross(u, v))

def parse(tok):
    m = re.fullmatch(r'\s*([+-]?\d+)\s*([+-])\s*(\d+)\s*\*\s*phi\s*', tok)
    if not m: raise ValueError('bad coordinate ' + tok)
    return (int(m.group(1)), int(m.group(3)) * (1 if m.group(2) == '+' else -1))

def read(fn):
    rays = []
    for line in open(fn):
        line = line.split('#')[0].strip()
        if line: rays.append(tuple(parse(t) for t in line.split()))
    return rays

# ---------- the rotation, times 2 so that all entries lie in Z[phi] ----------
R2 = [[(-1, 1), (0, -1), (1, 0)], [(0, 1), (1, 0), (-1, 1)], [(-1, 0), (-1, 1), (0, 1)]]
def matmul(A, B): return [[add(add(mul(A[i][0], B[0][j]), mul(A[i][1], B[1][j])), mul(A[i][2], B[2][j])) for j in range(3)] for i in range(3)]
def apply(A, v): return tuple(add(add(mul(A[i][0], v[0]), mul(A[i][1], v[1])), mul(A[i][2], v[2])) for i in range(3))

def check_rotation():
    T = [[R2[j][i] for j in range(3)] for i in range(3)]
    four = [[(4, 0) if i == j else Z for j in range(3)] for i in range(3)]
    assert matmul(T, R2) == four, '(2R)^T (2R) != 4I'
    P = R2
    for _ in range(4): P = matmul(P, R2)
    assert P == [[(32, 0) if i == j else Z for j in range(3)] for i in range(3)], '(2R)^5 != 32 I'
    tr = add(add(R2[0][0], R2[1][1]), R2[2][2]); assert tr == (0, 2), 'trace of 2R is not 2 phi'
    d = sub(add(add(mul(mul(R2[0][0], R2[1][1]), R2[2][2]), mul(mul(R2[0][1], R2[1][2]), R2[2][0])), mul(mul(R2[0][2], R2[1][0]), R2[2][1])),
            add(add(mul(mul(R2[0][2], R2[1][1]), R2[2][0]), mul(mul(R2[0][0], R2[1][2]), R2[2][1])), mul(mul(R2[0][1], R2[1][0]), R2[2][2])))
    assert d == (8, 0), 'det(2R) != 8'

# ---------- colouring: backtracking with propagation ----------
def colourable_backtrack(n, adj, tri):
    on_tri = [[] for _ in range(n)]
    for k, t in enumerate(tri):
        for x in t: on_tri[x].append(k)
    val = [None] * n; trail = []; nodes = [0]
    def setv(x, b, q):
        if val[x] is None: val[x] = b; trail.append(x); q.append(x); return True
        return val[x] == b
    def propagate(q):
        while q:
            x = q.pop()
            if val[x] == 1:
                for y in adj[x]:
                    if not setv(y, 0, q): return False
            for k in on_tri[x]:
                t = tri[k]; ones = sum(1 for y in t if val[y] == 1); free = [y for y in t if val[y] is None]
                if ones > 1: return False
                if ones == 1:
                    for y in free:
                        if not setv(y, 0, q): return False
                elif not free: return False
                elif len(free) == 1:
                    if not setv(free[0], 1, q): return False
        return True
    def undo(mark):
        while len(trail) > mark: val[trail.pop()] = None
    def search():
        nodes[0] += 1
        best = None
        for t in tri:                                       # branch on a triple with no 1 yet: one of its free rays is 1
            if all(val[y] != 1 for y in t):
                free = [y for y in t if val[y] is None]
                if best is None or len(free) < len(best): best = free
        if best is None: return True                        # every triple has its 1; the rest may be 0
        for x in best:
            mark = len(trail)
            if setv(x, 1, []) and propagate([x]) and search(): return True
            undo(mark)
            # x = 0 from now on in this branch
            if not (setv(x, 0, []) and propagate([x])): undo(mark); return False
        return False
    ok = search()
    return ok, nodes[0], (list(val) if ok else None)

def main(fn):
    rays = read(fn); n = len(rays)
    print(f'{fn}: {n} rays')
    assert all(any(c != Z for c in r) for r in rays), 'zero vector'
    for i, j in itertools.combinations(range(n), 2): assert not parallel(rays[i], rays[j]), f'rays {i} and {j} are the same line'
    print('  1. pairwise distinct lines: yes')
    check_rotation(); img = []
    for r in rays:
        w = apply(R2, r); k = [j for j in range(n) if parallel(w, rays[j])]
        assert len(k) == 1, 'R does not map the set onto itself'; img.append(k[0])
    assert sorted(img) == list(range(n))
    cyc = []; seen = set()
    for i in range(n):
        if i in seen: continue
        c = [i]; seen.add(i); j = img[i]
        while j != i: c.append(j); seen.add(j); j = img[j]
        cyc.append(len(c))
    print(f'  2. R is a rotation by 72 degrees and maps the set onto itself; orbit sizes {sorted(cyc)}')
    adj = [set() for _ in range(n)]
    for i, j in itertools.combinations(range(n), 2):
        if dot(rays[i], rays[j]) == Z: adj[i].add(j); adj[j].add(i)
    tri = [(i, j, k) for i in range(n) for j in adj[i] if j > i for k in adj[i] & adj[j] if k > j]
    ne = sum(len(a) for a in adj) // 2
    print(f'  3. orthogonal pairs {ne}, orthogonal triples {len(tri)}')
    ok, nodes, col = colourable_backtrack(n, adj, tri)
    if ok:
        assert all(sum(col[x] or 0 for x in t) == 1 for t in tri) and all(not (col[i] and col[j]) for i in range(n) for j in adj[i])
        print(f'  4a. backtracking: COLOURABLE ({nodes} nodes), so NOT a Kochen-Specker set'); return False
    print(f'  4a. backtracking: no colouring ({nodes} nodes)')
    try:
        from pysat.solvers import Solver
        cl = [[-(i+1), -(j+1)] for i in range(n) for j in adj[i] if j > i] + [[x+1 for x in t] for t in tri]
        with Solver('cadical153', bootstrap_with=cl) as s: r = s.solve()
        print(f'  4b. CaDiCaL: {"SATISFIABLE" if r else "UNSATISFIABLE"}')
        if r: return False
    except ImportError:
        print('  4b. python-sat not installed, skipped')
    print('  RESULT: Kochen-Specker set invariant under a rotation of order 5')
    return True

if __name__ == '__main__':
    sys.exit(0 if main(sys.argv[1]) else 1)
