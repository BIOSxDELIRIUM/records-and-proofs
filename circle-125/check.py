"""Checks by the standard library, about a minute:
the example with 64 elements, the bound for the 5x5 plane, the 3125 sets modulo 25, and that the formulas of case.py are right on two known sets."""
import itertools, os, subprocess, sys, tempfile

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')
HERE = os.path.dirname(os.path.abspath(__file__))
def progressions(n): return sorted({tuple(sorted((a + j*d) % n for j in range(5))) for a in range(n) for d in range(1, n)})
def hitting(sets, size):
    """All sets with at most "size" points that meet every given set and are minimal along the way: branch on a set that is not met."""
    masks = [sum(1 << v for v in s) for s in sets]; found, seen = set(), set()
    def go(h, k):
        if h in seen: return
        seen.add(h); m = next((m for m in masks if not m & h), None)
        if m is None: found.add(h); return
        if k == 0: return
        while m: b = m & -m; m ^= b; go(h | b, k - 1)
    go(0, size); return found
P125, P25 = progressions(125), progressions(25); S125 = set(P125)
assert len(P125) == 7525 and len(P25) == 255 and all(len(set(p)) == 5 for p in P125 + P25)

A = {a + 5*b + 25*c for a in range(4) for b in range(4) for c in range(4)}
assert len(A) == 64 and not any(set(p) <= A for p in P125); print('64 numbers without five in progression: yes')

lines = [[(j, (m*j + c) % 5) for j in range(5)] for m in range(5) for c in range(5)] + [[(j, k) for k in range(5)] for j in range(5)]
assert not hitting([[5*j + k for j, k in l] for l in lines], 8); print('no 8 points meet all 30 lines of the 5x5 plane: yes')
for p in P25:                                                                       # the 25 numbers over a progression are such a plane
    b, e = next((b, e) for b in p for e in range(1, 25) if tuple(sorted((b + j*e) % 25 for j in range(5))) == p)
    pts = {(j, k): (b + j*e + 25*k) % 125 for j in range(5) for k in range(5)}; assert len(set(pts.values())) == 25
    for l in lines: assert tuple(sorted(pts[q] for q in l)) in S125
print('the numbers over each of the 255 progressions modulo 25 form such a plane: yes')

H = hitting(P25, 9); assert min(bin(h).count('1') for h in H) == 9 and len(H) == 3125
for h in H:
    c = [sum(h >> (i + 5*k) & 1 for k in range(5)) for i in range(5)]; assert sorted(c) == [1, 1, 1, 1, 5]
print('modulo 25 exactly 3125 sets with 9 points meet every progression, each is a class modulo 5 and one point in each other class: yes')

T = [p for p in P25 if len({v % 5 for v in p}) == 5]; assert len(T) == 250               # progressions that meet every class modulo 5 once
def over(i, s): return sum(1 << k for k, p in enumerate(T) if any(v % 5 == i and v in s for v in p))
part = [[({i + 5*k for k in range(5) if m >> k & 1}) for m in range(1, 31)] for i in range(5)]  # what A can have in a class: one to four elements
M = [[(len(s), over(i, s)) for s in part[i]] for i in range(5)]; one = [over(4, {4 + 5*k}) for k in range(5)]; best = 0
for (n0, a), (n1, b), (n2, c), (n3, d) in itertools.product(*M[:4]):
    m = a & b & c & d; n4 = sum(1 for o in one if not m & o); best = max(best, n0 + n1 + n2 + n3 + min(n4, 4)) if n4 else best
assert best == 13; print('modulo 25 a set without progressions that meets all classes modulo 5 has at most 13 elements: yes')

def satisfied(Z, A, goal):
    """Is the formula for Z true for this A? The auxiliary variables count, so unit propagation finds them."""
    f = os.path.join(tempfile.mkdtemp(), 'f.cnf'); subprocess.run([sys.executable, os.path.join(HERE, 'case.py'), ','.join(map(str, Z)) or '-', f, str(goal)], check=True)
    cl = [[int(x) for x in l.split()[:-1]] for l in open(f) if l[0] != 'p']; val = {v + 1: v not in A for v in range(125)}; todo = True
    while todo:
        todo, rest = False, []
        for c in cl:
            if any(val.get(abs(x)) == (x > 0) for x in c): continue
            free = [x for x in c if abs(x) not in val]
            if not free: return False
            if len(free) == 1: val[abs(free[0])] = free[0] > 0; todo = True
            else: rest.append(c)
        cl = rest
    return not cl
A60 = {int(x) for x in open(os.path.join(HERE, 'full60.txt')).read().split()}; Z = sorted(set(range(25)) - {v % 25 for v in A60})
assert len(A60) == 60 and {v % 5 for v in A60} == set(range(5)) and not any(set(p) <= A60 for p in P125)
Y = [y for y in range(25) if y not in Z]; y0, y1 = Y[0], next(y for y in Y if y % 5 != Y[0] % 5)     # the 25 maps x -> (1 + 25k)x + 25b keep Z and turn the classes of y0 and y1
good = [B for B in ({((1 + 25*k)*v + 25*b) % 125 for v in A60} for k in range(5) for b in range(5)) if y0 not in B and y1 not in B]
assert good and not any(set(p) <= good[0] for p in P125) and satisfied(Z, good[0], 60) and not satisfied(Z, good[0], 61); print('the formula accepts a known set with 60 elements that meets all classes modulo 5, and no more than 60: yes')
