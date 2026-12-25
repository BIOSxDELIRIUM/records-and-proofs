"""One case of the computation: the formula for a given set Z of empty classes modulo 25, in DIMACS format.

    python3 case.py Z out.cnf [GOAL [VALUES]]    Z like 0,1,7 or - for the empty set; GOAL is 65; VALUES like 1:4,2:3 fixes f(1) = 4, f(2) = 3

The variable v+1 (v = 0..124) is true if the number v is NOT in A. The formula says: every progression of five terms
contains a number that is not in A; the classes modulo 25 in Z contain no element of A; every other class contains from
one to four elements; A has at least GOAL elements. The inequality (2) of the README is added to speed up the search:
if five classes P in progression modulo 25 avoid Z, then A has at most 16 elements over P, and at most 13 if P is a class
modulo 5. Without loss of generality two numbers y0 and y1 are not in A: the least two residues outside Z that are
different modulo 5 (see the README)."""
import sys

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')
Z = set() if sys.argv[1] == '-' else {int(x) for x in sys.argv[1].split(',')}; out = sys.argv[2]; goal = int(sys.argv[3]) if len(sys.argv) > 3 else 65
n = 125; cl = []; nv = n
def new():
    global nv; nv += 1; return nv
AP = {frozenset((a + j*d) % n for j in range(5)) for a in range(n) for d in range(1, n)}; assert len(AP) == 7525 and all(len(p) == 5 for p in AP)
for v in range(n):
    if v % 25 in Z: cl.append([v + 1])
for p in sorted(map(sorted, AP)):
    if not any(v % 25 in Z for v in p): cl.append([v + 1 for v in p])
def add(a, b):
    """Unary addition: a and b count from below (a[i-1] means "at least i"); so does the result. Both directions."""
    o = [new() for _ in range(len(a) + len(b))]
    for i in range(len(a) + 1):
        for j in range(len(b) + 1):
            if i + j > 0: cl.append(([-a[i-1]] if i else []) + ([-b[j-1]] if j else []) + [o[i+j-1]])
            if i + j < len(o): cl.append(([a[i]] if i < len(a) else []) + ([b[j]] if j < len(b) else []) + [-o[i+j]])
    return o
def count(xs): return [xs[0]] if len(xs) == 1 else add(count(xs[:len(xs)//2]), count(xs[len(xs)//2:]))
Y = [y for y in range(25) if y not in Z]
F = {y: count([y + 25*k + 1 for k in range(5)]) for y in Y}                         # F[y][k-1]: at least k numbers of the class y are not in A
for y in Y: cl.append([F[y][0]]); cl.append([-F[y][4]])
y0 = Y[0]; y1 = next(y for y in Y if y % 5 != y0 % 5); cl.append([y0 + 1]); cl.append([y1 + 1])   # without loss of generality, see the README
L = {y: F[y][1:4] for y in Y}                                                       # the loss 4 - f(y), from 0 to 3
def total(ys): return L[ys[0]] if len(ys) == 1 else add(total(ys[:len(ys)//2]), total(ys[len(ys)//2:]))
order = sorted(Y, key=lambda y: (y % 5, y)); S = total(order); budget = 4*len(Y) - goal
assert 0 <= budget < len(S); cl.append([-S[budget]])                               # the losses add up to at most 4|Y| - GOAL
P25 = {frozenset((a + j*d) % 25 for j in range(5)) for a in range(25) for d in range(1, 25)}; assert len(P25) == 255
for p in sorted(map(sorted, P25)):
    if any(y in Z for y in p): continue
    a, b, c, d, e = [L[y] for y in p]; s = add(add(a, b), add(add(c, d), e))
    cl.append([s[6 if len({y % 5 for y in p}) == 1 else 3]])                        # the losses add up to at least 7 over a class modulo 5, at least 4 over the other P
for s in sys.argv[4].split(',') if len(sys.argv) > 4 else []:                       # a part of a hard case: f(y) = v, so 5 - v numbers of the class are not in A
    y, v = map(int, s.split(':')); assert y in Y and 1 <= v <= 4; cl.append([F[y][4 - v]]); cl.append([-F[y][5 - v]])
with open(out, 'w') as f: f.write('p cnf %d %d\n' % (nv, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
