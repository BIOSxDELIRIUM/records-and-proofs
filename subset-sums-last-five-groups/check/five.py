"""Checks for the note "The last five groups". Python 3.9+, standard library only, about half a minute.
Sigma(X) is the set of all subset sums of X, the empty sum included. X is asymmetric if it contains no x together with -x
(in particular not 0). Changing the sign of an element only shifts Sigma(X), so one element of each pair {x,-x} is enough."""
import time
from itertools import combinations, product
from math import ceil

class Group:
    def __init__(self, T):
        E = list(product(*map(range, T))); ix = {e: i for i, e in enumerate(E)}; self.T, self.E, self.n = T, E, len(E)
        self.add = [[ix[tuple((a + b) % m for a, b, m in zip(x, y, T))] for y in E] for x in E]
        self.neg = [ix[tuple(-a % m for a, m in zip(x, T))] for x in E]
        self.cls = [i for i in range(1, self.n) if i < self.neg[i]]                # one of each pair {x,-x}; the order is odd
        self.rep = [min(i, self.neg[i]) for i in range(self.n)]
    def sums(self, X):
        S = {0}
        for x in X: a = self.add[x]; S |= {a[s] for s in S}
        return S
    def generated(self, X):
        H = {0}
        for x in X:
            if x in H: continue
            N = set(H); y = x
            while y not in H: N |= {self.add[h][y] for h in H}; y = self.add[y][x]
            H = N
        return H

def bounds(k, s):
    """if an asymmetric set of k elements generates G and has at most s sums, Olson's lemma gives subsets X_j with at most b[j] sums"""
    b = {k: s}
    while k > 1: b[k - 1] = b[k] - ceil((k + 1) / 2); k -= 1
    return b

def no_small(G, b, size):
    """Lemma 4: no asymmetric set of `size` elements that generates G has b[size] sums or less.
    Level j holds all sets with at most b[j] sums that arise from level j-1 by adding an element. By Lemma 2 (and, inside a proper subgroup, because
    subsets have fewer sums) every generating set with at most b[size] sums is found in this way; see the note."""
    L = {frozenset(c) for c in combinations(G.cls, 3)}; C = set(G.cls)
    for j in range(4, size + 1):
        N = set()
        for X in L:
            S = G.sums(X)
            # if x is not a difference of two elements of S, then S and x+S are disjoint and the new set has 2|S| sums
            new = C - X if 2 * len(S) <= b[j] else {G.rep[G.add[s][G.neg[t]]] for s in S for t in S} - {0} - X
            for x in new:
                Y = X | {x}
                if Y not in N and len(S | {G.add[x][s] for s in S}) <= b[j]: N.add(Y)
        L = N
    return [X for X in L if len(G.generated(X)) == G.n]

def part_lemma():
    b = bounds(7, 22); assert [b[j] for j in (7, 6, 5, 4)] == [22, 18, 14, 11]
    for T in ((45,), (3, 15)): assert not no_small(Group(T), b, 5), T
    print('order 45: an asymmetric generating set of 5 elements has at least 15 sums')
    b = bounds(13, 62); assert [b[j] for j in range(13, 3, -1)] == [62, 55, 48, 42, 36, 31, 26, 22, 18, 15]
    for T in ((125,), (5, 25), (5, 5, 5)): assert not no_small(Group(T), b, 7), T
    print('order 125: an asymmetric generating set of 7 elements has at least 27 sums')

def part_subgroups():
    """Lemma 3: smallest number of sums of k asymmetric elements in the small groups"""
    least = lambda T, k: min(len(G.sums(X)) for G in [Group(T)] for X in combinations(G.cls, k))
    assert [least((15,), k) for k in (5, 6, 7)] == [14, 15, 15]
    for T in ((25,), (5, 5)): assert least(T, 7) >= 24 and all(least(T, k) == 25 for k in range(8, 13))
    print('order 15: 5, 6, 7 asymmetric elements have at least', *(least((15,), k) for k in (5, 6, 7)), 'sums; order 25: 7, 8, 9 elements have at least',
          *(min(least((25,), k), least((5, 5), k)) for k in (7, 8, 9)))

def part_27():
    """order 27, all sets of 10 elements with Sigma(A) != G"""
    for T in ((27,), (3, 9), (3, 3, 3)):
        G = Group(T); n = 27; subs = {frozenset(G.generated(c)) for r in (1, 2) for c in combinations(range(1, n), r)}; subs = [H for H in subs if len(H) == 9]
        # A contains at least 9 nonzero elements; a depth-first search keeps Sigma as a bit mask and stops when it is everything
        full = (1 << n) - 1; rows = [[1 << G.add[s][x] for s in range(n)] for x in range(n)]; bad = []
        def shift(S, x):
            r = 0; row = rows[x]
            while S: l = S & -S; r |= row[l.bit_length() - 1]; S ^= l
            return r
        def go(i, A, S):
            if len(A) == 9: bad.append(frozenset(A)); return
            for x in range(i, n):
                if len(A) + n - x < 9: return
                R = S | shift(S, x)
                if R != full: go(x + 1, A + [x], R)
        go(1, [], 1)
        assert len(bad) < 2000
        sets = {A | {0} for A in bad}                      # with 0; a set of 10 nonzero elements would contain 10 such 9-sets
        ten = [A | {x} for A in bad for x in range(1, n) if x not in A and all((A | {x}) - {y} in set(bad) for y in A)]
        ten = [A for A in ten if len(G.sums(A)) < n]; assert not ten
        std = {H | {a} for H in subs for a in range(n) if a not in H}; rest = sets - std; assert std <= sets
        if T == (27,): want = {frozenset(u * v % 27 for v in (0, 1, -1, 2, -2, 3, -3, 4, -4, 5)) for u in range(27) if u % 3}; assert rest == want and len(want) == 18
        else: assert not rest, T
    print('order 27: only Z_27 has further sets, the 18 multiples of {0,1,-1,2,-2,3,-3,4,-4,5}')

def part_converse():
    """the sets in the theorem do not cover the group (one H for each type of subgroup pair, all choices of the sizes)"""
    for T, p in (((45,), 3), ((3, 15), 3), ((125,), 5), ((5, 25), 5), ((5, 5, 5), 5)):
        G = Group(T); n = G.n; H = next(K for c in combinations(range(1, n), 2) for K in [G.generated(c)] if len(K) == n // p); a = next(x for x in range(n) if x not in H)
        plus = [G.add[a][h] for h in sorted(H)]; minus = [G.add[G.neg[a]][h] for h in sorted(H)]
        for i in range(p - 1): A = set(H) | set(plus[:i]) | set(minus[:p - 2 - i]); assert len(A) == n // p + p - 2 and len(G.sums(A)) < n
    print('converse checked for one subgroup in each of the five groups')

if __name__ == '__main__':
    t0 = time.time()
    for f in (part_subgroups, part_27, part_converse, part_lemma): f(); print('  ', round(time.time() - t0, 1), 's', flush=True)
    print('FIVE PASSED')
