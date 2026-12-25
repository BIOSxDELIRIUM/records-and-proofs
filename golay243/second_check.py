#!/usr/bin/env python3
"""Builds the 243 subspaces of R^22 from the formulas of README.md and measures all 29403 pairs. This is arithmetic with rounding, not a proof:
the proof is README.md with verify.py. It shares no code with verify.py; the ternary Golay code is made here in another way, as the set of all
words that vanish on the quadratic residues modulo 11.

    python3 golay243/second_check.py                 all pairs, some seconds
    python3 golay243/second_check.py --write FILE    also writes the subspaces: 11 orthonormal rows of 22 numbers for each, 40 decimals"""
import json
import os
import sys
from decimal import Decimal, getcontext
from itertools import product
from operator import mul

getcontext().prec = 60
HERE = os.path.dirname(os.path.abspath(__file__))
D = Decimal


def dual_golay():
    """The words c of F_3^11 of the form c_x = trace of (a s^x), a in F_243, s of order 11. As a linear recurrence with a minimal polynomial of s."""
    words = set()
    for start in product(range(3), repeat=5):                    # X^5 = 2 X^4 + X^3 + 2 X^2 + 1, a factor of X^11 - 1 over F_3
        c = list(start)
        while len(c) < 11:
            c.append((2 * c[-1] + c[-2] + 2 * c[-3] + c[-5]) % 3)
        words.add(tuple(c))
    weights = sorted(sum(x != 0 for x in c) for c in words)
    if len(words) != 243 or weights != [0] + [6] * 132 + [9] * 110:
        raise SystemExit('FAILED: this is not the dual of the ternary Golay code')
    return sorted(words)


def involution():
    """S as a real 22 x 22 matrix: v = a + i b -> (i K v + G conj v) / sqrt 22, coordinates (a_0, ..., a_10, b_0, ..., b_10)"""
    with open(os.path.join(HERE, 'point.json')) as f:
        z = [D(s) for s in json.load(f)['point']]
    g = [(z[0], D(0))] + [(z[min(t, 11 - t)], z[5 + min(t, 11 - t)]) for t in range(1, 11)]
    residues = {t * t % 11 for t in range(1, 11)}
    K = [[0 if x == y else 1 if (x - y) % 11 in residues else -1 for y in range(11)] for x in range(11)]
    root, S = D(22).sqrt(), [[D(0)] * 22 for _ in range(22)]
    for x in range(11):
        for y in range(11):
            re, im = g[(x - y) % 11]
            # i K (a + i b) = -K b + i K a;   (re + i im)(a - i b) = re a + im b + i (im a - re b)
            S[x][y], S[x][11 + y], S[11 + x][y], S[11 + x][11 + y] = re / root, (im - K[x][y]) / root, (im + K[x][y]) / root, -re / root
    return S


def main():
    S = involution()
    size = range(22)
    if max(abs(S[i][j] - S[j][i]) for i in size for j in size) > D('1e-45') or max(
            abs(sum(S[i][k] * S[k][j] for k in size) - (i == j)) for i in size for j in size) > D('1e-45') or abs(sum(S[i][i] for i in size)) > D('1e-45'):
        raise SystemExit('FAILED: S is not a symmetric involution of trace 0')
    P = [[((i == j) + S[i][j]) / 2 for j in size] for i in size]
    cos, sin = (D(1), D(-1) / 2, D(-1) / 2), (D(0), D(3).sqrt() / 2, -D(3).sqrt() / 2)
    words = dual_golay()

    def turn(row, c):
        """multiply the complex coordinate x of a row vector by exp(2 pi i c_x / 3)"""
        a = [cos[c[x]] * row[x] - sin[c[x]] * row[11 + x] for x in range(11)]
        return a + [sin[c[x]] * row[x] + cos[c[x]] * row[11 + x] for x in range(11)]

    exact = [sum(map(mul, [x for r in P for x in r], [x for r in zip(*[turn(list(r), c) for r in zip(*[turn(q, c) for q in P])]) for x in r])) for c in words]
    worst = max(abs(t - D(241) / 44) for t, c in zip(exact, words) if any(c))
    print(f'S is a symmetric involution of trace 0; tr(P_0 P_c) = 241/44 for the 242 nonzero words c, up to {worst:.0e}')
    # all pairs, in ordinary floating point
    flat = [[float(x) for r in zip(*[turn(list(r), c) for r in zip(*[turn(q, c) for q in P])]) for x in r] for c in words]
    low, high = 99.0, 0.0
    for i in range(243):
        for j in range(i):
            t = sum(map(mul, flat[i], flat[j]))
            low, high = min(low, t), max(high, t)
    print(f'all {243 * 242 // 2} pairs: tr(P_a P_b) between {low:.12f} and {high:.12f}; 241/44 = {241 / 44:.12f}')
    if worst > D('1e-45') or low < 241 / 44 - 1e-11 or high > 241 / 44 + 1e-11:
        raise SystemExit('FAILED')
    if len(sys.argv) == 3 and sys.argv[1] == '--write':
        basis = []
        for r in P:                                              # Gram-Schmidt on the rows of P
            v = list(r)
            for b in basis:
                h = sum(map(mul, v, b))
                v = [x - h * y for x, y in zip(v, b)]
            n = sum(x * x for x in v)
            if n > D('1e-20'):
                basis.append([x / n.sqrt() for x in v])
        if len(basis) != 11:
            raise SystemExit('FAILED: the rank is not 11')
        with open(sys.argv[2], 'w') as f:
            for c in words:
                for b in basis:
                    f.write(','.join(f'{x:.40f}' for x in turn(b, c)) + '\n')
        print('written:', sys.argv[2])
    print('ALL PAIRS EQUAL')


if __name__ == '__main__':
    main()
