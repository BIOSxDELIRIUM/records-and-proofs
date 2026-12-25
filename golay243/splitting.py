#!/usr/bin/env python3
"""For which k is there an abelian group A of order 2k^2 + 1 with d_1, ..., d_k such that +-2 d_x and +-d_x +-d_y (x < y) are all nonzero elements, each once?
Complete search with pruning, all abelian groups of the order.  python3 splitting.py [LAST_K]      up to k = 7 about a quarter of a minute; k = 11 is only checked for the Golay code"""
import itertools
import sys


def groups(n):
    """all abelian groups of order n, as lists of the orders of cyclic factors of prime power order"""
    factors, p = [], 2
    while n > 1:
        e = 0
        while n % p == 0:
            n, e = n // p, e + 1
        if e:
            factors.append((p, e))
        p += 1

    def partitions(e, largest):
        if e == 0:
            yield []
        for a in range(min(e, largest), 0, -1):
            for rest in partitions(e - a, a):
                yield [a] + rest
    for choice in itertools.product(*[list(partitions(e, e)) for _, e in factors]):
        yield [p**a for (p, _), parts in zip(factors, choice) for a in parts]


def search(k, moduli):
    elements = list(itertools.product(*[range(m) for m in moduli]))
    index = {e: i for i, e in enumerate(elements)}
    add = [[index[tuple((a + b) % m for a, b, m in zip(x, y, moduli))] for y in elements] for x in elements]
    neg = [index[tuple(-a % m for a, m in zip(x, moduli))] for x in elements]
    zero = index[(0,) * len(moduli)]
    half = [i for i in range(len(elements)) if i < neg[i]]                    # d and -d play the same role; the order is odd

    def go(chosen, used, start):
        if len(chosen) == k:
            return chosen
        for q in range(start, len(half)):
            d = half[q]
            new = [add[d][d], neg[add[d][d]]] + [v for e in chosen for s in (add[d][e], add[d][neg[e]]) for v in (s, neg[s])]
            fresh = set(new)
            if len(fresh) == len(new) and zero not in fresh and not fresh & used:
                answer = go(chosen + [d], used | fresh, q + 1)
                if answer:
                    return answer
        return None
    answer = go([], set(), 0)
    return answer and [elements[d] for d in answer]


if __name__ == '__main__':
    for k in range(1, (int(sys.argv[1]) if len(sys.argv) > 1 else 7) + 1):
        for moduli in groups(2 * k * k + 1):
            found = search(k, moduli)
            print(f'k = {k}, order {2 * k * k + 1}, group ' + ' x '.join(f'Z_{m}' for m in moduli) + ': ' + (f'd = {found}' if found else 'none'), flush=True)
