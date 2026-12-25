#!/usr/bin/env python3
"""Refutations found by CaDiCaL (verify.py --write) -> data files for Lean. Usage: export.py a b k proofs.json.xz outdir parts

Every step is reduced to the hints that are used, every clause to what the hints give. Nothing here is trusted: Lean computes all
clauses again and the kernel checks every step."""
import sys, json, lzma, itertools, os

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify as V

A = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

def enc(x):
    s = ""
    while x >= 32:
        s += A[32 + (x & 31)]
        x >>= 5
    return s + A[x]


def descriptors(g, t):
    """The clauses of g.normal(t), in the same order, with their names in Lean."""
    out, v, turned = [], 0, set()
    for j, c in enumerate(t):
        own = j // 2
        nxt = (own + 1) % g.k
        ncol = min(7, 5 * (g.k - 1))
        for x in range(v, v + c):
            out += [("u", x, i) for i in range(5)]
            if x > v:
                for i in range(ncol):
                    for p in itertools.product((1, -1), repeat=i):
                        out.append(("l", x - 1, i, sum(1 << q for q in range(i) if p[q] == 1)))
        if c and nxt not in turned:
            turned.add(nxt)
            for bits in itertools.product((0, 1), repeat=5):
                if bits != max(tuple(bits[(d * i + r) % 5] for i in range(5)) for r in range(5) for d in (1, -1)):
                    out.append(("c", nxt, sum(1 << q for q in range(5) if bits[q])))
        v += c
    return out


def trim(F, steps):
    """F: dict number -> clause. Returns [(number, clause, hints)] with the needed steps only."""
    db = {i: tuple(c) for i, c in F.items()}
    out = []
    for num, clause, hints in steps:
        true = {-x: None for x in clause}
        trail, conflict = [], None
        for h in hints:
            left = [x for x in db[h] if -x not in true]
            if not left:
                conflict = h
                break
            assert len(left) == 1
            if left[0] not in true:
                true[left[0]] = h
                trail.append((left[0], h))
        assert conflict is not None
        need, used = {-x for x in db[conflict]}, [conflict]
        for x, h in reversed(trail):
            if x in need:
                need.discard(x)
                need.update(-y for y in db[h] if y != x)
                used.append(h)
        c = tuple(-x for x in need)
        assert set(c) <= set(clause)
        db[num] = c
        out.append((num, c, used[::-1]))
        if not c:
            break
    need, keep = {out[-1][0]}, []
    for s in reversed(out):
        if s[0] in need:
            keep.append(s)
            need.update(s[2])
    return keep[::-1]


def cases(a, b, k, path):
    g = V.Join(a, b, V.R[a, b] - 3 * k, k)
    good = g.good()
    names = [(True, c) for c in g.cliques(a)] + [(False, c) for c in g.cliques(b)]
    assert len(names) == len(good)
    want = set(g.sizes())
    for l in lzma.open(path, "rt"):
        x = json.loads(l)
        if len(x) != 2 or tuple(x[0]) not in want or len(x[0]) != 2 * k:
            continue
        t, p = tuple(x[0]), x[1]
        N = g.normal(t)
        D = descriptors(g, t)
        assert len(D) == len(N)
        F = {i + 1: c for i, c in enumerate(good + N)}
        p = trim(F, p)
        q = trim(F, p)
        yield g, names, t, D, q
        want.discard(t)
    assert not want


def main():
    a, b, k, path, out, parts = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5], int(sys.argv[6])
    os.makedirs(out, exist_ok=True)
    todo, used = [], set()
    for g, names, t, D, p in cases(a, b, k, path):
        used |= {h for s in p for h in s[2] if h <= len(names)}
        todo.append((t, D, p))
    used = sorted(used)
    while len(used) % 64:
        used.append(0)
    G = len(used) // 64
    glob = {h: 64 + i for i, h in enumerate(used) if h}
    with open(out + "/glob.txt", "w") as f:
        f.write("%d\n" % G)
        for h in used:
            f.write("p\n" if not h else "%s %s\n" % ("r" if names[h - 1][0] else "b", " ".join(map(str, names[h - 1][1]))))
    size = lambda c: sum(len(s[2]) for s in c[2])
    bins = [[] for _ in range(parts)]
    for c in sorted(todo, key=size, reverse=True):
        min(bins, key=lambda b: sum(map(size, b))).append(c)
    ns = 0
    for i, bn in enumerate(bins):
        with open(out + "/part%d.txt" % (i + 1), "w") as f:
            for t, D, p in sorted(bn, reverse=True):
                num = dict(glob)
                aux = sorted({h for s in p for h in s[2] if len(names) < h <= len(names) + len(D)})
                for h in aux:
                    num[h] = 64 * (G + 1) + len(num) - len(glob)
                f.write("t %s\n" % " ".join(map(str, t)))
                for h in aux:
                    f.write(" ".join(map(str, D[h - 1 - len(names)])) + "\n")
                f.write("s\n")
                line = ""
                for n, c, hs in p:
                    j = 64 * (G + 1) + len(num) - len(glob)
                    num[n] = j
                    line += "".join(enc(j - num[h]) for h in hs) + "A"          # j - h >= 1; A = 0 ends a step
                    if len(line) > 2000:
                        f.write(line + "\n")
                        line = ""
                    ns += 1
                if line:
                    f.write(line + "\n")
                f.write("e\n")
    print("clauses used", len(glob), "steps", ns, "hints", sum(map(size, todo)), "cases", len(todo), "largest", max(map(size, todo)))


if __name__ == "__main__":
    main()
