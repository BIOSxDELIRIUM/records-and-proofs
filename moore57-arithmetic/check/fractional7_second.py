"""Theorem 6 (a) again, written independently of fractional7.py and of the program that produced the certificates. Standard library only.

Matchings from branch 0 are identities; a, b, c are the matchings 1->2, 1->3, 2->3. All normalised triples are listed (no reduction by symmetry),
then sorted into orbits under simultaneous relabelling (S6 acting by conjugation). For every certificate in data/degree7_weights.json the free pairs
and all 1296 choices of one leaf per branch are recomputed from the adjacency matrix. The key of a certificate is the concatenation of a, b, c,
its weights belong to the free pairs (u, v), u < v, in lexicographic order, where leaf i of branch x has the number 6x + i."""
import itertools, json, os, sys
here = os.path.dirname(os.path.abspath(__file__)); I = range(6); S6 = list(itertools.permutations(I)); e = tuple(I)
mask = lambda p: sum(1 << (6 * i + p[i]) for i in I)                       # p and q differ everywhere iff mask(p) & mask(q) == 0
inverse = lambda p: tuple(sorted(I, key=lambda i: p[i])); after = lambda p, q: tuple(p[q[i]] for i in I)      # p after q
D = [(p, mask(p)) for p in S6 if not mask(p) & mask(e)]; triples = set()
for a, ma in D:
    ai = inverse(a); mi = mask(ai)
    for b, mb in D:
        if ma & mb: continue
        bad = mi | mb | mask(after(b, ai)); triples |= {(a, b, c) for c, mc in D if not mc & bad}
orbit, sizes = {}, []
for x in sorted(triples):
    if x in orbit: continue
    o = set()
    for g in S6:
        h = inverse(g); o.add(tuple(after(g, after(p, h)) for p in x))
    assert o <= triples
    for y in o: orbit[y] = len(sizes)
    sizes.append(len(o))
def system(a, b, c):
    A = [[0] * 24 for _ in range(24)]
    for x, y, p in ((0, 1, e), (0, 2, e), (0, 3, e), (1, 2, a), (1, 3, b), (2, 3, c)):
        for i in I: A[6 * x + i][6 * y + p[i]] = A[6 * y + p[i]][6 * x + i] = 1
    two = [[sum(A[u][w] * A[w][v] for w in range(24)) for v in range(24)] for u in range(24)]
    assert all(two[u][v] <= 1 and not (A[u][v] and two[u][v]) for u in range(24) for v in range(24) if u != v)       # no 4-cycle, no triangle
    free = [(u, v) for u in range(24) for v in range(u + 1, 24) if u // 6 != v // 6 and not A[u][v] and not two[u][v]]; F = set(free)
    sets = [s for s in itertools.product(range(6), range(6, 12), range(12, 18), range(18, 24)) if all(p in F for p in itertools.combinations(s, 2))]
    return free, sets
W = json.load(open(os.path.join(here, "..", "data", "degree7_weights.json"))); done, ok = set(), True
for key, w in W.items():
    x = tuple(tuple(map(int, key[i:i + 6])) for i in (0, 6, 12)); ok &= x in triples and orbit[x] not in done; done.add(orbit[x]); free, sets = system(*x)
    ok &= len(free) == len(w) == 108 and all(type(z) is int for z in w) and sum(w) > 0; v = dict(zip(free, w))
    ok &= all(sum(v[p] for p in itertools.combinations(s, 2)) <= 0 for s in sets)
rest = [k for k in range(len(sizes)) if k not in done]; ok &= len(rest) == 1; x = next(y for y in orbit if orbit[y] == rest[0]); free, sets = system(*x)
def split(left):
    if not left: return []
    p = min(left)
    for s in sets:
        z = set(itertools.combinations(s, 2))
        if p in z and z <= left:
            r = split(left - z)
            if r is not None: return [s] + r
    return None
part = split(set(free)); ok &= part is not None and len(part) == 18 and (len(triples), len(sizes), len(W)) == (101040, 203, 202)
print(f"{len(triples)} normalised triples in {len(sizes)} orbits of sizes", {s: sizes.count(s) for s in sorted(set(sizes))})
print(f"{len(W)} certificates for different orbits valid: {ok}; the remaining orbit has {len(sets)} sets and a partition into {len(part or [])}")
print("DEGREE 7 SECOND CHECK", "PASSED" if ok else "FAILED"); sys.exit(not ok)
