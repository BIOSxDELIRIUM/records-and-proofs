"""Theorem 6: a graph of girth 5 on 3250 vertices that contains a root with 57 neighbours and all their 57 * 56 further neighbours, where every
one of these 3192 leaves has degree 36.

The projective plane of order 49 is written as Z_2451 with a perfect difference set S of 50 elements: point i is on line j iff i + j is in S.
S consists of the exponents i with trace zero, g^i in the field with 7^6 elements. The residue classes modulo 43 are 43 disjoint subplanes of order 7.
Every claim used in the proof is checked here, and the finished graph is written to the file given as argument (default: not written)."""
import itertools, sys
p, N = 7, 49 * 49 + 49 + 1; ok = {}
def times(a, b, f):
    r = [0] * 11
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % p
    for d in range(10, 5, -1):
        if r[d]:
            c = r[d]
            for j in range(7): r[d - 6 + j] = (r[d - 6 + j] - c * f[j]) % p
    return tuple(r[:6])
def power(a, e, f):
    r = one
    while e:
        if e & 1: r = times(r, a, f)
        a = times(a, a, f); e >>= 1
    return r
one, g = (1, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0); order = p ** 6 - 1; primes = [2, 3, 19, 43]; m = order
for r in primes:
    while m % r == 0: m //= r
assert m == 1
for low in itertools.product(range(p), repeat=6):                                     # a polynomial of degree 6 with a primitive root
    f = low + (1,)
    if low[0] and power(g, order, f) == one and all(power(g, order // r, f) != one for r in primes): break
add = lambda *v: tuple(sum(c) % p for c in zip(*v)); S = []; x = one
for i in range(N):
    if add(x, power(x, p ** 2, f), power(x, p ** 4, f)) == (0,) * 6: S.append(i)
    x = times(x, g, f)
inS = set(S); ok["perfect difference set with 50 elements"] = len(S) == 50 and len({(a - b) % N for a in S for b in S if a != b}) == N - 1
points = [[(s - j) % N for s in S] for j in range(N)]; own = []
for j in range(N):
    c = [0] * 43
    for i in points[j]: c[i % 43] += 1
    if sorted(c) != [1] * 42 + [8]: sys.exit("a line does not meet the 43 classes in 8, 1, ..., 1 points")
    own.append(c.index(8))
ok["every line meets one class in 8 points and the others in 1"] = True
gone = set(range(15)); P = {i for i in range(N) if i % 43 not in gone}; L = [j for j in range(N) if own[j] not in gone]
ok["28 * 57 points and lines remain, 35 points on each line"] = len(P) == len(L) == 28 * 57 and all(sum(i in P for i in points[j]) == 35 for j in L)
B, M = [i for i in range(N) if i % 43 == 0], [j for j in range(N) if own[j] == 0]; match = {}        # points and lines of one removed subplane
on = {i: [j for j in M if (i + j) % N in inS] for i in B}
def augment(i, seen):
    for j in on[i]:
        if j not in seen:
            seen.add(j)
            if j not in match or augment(match[j], seen): match[j] = i; return True
    return False
ok["57 points and lines, a bijection point -> line through it"] = len(M) == 57 and all(augment(i, set()) for i in B)
line = {i: j for j, i in match.items()}; name = {"root": 0}; edges = []
for k, i in enumerate(B): name["b", i] = k + 1; edges.append((0, k + 1))
for i in B:
    leaves = [("p", x) for x in points[line[i]] if x in P] + [("l", j) for j in L if (i + j) % N in inS]
    if len(leaves) != 56: sys.exit("a branch does not have 56 leaves")
    for z in leaves:
        if z in name: sys.exit("a leaf in two branches")
        name[z] = len(name); edges.append((name["b", i], name[z]))
ok["57 branches with 56 leaves each"] = len(name) == 3250
edges += [(name["p", x], name["l", j]) for j in L for x in points[j] if x in P]; edges = sorted((min(e), max(e)) for e in edges); deg = [0] * 3250
for a, b in edges: deg[a] += 1; deg[b] += 1
ok["59109 edges; degree 57 for the root and its neighbours, 36 for the leaves"] = len(set(edges)) == 59109 and deg[:58] == [57] * 58 and set(deg[58:]) == {36}
if len(sys.argv) > 1: open(sys.argv[1], "w").write(f"3250 {len(edges)}\n" + "".join(f"{a} {b}\n" for a, b in edges))
for k, v in ok.items(): print("ok  " if v else "FAIL", k)
print("SUBPLANE CONSTRUCTION", "PASSED" if all(ok.values()) else "FAILED"); sys.exit(not all(ok.values()))
