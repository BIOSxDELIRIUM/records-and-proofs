#!/usr/bin/env python3
"""Six points of the plane are determined by their twenty triangles. Exact computation; needs the computer algebra system Singular.

    python3 plane6.py flat 6 200              200 random pairs on 6 cores, seconds
    python3 plane6.py flat 6                  all 26,893 pairs, about twelve minutes

The list itself, from scratch (the results are in this folder):

    c++ -O2 -std=c++17 -pthread enumerate.cpp -o enumerate && ./enumerate 6 8 > all.txt       64,296 pairs, minutes; here as all.txt.gz
    python3 plane6.py five 8                  which patterns on FIVE points can be flat: 283 of 1,299 cannot   -> five.txt
    python3 plane6.py sieve all.txt.gz        drops the pairs in which some five points cannot be flat         -> pairs.txt.gz
    python3 plane6.py sample all.txt.gz 500 1    looks for partners of 500 random patterns in another way and asks whether the list has them

A pattern says which of the 15 distances of six points are equal; it is written as a word of 15 letters for the pairs 01 02 12 03 13 23 04 14 ... 45.
Two different patterns with the same triangles are a pair. If two sets of six points in the plane have the same triangles and are not congruent, their
patterns with their lengths form such a pair. So it is enough to show for every pair: no lengths, all different and none zero, make both patterns flat.

A pattern is flat only if its Gram matrix has rank two, so that all its 3 x 3 minors are zero. These are polynomial equations in the squared lengths. `flat` computes
a Groebner basis over the rationals only up to degree 3, 4, 5, ... and at once strikes out of every polynomial the factors that cannot be zero: a length,
or a difference of two lengths. (The difference of the same minor of the two patterns usually has such a factor, and the
quadratic polynomial that is left settles most pairs at once.) Everything derived this way vanishes on every solution, so if nothing but such factors is left of some polynomial, there
is no solution, not even in complex numbers. The basis need not be complete for that. Where this does not end, the same factors are divided out of the
whole ideal (saturation)."""
import collections, functools, gzip, itertools as I, os, random, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__)); LETTERS = "0123456789abcdef"
edges = lambda n: [(i, j) for j in range(1, n) for i in range(j)]
def tables(n):
    PA = edges(n); ix = {}
    for k, (i, j) in enumerate(PA): ix[i, j] = ix[j, i] = k
    return PA, ix, [tuple(ix[p[i], p[j]] for i, j in PA) for p in I.permutations(range(n))]
def lines(name): return [l.split() for l in (gzip.open(name, "rt") if name.endswith(".gz") else open(name))]
def rename(w): d = {}; return tuple(d.setdefault(c, len(d)) for c in w)
def word(w): return "".join(LETTERS[c] for c in w)

SINGULAR = '''LIB "elim.lib"; option(redSB); option(redTail);
proc bad(poly f) { if (deg(f)!=1) { return(0); } if (size(f)==1) { return(1); } if (size(f)==2) { if (leadcoef(f[1])+leadcoef(f[2])==0) { return(1); } } return(0); }
proc strike(ideal i) { int j,m; ideal r; poly p; list F; for (j=1;j<=ncols(i);j++) { if (i[j]!=0) { F=factorize(i[j]); p=1; for (m=1;m<=ncols(F[1]);m++) { if (deg(F[1][m])>0) { if (bad(F[1][m])==0) { p=p*F[1][m]; } } } if (p==1) { return(ideal(1)); } r=r+ideal(p); } } return(interred(r)); }
proc satx(ideal i, ideal j) { def s=sat(i,j); if (typeof(s)=="list") { return(s[1]); } return(s); }  // sat() gives a list up to Singular 4.2, an ideal from 4.3
proc saturate(ideal i) { int a,b; for (a=1;a<=nvars(basering);a++) { i=std(satx(i,ideal(var(a)))); if (reduce(1,i)==0) { return(i); } for (b=1;b<a;b++) { i=std(satx(i,ideal(var(a)-var(b)))); if (reduce(1,i)==0) { return(i); } } } return(i); }
proc work(ideal i, string name) { ideal o; int n,d; i=strike(i);
 for (d=3;d<=14;d++) { for (n=1;n<=6;n++) { if (i[1]==1) { print(name+" no"); return(); } degBound=d; o=std(i); degBound=0; o=strike(o); if (o[1]==1) { print(name+" no"); return(); } if (size(o)==size(i)) { if (size(reduce(o,std(i),1))==0) { i=o; break; } } i=o; } }
 i=saturate(std(i)); if (reduce(1,i)==0) { print(name+" no"); } else { print(name+" POSSIBLE "+string(dim(i))+" "+string(i)); } }
'''
def determinants(w, n):
    """Gram determinants of every four points, then all other 3 x 3 minors of the Gram matrix at point 0, as text for Singular"""
    PA = edges(n); m = {}
    for (i, j), c in zip(PA, w): m[i, j] = m[j, i] = f"x({LETTERS.index(c) + 1})"
    g = lambda z, i, j: f"2*{m[z, i]}" if i == j else f"{m[z, i]}+{m[z, j]}-{m[i, j]}"
    det = lambda z, rows, cols: f"det(matrix(ideal({','.join(g(z, i, j) for i in rows for j in cols)}),3,3))"; T = list(I.combinations(range(1, n), 3))
    return [det(z, t, t) for z, *t in I.combinations(range(n), 4)] + [det(0, a, b) for a, b in I.combinations(T, 2)]
def decide(words, n, seconds):
    """'no' if no lengths, all different and none zero, make all these patterns flat"""
    k = len(set(words[0])); D = [determinants(w, n) for w in words]; P = [p for d in D for p in d]; name = " ".join(words)
    if len(D) == 2: P = [f"{p}-{q}" for p, q in zip(*D) if p != q] + P          # where two lengths change places the difference has their difference as a factor
    text = SINGULAR + f'ring r=0,(x(1..{k})),dp; ideal i={",".join(dict.fromkeys(P))}; work(i,"{name}");\nquit;\n'
    try: o = subprocess.run(["Singular", "-q"], input=text, capture_output=True, text=True, timeout=seconds).stdout
    except subprocess.TimeoutExpired: return "TIME"
    m = re.search(re.escape(name) + r"\s+(no|POSSIBLE[^\n]*)", re.sub(r"\n(?=\S)", "\n", o)); return m[1] if m else "ERROR " + o[-200:]

def patterns5():
    """all patterns of equal distances on five points up to renaming, grown point by point"""
    level = {()}
    for v in range(1, 5):
        m = v * (v + 1) // 2; Q = [p[:m] for p in tables(v + 1)[2]]; new = set()
        for w in level:
            stack = [(w, max(w, default=-1) + 1)]
            while stack:
                u, k = stack.pop()
                if len(u) < m: stack += [(u + (c,), max(k, c + 1)) for c in range(k + 1)]
                else: new.add(min(rename([u[i] for i in p]) for p in Q))
        level = new
    return sorted(level)
def five(cores):
    # Nine or ten different lengths: seven degrees of freedom leave room, such patterns are not even asked.
    W = [word(w) for w in patterns5()]; ask = [w for w in W if len(set(w)) <= 8]; print(len(W), "patterns,", len(ask), "to decide")
    with ThreadPoolExecutor(cores) as ex: R = dict(zip(ask, ex.map(lambda w: decide([w], 5, 600), ask)))
    with open(os.path.join(HERE, "five.txt"), "w") as f: f.write("".join(f"{w} {'cannot' if R.get(w) == 'no' else 'can' if R.get(w, 'POSSIBLE')[:4] == 'POSS' else R[w]}\n" for w in W))
    print("cannot be flat:", sum(r == "no" for r in R.values()), "| undecided:", sum(r[:2] not in ("no", "PO") for r in R.values()))
def sieve(name):
    net = {l.split()[0] for l in open(os.path.join(HERE, "five.txt")) if l.split()[1] == "cannot"}; P5 = tables(5)[2]; ix6 = tables(6)[1]
    sub = [[ix6[s[i], s[j]] for i, j in edges(5)] for s in I.combinations(range(6), 5)]
    least = functools.lru_cache(None)(lambda w: word(min(rename([w[i] for i in p]) for p in P5))); can = functools.lru_cache(None)(lambda w: all(least(rename([w[i] for i in s])) not in net for s in sub))
    L = lines(name); keep = [(a, b) for a, b in L if can(a) and can(b)]
    with gzip.open(os.path.join(HERE, "pairs.txt.gz"), "wt") as f: f.write("".join(f"{a} {b}\n" for a, b in keep))
    print(len(L), "pairs,", len(keep), "left")
def flat(cores, count):
    L = lines(os.path.join(HERE, "pairs.txt.gz")); todo = random.sample(L, count) if count else L; bad = 0; t = time.time()
    with ThreadPoolExecutor(cores) as ex:
        for n, (p, r) in enumerate(zip(todo, ex.map(lambda p: decide(p, 6, 3600), todo)), 1):
            if r != "no": bad += 1; print(*p, r[:200], flush=True)
            if n % 1000 == 0: print(n, "done", f"{time.time() - t:.0f} s", flush=True)
    print(f"{len(todo)} of {len(L)} pairs, not excluded: {bad}. " + ("ALL EXCLUDED" if not bad else "FAILED")); sys.exit(bool(bad))

def sample(name, count, seed):
    """another way to the same list: random patterns, and all their partners found point by point"""
    R = random.Random(seed); PA, ix, PE = tables(6); TR = [(ix[a, b], ix[a, c], ix[b, c]) for a, b, c in I.combinations(range(6), 3)]; num = lambda s: tuple(LETTERS.index(c) for c in s)
    deck = lambda w: collections.Counter(tuple(sorted((w[a], w[b], w[c]))) for a, b, c in TR); key = lambda w: (tuple(sorted(collections.Counter(w).values())), tuple(sorted(deck(w).values())))
    def plain(w):                                                        # the two obvious conditions of the plane
        if any(len({w[ix[i, j]] for i, j in I.combinations(q, 2)}) == 1 for q in I.combinations(range(6), 4)): return False
        return all(max(collections.Counter((w[ix[u, z]], w[ix[v, z]]) for z in range(6) if z not in (u, v)).values()) <= 2 for u, v in I.combinations(range(6), 2))
    @functools.lru_cache(None)
    def least(a, b):
        best = None
        for x, y in ((a, b), (b, a)):
            m = min(rename([x[e] for e in p]) for p in PE)
            for p in PE:
                s = {}
                if tuple(s.setdefault(x[e], len(s)) for e in p) == m: z = (m, min(tuple(s[y[e]] for e in q) for q in PE)); best = z if best is None or z < best else best
        return best
    def partners(w):
        D, out, left, d = deck(w), set(), collections.Counter(w), [None] * 15
        def put(v, k):
            if v == 6: out.add(tuple(d)); return
            if k == v: return put(v + 1, 0)
            for c in list(left):
                if not left[c]: continue
                used = []; d[ix[k, v]] = c
                for i in range(k):
                    t = tuple(sorted((d[ix[i, k]], d[ix[i, v]], c)))
                    if D[t] <= 0: break
                    D[t] -= 1; used.append(t)
                else: left[c] -= 1; put(v, k + 1); left[c] += 1
                for t in used: D[t] += 1
        put(1, 0); return out
    S = sorted(map(tuple, lines(name))); known = collections.defaultdict(list); rich = [p for p in S if len(set(p[0])) >= 5]; asked = found = 0; missing = []
    for p in S: known[key(num(p[0]))].append(p)
    while asked < count:
        if R.random() < .4: w = [R.randrange(R.choice((5, 6, 7, 8, 9))) for _ in PA]
        else:                                                            # a neighbour of a pattern of the list: points shuffled, up to two distances changed
            x = num(R.choice(rich)[R.randrange(2)]); w = [x[e] for e in R.choice(PE)]
            for _ in range(R.choice((0, 0, 1, 1, 2))): w[R.randrange(15)] = R.randrange(max(w) + 1)
        w = rename(w)
        if len(set(w)) < 5 or not plain(w): continue
        asked += 1; done = {tuple(w[e] for e in p) for p in PE}
        for m in partners(w):
            if m in done or not plain(m): continue
            done |= {tuple(m[e] for e in p) for p in PE}; found += 1; c = least(w, m)
            if not any(least(num(a), num(b)) == c for a, b in known[key(w)]): missing.append((word(w), word(m)))
    print(f"{asked} random patterns, {found} pairs found, missing from the list: {len(missing)}", missing[:3]); sys.exit(bool(missing))

if __name__ == "__main__":
    a = sys.argv[1:] or ["help"]
    if a[0] == "five": five(int(a[1]) if a[1:] else 8)
    elif a[0] == "sieve": sieve(a[1])
    elif a[0] == "flat": flat(int(a[1]) if a[1:] else 8, int(a[2]) if a[2:] else 0)
    elif a[0] == "sample": sample(a[1], int(a[2]), int(a[3]) if a[3:] else 1)
    else: print(__doc__)
