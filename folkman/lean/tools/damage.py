#!/usr/bin/env python3
"""Control: the kernel must accept a damaged refutation only if it is still a refutation. Lean computes the derived clauses from the
hints, so a changed hint can give another correct step; the judge here is a second checker, written with sets of literals.
The kernel may
also refuse a correct step in which a hint gives nothing new. Run in the project after 'lake build': python3 tools/damage.py"""
import os, random, subprocess, shutil, sys, tempfile
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
A = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
rnd = random.Random(1)
sys.path.insert(0, root + "/tools")
import export as X
g = X.V.Join(3, 5, 8, 2)


def valid(head, st):
    """The same meaning as in Lean, computed in another way."""
    t = tuple(map(int, head[0].split()[1:]))
    names = {d: c for d, c in zip(X.descriptors(g, t), g.normal(t))}
    cl = [None] * 64
    for l in open(root + "/Folkman/data/K8/glob.txt").read().split("\n")[1:-1]:
        w = l.split()
        e = [g.ix[p] for p in X.itertools.combinations(map(int, w[1:]), 2)]
        cl.append({1, -1} if w[0] == "p" else {-x for x in e} if w[0] == "r" else set(e))
    for l in head[1:-1]:
        w = l.split()
        d = (w[0],) + tuple(map(int, w[1:]))
        if d not in names:
            return None                                         # a name without a meaning for these class sizes
        cl.append(set(names[d]))
    for h in st:
        cs = [cl[len(cl) - x] for x in h]
        if any(c is None for c in cs):
            return False
        r = set(cs[-1])                                         # resolve from the end
        for c in reversed(cs[:-1]):
            p = {x for x in r if -x in c}
            r = (r - p) | {x for x in c if -x not in p}
        true, done = {-x for x in r}, False                     # and check by propagation from the start
        for c in cs:
            left = [x for x in c if -x not in true]
            if len(left) != 1:
                done = not left
                break
            true.add(left[0])
        if not done:
            return False
        cl.append(r)
    return not cl[-1]


def cases():
    out, cur = [], []
    for l in open(root + "/Folkman/data/K8/part2.txt"):
        cur.append(l.rstrip("\n"))
        if l == "e\n":
            out.append(cur)
            cur = []
    return [c for c in out if sum(map(len, c)) > 1500]


def steps(c):
    s = c.index("s")
    r, h, x, sh = [], [], 0, 0
    for ch in "".join(c[s + 1:-1]):
        v = A.index(ch)
        x |= (v & 31) << sh
        sh += 5
        if v < 32:
            if x:
                h.append(x)
            else:
                r.append(h)
                h = []
            x = sh = 0
    return c[:s + 1], r


def enc(x):
    s = ""
    while x >= 32:
        s += A[32 + (x & 31)]
        x >>= 5
    return s + A[x]


def run(name, change):
    head, st = steps(rnd.choice(cases()))
    change(head, st)
    d = tempfile.mkdtemp()
    os.mkdir(d + "/K8")
    shutil.copy(root + "/Folkman/data/K8/glob.txt", d + "/K8/glob.txt")
    with open(d + "/K8/part2.txt", "w") as f:
        f.write("\n".join(head + ["".join("".join(map(enc, h)) + "A" for h in st), "e"]) + "\n")
    with open(d + "/T.lean", "w") as f:
        f.write('module\npublic import Folkman.K8.Clauses\npublic section\nnamespace Folkman.K8\nfolkman_refute 3 5 8 2 "K8" 2\nend Folkman.K8\n')
    r = subprocess.run(["lake", "env", "lean", d + "/T.lean"], cwd=root, capture_output=True, text=True)
    want = valid(head, st)
    got = r.returncode == 0
    print("%-22s second checker: %-8s kernel: %s" % (name, {True: "valid", False: "invalid", None: "invalid"}[want], "accepted" if got else "refused"), flush=True)
    return got, bool(want)


def drop(head, st):
    long = [h for h in st if len(h) > 3]
    h = rnd.choice(long)
    del h[rnd.randrange(len(h))]


def shift(head, st):
    h = rnd.choice(st)
    h[rnd.randrange(len(h))] += 1


def last(head, st):
    st.pop()


def size(head, st):
    t = head[0].split()
    i = next(i for i in range(1, len(t)) if t[i] != "0")
    j = 1 + i % (len(t) - 1)
    t[i], t[j] = str(int(t[i]) - 1), str(int(t[j]) + 1)
    head[0] = " ".join(t)


res = [run("no change", lambda head, st: None)]
for n, f in (("one hint left out", drop), ("one hint changed", shift), ("last step left out", last), ("other class sizes", size)):
    res += [run(n, f) for _ in range(1 if f in (last, size) else 6)]
print("AS EXPECTED" if res[0] == (True, True) and all(b for a, b in res if a) and not all(a for a, b in res[1:]) else "UNEXPECTED")
