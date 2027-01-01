"""Produces data/degree7_weights.json (needs numpy and scipy). It uses the list of graphs from check/fractional7.py. The result is
verified independently by check/fractional7_second.py."""
import itertools, json, os, sys
import numpy as np
from scipy.optimize import linprog
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(here, "..", "check"))
from fractional7 import classes, graph, free_sets
out = {}
for a, b, c in classes():
    P, S = free_sets(graph(a, b, c)); ix = {p: i for i, p in enumerate(P)}; A = np.zeros((len(S), len(P)))
    for j, s in enumerate(S):
        for p in itertools.combinations(s, 2): A[j, ix[p]] = 1
    r = linprog(-np.ones(len(P)), A_ub=A, b_ub=np.zeros(len(S)), bounds=(-1, 1), method="highs")        # largest total weight
    if r.status == 0 and -r.fun > 1e-6:
        K = 1
        while True:
            w = [int(x) for x in np.floor(r.x * K + 1e-9)]
            if sum(w) > 0 and all(sum(w[ix[p]] for p in itertools.combinations(s, 2)) <= 0 for s in S): break
            K = K * 2 if K < 1 << 20 else sys.exit("no integral weights")
        out["".join(map(str, a + b + c))] = w
json.dump(out, open(os.path.join(here, "..", "data", "degree7_weights.json"), "w"), separators=(",", ":")); print("certificates:", len(out))
