#!/usr/bin/env python3
"""Writes the certificates from the numerical optimality points (needs numpy).  NOT part of the proof: check.py
trusts nothing computed here.  usage: make_cert.py m n N point.npz out.json radius..."""
import json
import sys
import numpy as np

m, n, N = map(int, sys.argv[1:4])
d = np.load(sys.argv[4])
Q, lam = d['Q'], d['lam']                       # orthonormal frames (N, m, n), weights per pair i < j
bits, wbits = 60, 50
centre = [[[int(round(float(x) * 2 ** bits)) for x in Q[i, :, k]] for k in range(n)] for i in range(N)]
lam = lam / lam.sum()
assert lam.min() > 0
w = [int(round(float(x) * 2 ** wbits)) for x in lam]
w[int(np.argmax(w))] += 2 ** wbits - sum(w)
radii = []
for r in sys.argv[6:]:
    a, b = r.split('e-')
    radii.append([int(a), int(b)])
json.dump({'m': m, 'n': n, 'N': N, 'bits': bits, 'weight_bits': wbits, 'radii': radii, 'weights': w, 'centre': centre},
          open(sys.argv[5], 'w'), separators=(',', ':'))
