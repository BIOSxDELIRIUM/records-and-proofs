#!/usr/bin/env python3
"""Verify every certificate in data/certificates.jsonl with exact.verify (our checker; check_certs.py is the independent one)."""
import sys, os, json
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact import drg, verify
n = 0
for line in open(sys.argv[1]):
    x = json.loads(line); b, c = x['array'].strip('{}').split(';')
    P, m = drg(list(map(int, b.split(','))), list(map(int, c.split(','))))
    cert = {'D': x['D']}
    for p, parts in x['lattices'].items():
        cert[int(p)] = [(pc['tags'], [Fr(v) for v in pc['norms']], [[Fr(v) for v in row] for row in pc['basis']],
                         [Fr(v) for v in pc['j']] if pc['j'] else None) for pc in parts]
    verify(P, m, cert); n += 1
print('certificates verified:', n)
