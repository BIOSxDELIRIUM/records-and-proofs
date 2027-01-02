#!/usr/bin/env python3
"""Decide a sample of arrays from scratch and compare with data/results.tsv: all twelve excluded arrays with --full,
the nine fast ones by default, and 25 arrays with a lattice. With --all: every array (about 1.5 CPU hours)."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact import drg, handshake, decide, verify
here = os.path.dirname(os.path.abspath(__file__))
res = dict(l.split('\t')[1:3] for l in open(os.path.join(here, '..', 'data', 'results.tsv')).read().split('\n') if l)
slow = {'{21,16,10,1;1,2,16,21}', '{78,77,65,8;1,13,70,78}', '{15,14,14,11;1,1,4,15}'}
arrays = {}
for line in open(os.path.join(here, '..', 'data', 'bcn_arrays.txt')):
    z = line.split()
    if len(z) >= 7:
        x = list(map(int, z[1:])); d = len(x) // 2
        arrays['{%s;%s}' % (','.join(map(str, x[:d])), ','.join(map(str, x[d:])))] = (x[:d], x[d:])
if '--all' in sys.argv:
    todo = sorted(res)
else:
    ex = [a for a in res if res[a] == '0' and ('--full' in sys.argv or a not in slow)]
    rnd = random.Random(7)
    todo = ex + rnd.sample(sorted(a for a in res if res[a] == '1' and sum(drg(*arrays[a])[1]) <= 1000), 25)
bad = 0
for a in todo:
    g = drg(*arrays[a]); ans, cert = decide(*g)
    if ans == 1:
        verify(g[0], g[1], cert)
    if str(ans) != res[a]:
        bad += 1; print('DIFFERENT', a, ans, res[a])
print('decided again: %d arrays, differences: %d' % (len(todo), bad))
sys.exit(1 if bad else 0)
