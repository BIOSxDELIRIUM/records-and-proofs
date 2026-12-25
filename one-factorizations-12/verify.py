#!/usr/bin/env python3
"""python3 verify.py          the arithmetic: Burnside's lemma on the fixed-point numbers of counts.json, the published values, a second (instant)
   python3 verify.py --run    first recounts every fixed-point number from the definition with recount.cpp (needs a C++17 compiler, about 2 minutes on one core)"""
import json, math, os, re, subprocess, sys, tempfile
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
D = {int(r): v for r, v in json.load(open(os.path.join(HERE, 'counts.json')))['degrees'].items()}
KNOWN = {2: 4, 3: 157, 4: 32741, 5: 5122910, 6: 298222859, 10: 5794885778, 11: 526915620}    # Dinitz, Garnick, McKay 1994; Kaski, Ostergard 2005


def centralizer(cycles):
    z = 1
    for length, k in Counter(cycles).items(): z *= length ** k * math.factorial(k)
    return z


def main():
    if '--run' in sys.argv:
        with tempfile.TemporaryDirectory() as t:
            subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17', '-o', t + '/recount', os.path.join(HERE, 'recount.cpp')], check=True)
            out = subprocess.run([t + '/recount', '12', ','.join(map(str, sorted(D)))], check=True, capture_output=True, text=True).stdout
        seen = {}
        for line in out.splitlines():
            if m := re.match(r'=== r = (\d+): graphs (\d+), N_lab = (\d+), N_iso = (\d+)', line): seen[int(m[1])] = dict(graphs=int(m[2]), labelled=int(m[3]), classes=int(m[4]), fix={})
            if m := re.match(r'\s+FIX r=(\d+) \[(.*?)\] = (\d+)', line): seen[int(m[1])]['fix'][m[2].replace(', ', '+')] = int(m[3])
        assert seen == D, 'the recount differs from counts.json'
        print(f'recounted from the definition: {sum(len(v["fix"]) for v in seen.values())} fixed-point numbers, all as in counts.json')
    for r, v in sorted(D.items()):
        total = 0
        for name, fixed in v['fix'].items():
            cycles = list(map(int, name.split('+'))); assert sum(cycles) == 12
            total += math.factorial(12) // centralizer(cycles) * fixed
        assert total % math.factorial(12) == 0 and total // math.factorial(12) == v['classes'], r
        assert v['fix']['+'.join(['1'] * 12)] == v['labelled']
        assert KNOWN.get(r, v['classes']) == v['classes'], r
        print(f'r = {r:2d}: {v["classes"]:>14,} classes, {v["labelled"]:>26,} labelled' + ('   as published' if r in KNOWN else '   new'))
    print('ALL CHECKS PASSED')


if __name__ == '__main__': main()
