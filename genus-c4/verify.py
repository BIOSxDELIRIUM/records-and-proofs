#!/usr/bin/env python3
"""python3 verify.py     reads rotations.txt, glues the surfaces and counts their faces: less than a second, standard library

A vertex is (layer 0..3, part 0..2, index 0..m-1). In a row of rotations.txt, which holds for every part, a digit is the neighbour with
this index in the next part, a letter the one with this index in the part after that (a = 0), and X, Y are the neighbours in the other
layers: X joins the layers 0-1 and 2-3, Y joins 1-2 and 3-0. In the odd layers the word is read backwards."""
import os
from collections import Counter

rows = {}
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rotations.txt')):
    if line.strip(): m, *words = line.split(); rows[int(m)] = words
for m, words in sorted(rows.items()):
    assert len(words) == m
    turn = {}
    for layer in range(4):
        for part in range(3):
            for i, word in enumerate(words):
                across = {'X': layer ^ 1, 'Y': 3 - layer}
                near = [(across[s], part, i) if s in across else (layer, (part + 1) % 3, int(s)) if s.isdigit() else (layer, (part + 2) % 3, ord(s) - 97) for s in (word if layer % 2 == 0 else word[::-1])]
                assert set(near) == {(l, part, i) for l in ((layer + 1) % 4, (layer - 1) % 4)} | {(layer, p, j) for p in range(3) if p != part for j in range(m)} and len(near) == 2 * m + 2
                turn[layer, part, i] = {a: near[(k + 1) % len(near)] for k, a in enumerate(near)}
    left = {(v, w) for v in turn for w in turn[v]}; E = len(left) // 2; V = len(turn); faces = Counter()
    seen = {(0, 0, 0)}; todo = [(0, 0, 0)]
    for v in todo: new = set(turn[v]) - seen; seen |= new; todo += new
    assert len(seen) == V == 12 * m and E == 12 * m * (m + 1)
    while left:
        start = d = next(iter(left)); size = 0
        while True:
            left.remove(d); size += 1; v, w = d; d = (w, turn[w][v])                              # along an edge, then on to the next one
            if d == start: break
        faces[size] += 1
    euler = V - E + sum(faces.values()); assert euler % 2 == 0
    genus = 1 - euler // 2; bound = -((-(4 * m * m - 5 * m + 2)) // 2)                            # 2m^2 - 5m/2 + 1, rounded up
    assert genus == bound; print(f'm = {m}: {faces[3]} triangles and {faces[4]} quadrangles, genus {genus} = the lower bound'); assert set(faces) == {3, 4}
print('ALL CHECKS PASSED')
