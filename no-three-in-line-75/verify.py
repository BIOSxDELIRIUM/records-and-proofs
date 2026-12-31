"""Decode the Bielefeld one-line format and check every unordered triple."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
from hashlib import sha256
import json,sys

alphabet="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz#$%&@?!()[]<>{}=*+|-/~^_:;,."
def decode(code):
    assert code[0] in '.:/-ocx+*' and len(code)%2==1 and len(code)>=5
    n=len(code)//2
    points=[(alphabet.index(c),i//2) for i,c in enumerate(code[1:])]
    return n,points

def verify(n,points):
    assert len(points)==2*n==len(set(points))
    for axis in (0,1):
        counts=Counter(p[axis] for p in points)
        assert sorted(counts.items())==[(k,2) for k in range(n)]
    tested=0
    for (a,b),(c,d),(e,f) in combinations(points,3):
        if (c-a)*(f-b)==(e-a)*(d-b):
            raise ValueError(f"collinear triple {(a,b),(c,d),(e,f)}")
        tested+=1
    assert tested==comb(2*n,3)
    return tested

if __name__=='__main__':
    base = Path(__file__).resolve().parent / 'data'
    code = (base / 'n75.enc').read_text('ascii').strip()
    n, pts = decode(code)
    triples = verify(n, pts)
    normalized = sorted(pts)
    expected_json = json.dumps({'points': normalized}, separators=(',', ':')) + '\n'
    expected_txt = ''.join(f'{x} {y}\n' for x, y in normalized)
    json_path = base / f'n{n}.json'
    txt_path = base / f'n{n}.txt'
    assert json_path.read_text('utf-8') == expected_json, 'data/n75.json mismatch'
    assert txt_path.read_text('utf-8') == expected_txt, 'data/n75.txt mismatch'
    print(f'n{n}', code[0], len(pts), 'triples', triples, 'conflicts', 0, 'json-sha256', sha256(json_path.read_bytes()).hexdigest(), flush=True)
