"""The sets Z of at most 8 residues modulo 25, one from every orbit of the maps y -> u*y + c (u prime to 5).

Prints one line "|Z| Z" for each of the 3682 orbits. The list is complete: for every size z the orbits together
have binomial(25, z) elements, which is asserted."""
from math import comb

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')
maps = [[(u*y + c) % 25 for y in range(25)] for u in range(25) if u % 5 for c in range(25)]; assert len(maps) == 500
R = [0]; print('0 -')
for z in range(1, 9):
    seen, out = set(), []
    for r in R:
        for y in range(25):
            s = r | 1 << y
            if s == r or s in seen: continue
            els = [i for i in range(25) if s >> i & 1]; orb = {sum(1 << m[i] for i in els) for m in maps}
            seen |= orb; out.append(min(orb))
    assert len(seen) == comb(25, z), (z, len(seen))
    R = out
    for r in R: print(z, ','.join(str(i) for i in range(25) if r >> i & 1))
