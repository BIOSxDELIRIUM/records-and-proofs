#!/usr/bin/env python3
"""Independent Python verifier + negative controls for Kts15K22T0.lean and all 17 t1_certs/orb*.lean files."""
import ast
import re
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent

def p_idx(a, b):
    x, y = (a, b) if a < b else (b, a)
    return x * (29 - x) // 2 + (y - x - 1)

def p_used(lo, hi, a, b):
    if a == b or a >= 15 or b >= 15:
        return True
    idx = p_idx(a, b)
    return bool((lo & (1 << idx)) if idx < 53 else (hi & (1 << (idx - 53))))

def p_set(lo, hi, a, b):
    idx = p_idx(a, b)
    return (lo | (1 << idx), hi) if idx < 53 else (lo, hi | (1 << (idx - 53)))

def add_tri(lo, hi, a, b, c):
    lo, hi = p_set(lo, hi, a, b)
    lo, hi = p_set(lo, hi, a, c)
    return p_set(lo, hi, b, c)

def uniq_n(lo, hi, u, v):
    found = None
    for w in range(14, -1, -1):
        if w == u or w == v or p_used(lo, hi, u, w) or p_used(lo, hi, v, w):
            continue
        if found is None:
            found = w
        else:
            return None
    return found

def no_comm(lo, hi, u, v):
    return all(w == u or w == v or p_used(lo, hi, u, w) or p_used(lo, hi, v, w) for w in range(15))

def tri_mask(a, b, c):
    return (1 << a) | (1 << b) | (1 << c)

def avail_d(days, fm):
    return [d for d, m in enumerate(days) if (m & fm) == 0]

def vpairs(lo, hi, dm, u):
    return [(b, c) for b in range(15) if b != u and not (dm & (1 << b)) and not p_used(lo, hi, u, b)
                   for c in range(b + 1, 15) if c != u and not (dm & (1 << c)) and not p_used(lo, hi, u, c) and not p_used(lo, hi, b, c)]

def has_zero_pc(blks, t):
    if t not in blks:
        return False
    tm = tri_mask(*t)
    cands = [u for u in blks if (tri_mask(*u) & tm) == 0]
    def cc(used, i):
        if used == 32767:
            return True
        if i == len(cands):
            return False
        um = tri_mask(*cands[i])
        return ((used & um) == 0 and cc(used | um, i + 1)) or cc(used, i + 1)
    return not cc(tm, 0)

def parse_cert(s):
    ps = s.replace('(.dp ', '("dp",').replace('(.cf ', '("cf",').replace('(.nd ', '("nd",').replace('(.ds ', '("ds",')
    ps = ps.replace('(.ud ', '("ud",').replace('(.bd ', '("bd",').replace('(.us ', '("us",').replace('(.bs ', '("bs",').replace('(.lf ', '("lf",')
    ps = re.sub(r'(\d+|\])\s+\(', r'\1,(', ps)
    ps = re.sub(r'(\d)\s+(\d)', r'\1,\2', ps)
    ps = re.sub(r'(\d)\s+(\d)', r'\1,\2', ps)
    ps = re.sub(r'(\d)\s+\[', r'\1,[', ps)
    return ast.literal_eval(ps)

def chk(t2_list, lo, hi, days, blks, c):
    tag = c[0]
    if tag == 'dp':
        u, v = c[1], c[2]
        return u < v < 15 and not p_used(lo, hi, u, v) and no_comm(lo, hi, u, v)
    if tag == 'cf':
        u1, v1, w1, u2, v2, w2 = c[1:7]
        return (u1 < v1 < 15 and not p_used(lo, hi, u1, v1) and uniq_n(lo, hi, u1, v1) == w1 and
                u2 < v2 < 15 and not p_used(lo, hi, u2, v2) and uniq_n(lo, hi, u2, v2) == w2 and
                len({u1, v1, w1} & {u2, v2, w2}) == 2)
    if tag == 'nd':
        u, v, w = c[1:4]
        return u < v < 15 and not p_used(lo, hi, u, v) and uniq_n(lo, hi, u, v) == w and not avail_d(days, tri_mask(u, v, w))
    if tag == 'ds':
        d, u = c[1:3]
        return d < 7 and u < 15 and not (days[d] & (1 << u)) and not vpairs(lo, hi, days[d], u)
    if tag == 'ud':
        u, v, w, d, sub = c[1:6]
        if not (u < v < 15 and not p_used(lo, hi, u, v) and uniq_n(lo, hi, u, v) == w and avail_d(days, tri_mask(u, v, w)) == [d]):
            return False
        lo2, hi2 = add_tri(lo, hi, u, v, w)
        ds2 = list(days); ds2[d] |= tri_mask(u, v, w)
        return chk(t2_list, lo2, hi2, ds2, [tuple(sorted((u, v, w)))] + blks, sub)
    if tag == 'bd':
        u, v, w, kids = c[1:5]
        if not (u < v < 15 and not p_used(lo, hi, u, v) and uniq_n(lo, hi, u, v) == w and avail_d(days, tri_mask(u, v, w)) == [k[0] for k in kids]):
            return False
        for d, sub in kids:
            lo2, hi2 = add_tri(lo, hi, u, v, w)
            ds2 = list(days); ds2[d] |= tri_mask(u, v, w)
            if not chk(t2_list, lo2, hi2, ds2, [tuple(sorted((u, v, w)))] + blks, sub):
                return False
        return True
    if tag == 'us':
        d, u, b, cc, sub = c[1:6]
        if not (d < 7 and u < 15 and not (days[d] & (1 << u)) and vpairs(lo, hi, days[d], u) == [(b, cc)]):
            return False
        lo2, hi2 = add_tri(lo, hi, u, b, cc)
        ds2 = list(days); ds2[d] |= tri_mask(u, b, cc)
        return chk(t2_list, lo2, hi2, ds2, [tuple(sorted((u, b, cc)))] + blks, sub)
    if tag == 'bs':
        d, u, kids = c[1:4]
        if not (d < 7 and u < 15 and not (days[d] & (1 << u)) and vpairs(lo, hi, days[d], u) == [(k[0], k[1]) for k in kids]):
            return False
        for b, cc, sub in kids:
            lo2, hi2 = add_tri(lo, hi, u, b, cc)
            ds2 = list(days); ds2[d] |= tri_mask(u, b, cc)
            if not chk(t2_list, lo2, hi2, ds2, [tuple(sorted((u, b, cc)))] + blks, sub):
                return False
        return True
    if tag == 'lf':
        bbs = c[1]
        return (lo == 9007199254740991 and hi == 4503599627370495 and len(blks) == 29 and len(bbs) == len(t2_list) and
                all(has_zero_pc(t2 + blks, bt) for t2, bt in zip(t2_list, bbs)))
    return False

def count_leaves(c):
    t = c[0]
    if t in ('dp', 'cf', 'nd', 'ds'): return (1, 0)
    if t == 'lf': return (0, 1)
    if t in ('ud', 'us'): return count_leaves(c[-1])
    if t == 'bd':
        f = k = 0
        for _, sub in c[4]:
            df, dk = count_leaves(sub); f += df; k += dk
        return (f, k)
    if t == 'bs':
        f = k = 0
        for _, _, sub in c[3]:
            df, dk = count_leaves(sub); f += df; k += dk
        return (f, k)
    return (0, 0)

def main():
    sys.setrecursionlimit(2000)
    # 1. Verify Trade #0 (38 configs)
    t0_1 = [(0,1,4),(0,2,5),(0,3,6),(1,2,6),(1,3,5),(2,3,4)]
    t0_2 = [[(0,1,5),(0,2,6),(0,3,4),(1,2,4),(1,3,6),(2,3,5)],
            [(0,1,6),(0,2,4),(0,3,5),(1,2,5),(1,3,4),(2,3,6)]]
    txt0 = (BASE / "Kts15K22T0.lean").read_text()
    m0 = re.findall(r'def cert(\d+) : Cert := (.*)\ntheorem t0_cfg\1_unsat : checkCert t0_1 t0_2 (\d+) (\d+) (\[.*?\]) (\[.*?\])', txt0)
    assert len(m0) == 38, len(m0)
    f0_tot = k0_tot = 0
    first_cert = None
    for idx, s, lo, hi, days, f0 in m0:
        cert = parse_cert(s)
        lo_i, hi_i, ds_l, f0_l = int(lo), int(hi), ast.literal_eval(days), ast.literal_eval(f0)
        # Independently verify init mask matches t0_1 + f0 and days!
        ml, mh = 0, 0
        for tri in t0_1 + f0_l:
            ml, mh = add_tri(ml, mh, *tri)
        assert (ml, mh) == (lo_i, hi_i), f"T0 init mask mismatch cfg{idx}"
        assert chk(t0_2, lo_i, hi_i, ds_l, f0_l, cert), f"T0 FAIL cfg{idx}"
        if first_cert is None:
            first_cert = (lo_i, hi_i, ds_l, f0_l, cert)
        df, dk = count_leaves(cert); f0_tot += df; k0_tot += dk
    print(f"Trade #0: 38/38 configs PASS (fail_leaves={f0_tot}, k1_leaves={k0_tot})")

    # Negative control: drop 1 branch from root of cert0 -> MUST fail!
    lo_i, hi_i, ds_l, f0_l, c0 = first_cert
    assert c0[0] in ('bs', 'bd')
    bad_c0 = (c0[0],) + c0[1:-1] + (c0[-1][1:],)
    assert not chk(t0_2, lo_i, hi_i, ds_l, f0_l, bad_c0), "Neg control dropped branch passed!"
    # Negative control: fake deadPair on root -> MUST fail!
    assert not chk(t0_2, lo_i, hi_i, ds_l, f0_l, ('dp', 0, 1)), "Neg control fake dp passed!"

    # 2. Verify Trade #1 (17 orbits, 1792 configs)
    t1_1 = [(0,2,3),(0,4,5),(0,6,7),(1,2,4),(1,3,6),(1,5,7)]
    t1_2 = [[(0,2,4),(0,3,6),(0,5,7),(1,2,3),(1,4,5),(1,6,7)]]
    n1 = f1_tot = k1_tot = 0
    for oi in range(17):
        txt = (BASE / "t1_certs" / f"orb{oi:02d}.lean").read_text()
        f0_m = re.search(r'def f0 : List Triple := (\[.*?\])', txt)
        f0_l = ast.literal_eval(f0_m.group(1))
        ms = re.findall(r'def c(\d+) : Cert := (.*)\ntheorem t\1_ok : checkCert t1_1 t1_2 (\d+) (\d+) (\[.*?\]) f0 c\1 = true', txt)
        assert len(ms) > 0, f"orb{oi:02d} empty"
        for idx, s, lo, hi, days in ms:
            cert = parse_cert(s)
            lo_i, hi_i, ds_l = int(lo), int(hi), ast.literal_eval(days)
            ml, mh = 0, 0
            for tri in t1_1 + f0_l:
                ml, mh = add_tri(ml, mh, *tri)
            assert (ml, mh) == (lo_i, hi_i), f"T1 init mask mismatch orb{oi} c{idx}"
            assert chk(t1_2, lo_i, hi_i, ds_l, f0_l, cert), f"T1 FAIL orb{oi} c{idx}"
            df, dk = count_leaves(cert); f1_tot += df; k1_tot += dk
            n1 += 1
    assert n1 == 1792, n1
    print(f"Trade #1: {n1}/1792 configs across 17 orbits PASS (fail_leaves={f1_tot}, k1_leaves={k1_tot})")
    print("Negative controls: 2/2 rejected (dropped branch, fake deadPair).")

if __name__ == "__main__":
    main()
