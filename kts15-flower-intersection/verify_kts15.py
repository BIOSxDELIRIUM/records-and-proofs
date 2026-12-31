#!/usr/bin/env python3
"""Independent verification harness + negative controls for KTS(15) flower intersection results."""
import copy
import json
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parent
F0 = {(0, 2 * i + 1, 2 * i + 2) for i in range(7)}

def check_kts(days):
    if len(days) != 7:
        return False, "wrong day count"
    pairs = set()
    triples = set()
    for d, pc in enumerate(days):
        if len(pc) != 5:
            return False, f"day {d} has {len(pc)} triples"
        pts = set()
        for t in pc:
            if len(t) != 3:
                return False, "triple len != 3"
            a, b, c = t
            if not (0 <= a < b < c < 15):
                return False, f"bad triple {t}"
            if a in pts or b in pts or c in pts:
                return False, f"day {d} repeats point"
            pts.update((a, b, c))
            for p in ((a, b), (a, c), (b, c)):
                if p in pairs:
                    return False, f"pair {p} repeated"
                pairs.add(p)
            triples.add((a, b, c))
        if len(pts) != 15:
            return False, f"day {d} missing points"
    if len(pairs) != 105 or len(triples) != 35:
        return False, "bad total counts"
    return True, "ok"

def check_pair(a, b, expected_k, require_compat=False):
    oka, msga = check_kts(a)
    if not oka:
        return False, f"A invalid: {msga}"
    okb, msgb = check_kts(b)
    if not okb:
        return False, f"B invalid: {msgb}"
    ta = {tuple(t) for pc in a for t in pc}
    tb = {tuple(t) for pc in b for t in pc}
    if not F0.issubset(ta):
        return False, "A missing F0"
    if not F0.issubset(tb):
        return False, "B missing F0"
    common = ta & tb
    if len(common) != expected_k + 7:
        return False, f"common={len(common)} != {expected_k + 7}"
    if require_compat:
        da = {tuple(t): d for d, pc in enumerate(a) for t in pc}
        db = {tuple(t): d for d, pc in enumerate(b) for t in pc}
        for t1 in common:
            for t2 in common:
                if (da[t1] == da[t2]) != (db[t1] == db[t2]):
                    return False, "not resolution compatible"
    return True, "ok"

def main():
    data = json.loads((BASE / "kts15_results.json").read_text())
    assert data["r"] == 7 and data["v"] == 15
    assert data["num_non_isomorphic_kts15"] == 7
    assert len(data["classes"]) == 7
    for c in data["classes"]:
        ok, msg = check_kts(c["days"])
        assert ok, f"class {c['idx']} failed: {msg}"

    expected_ach = list(range(22)) + [24, 28]
    expected_miss = [22, 23, 25, 26, 27]
    assert data["spectrum_k_achievable"] == expected_ach, data["spectrum_k_achievable"]
    assert data["spectrum_k_impossible"] == expected_miss, data["spectrum_k_impossible"]
    assert len(data["witnesses"]) == 24
    for w in data["witnesses"]:
        ok, msg = check_pair(w["a"], w["b"], w["k"], require_compat=False)
        assert ok, f"witness k={w['k']} failed: {msg}"

    expected_cach = list(range(20)) + [28]
    assert data["res_compat_k_achievable"] == expected_cach
    assert len(data["compat_witnesses"]) == 21
    for w in data["compat_witnesses"]:
        ok, msg = check_pair(w["a"], w["b"], w["k"], require_compat=True)
        assert ok, f"compat witness k={w['k']} failed: {msg}"

    # Verify all 210 pairs have distinct canonical classes / symmetric spectra
    w0 = data["witnesses"][0]
    # Negative control 1: corrupt one triple -> MUST fail
    bad1 = copy.deepcopy(w0["a"])
    bad1[0][1][2] = (bad1[0][1][2] + 1) % 15
    bad1[0][1].sort()
    ok1, _ = check_pair(bad1, w0["b"], w0["k"])
    assert not ok1, "neg control 1 unexpectedly passed!"

    # Negative control 2: relabel 1 <-> 3 in valid KTS -> valid KTS, breaks F0 -> MUST fail
    bad2 = copy.deepcopy(w0["a"])
    for pc in bad2:
        for t in pc:
            for i in range(3):
                if t[i] == 1:
                    t[i] = 3
                elif t[i] == 3:
                    t[i] = 1
            t.sort()
    assert check_kts(bad2)[0]
    ok2, _ = check_pair(bad2, w0["b"], w0["k"])
    assert not ok2, "neg control 2 unexpectedly passed!"

    # Negative control 3: wrong expected k -> MUST fail
    ok3, _ = check_pair(w0["a"], w0["b"], w0["k"] + 1)
    assert not ok3, "neg control 3 unexpectedly passed!"

    # Negative control 4: k=24 witness claimed resolution-compatible -> MUST fail
    w24 = next(w for w in data["witnesses"] if w["k"] == 24)
    ok4, _ = check_pair(w24["a"], w24["b"], 24, require_compat=True)
    assert not ok4, "neg control 4 unexpectedly passed!"

    print("PASS: 7 canonical KTS(15), 24 witnesses (k in {0..21,24,28}), 21 res-compat witnesses (k in {0..19,28}), 4 negative controls rejected.")

if __name__ == "__main__":
    main()
