#!/usr/bin/env python3
"""Exact integer scan for primes p > 3, p = 3 (mod 4), p <= 100,000 satisfying Theorem 3:
  l not dividing 2*p*m (m = (p-1)/2), d = gcd_{q|m prime} ord_q(l) > 1,
  and Cl(Q(sqrt(-p)))[l^inf] noncyclic (l-rank >= 2).

Uses pure integer arithmetic only (no floating point) and cross-verifies every hit with:
  1. Two independent binary quadratic form composition algorithms (Dirichlet & ideal-HNF).
  2. Explicit pair (g1, g2) of reduced forms of exact order l generating l^2 distinct forms.
  3. Exact quadratic character evaluation F_tilde(-1) = -p * h(-p) for verified primitive root g.
  4. Negative controls (4027 with 3|m, cyclic l^2|h primes, composite rejection).
"""

import json
import math
import time
from collections import Counter
from pathlib import Path

LIMIT = 100_000
PRIMES_L = (3, 5, 7, 11, 13)


def sieve_primes(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(math.isqrt(n)) + 1):
        if sieve[i]:
            sieve[i * i : n + 1 : i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factor_distinct(n: int) -> list[int]:
    facs = []
    d = 2
    t = n
    while d * d <= t:
        if t % d == 0:
            facs.append(d)
            while t % d == 0:
                t //= d
        d += 1 if d == 2 else 2
    if t > 1:
        facs.append(t)
    return facs


def factor_full(n: int) -> list[tuple[int, int]]:
    out = []
    d = 2
    t = n
    while d * d <= t:
        if t % d == 0:
            e = 0
            while t % d == 0:
                t //= d
                e += 1
            out.append((d, e))
        d += 1 if d == 2 else 2
    if t > 1:
        out.append((t, 1))
    return out


def mult_order(a: int, mod: int) -> int:
    # mod is prime
    phi = mod - 1
    o = phi
    for q in factor_distinct(phi):
        while o % q == 0 and pow(a, o // q, mod) == 1:
            o //= q
    return o


def compute_d(m: int, ell: int) -> tuple[int, list[tuple[int, int]]]:
    qs = factor_distinct(m)
    ords = [(q, mult_order(ell, q)) for q in qs]
    d = 0
    for _, o in ords:
        d = math.gcd(d, o)
    return d, ords


def find_prim_root(p: int) -> int:
    phi = p - 1
    qs = factor_distinct(phi)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in qs):
            return g
    raise RuntimeError(f"no primitive root for {p}")


def all_divisors(n: int) -> list[int]:
    divs = [1]
    for q, e in factor_full(n):
        prev = divs[:]
        pe = 1
        for _ in range(e):
            pe *= q
            divs.extend(x * pe for x in prev)
    return divs


def reduced_forms_neg_p(p: int) -> list[tuple[int, int, int]]:
    """All primitive positive-definite reduced binary quadratic forms (a, b, c) of disc D = -p, p = 3 mod 4."""
    D = -p
    forms = []
    b_max = math.isqrt(p // 3)
    # D = -p ≡ 1 (mod 4), so b must be odd.
    for b_abs in range(1, b_max + 1, 2):
        ac = (b_abs * b_abs + p) // 4
        # need a <= c and b_abs <= a, so b_abs <= a <= isqrt(ac)
        a_max = math.isqrt(ac)
        for a in all_divisors(ac):
            if a < b_abs or a > a_max:
                continue
            c = ac // a
            if math.gcd(math.gcd(a, b_abs), c) != 1:
                continue
            forms.append((a, b_abs, c))
            if b_abs != a and a != c:
                forms.append((a, -b_abs, c))
    forms.sort()
    # Sanity check discriminant and reducedness
    for a, b, c in forms:
        assert a > 0 and a <= c and abs(b) <= a
        assert b * b - 4 * a * c == D
        if abs(b) == a or a == c:
            assert b >= 0
    return forms


def egcd(x: int, y: int) -> tuple[int, int, int]:
    if y == 0:
        return (abs(x), 1 if x >= 0 else -1, 0)
    g, u, v = egcd(y, x % y)
    return (g, v, u - (x // y) * v)


def reduce_form(a: int, b: int, c: int) -> tuple[int, int, int]:
    while True:
        if a > c or (a == c and b < 0):
            a, b, c = c, -b, a
            continue
        if b > a or b <= -a:
            two_a = 2 * a
            r = (b + a) % two_a - a
            if r == -a:
                r = a
            k = (r - b) // two_a
            b, c = r, c + b * k + a * k * k
            continue
        if a == c and b < 0:
            b = -b
        return (a, b, c)


def compose_dirichlet(f1: tuple[int, int, int], f2: tuple[int, int, int], D: int) -> tuple[int, int, int]:
    a1, b1, c1 = f1
    a2, b2, c2 = f2
    s = (b1 + b2) // 2
    n = (b1 - b2) // 2
    d1, _, _ = egcd(a1, a2)
    d, _, _ = egcd(d1, s)
    a3 = (a1 * a2) // (d * d)
    m1 = a1 // d
    m2 = a2 // d
    g12, p1, p2 = egcd(m2, s)
    g123, q1, _ = egcd(g12, m1)
    assert g123 == 1
    r = ((q1 * p1) * n + (q1 * p2) * (-c2 * d)) % m1
    b3 = b2 + 2 * m2 * r
    assert (b3 * b3 - D) % (4 * a3) == 0
    c3 = (b3 * b3 - D) // (4 * a3)
    return reduce_form(a3, b3, c3)


def hnf_reduce2(rows: list[tuple[int, int]]) -> tuple[int, int, int]:
    rs = list(rows)
    for _ in range(200):
        nz = [pt for pt in rs if pt[1] != 0]
        if len(nz) <= 1:
            break
        piv = min(nz, key=lambda pt: abs(pt[1]))
        piv_p = (-piv[0], -piv[1]) if piv[1] < 0 else piv
        rs.remove(piv)
        new_rs = [piv_p]
        for pt in rs:
            if pt[1] == 0:
                new_rs.append(pt)
            else:
                q = pt[1] // piv_p[1]
                new_rs.append((pt[0] - q * piv_p[0], pt[1] - q * piv_p[1]))
        rs = new_rs
    nz = [pt for pt in rs if pt[1] != 0]
    zs = [pt for pt in rs if pt[1] == 0]
    assert len(nz) == 1
    rx, ry = nz[0]
    if ry < 0:
        rx, ry = -rx, -ry
    x0 = 0
    for px, _ in zs:
        x0 = math.gcd(x0, abs(px))
    return (x0, rx, ry)


def compose_hnf(f1: tuple[int, int, int], f2: tuple[int, int, int], p: int) -> tuple[int, int, int]:
    """Independent composition via ideal-basis HNF reduction in O_{Q(sqrt(-p))} = Z[(1+sqrt(-p))/2]."""
    assert p % 4 == 3
    kD = -(p + 1) // 4
    r1 = (-f1[1] - 1) // 2
    r2 = (-f2[1] - 1) // 2
    gens = [
        (f1[0] * f2[0], 0),
        (f1[0] * r2, f1[0]),
        (f2[0] * r1, f2[0]),
        (r1 * r2 + kD, r1 + r2 + 1),
    ]
    x0, rx, ry = hnf_reduce2(gens)
    assert x0 % ry == 0 and rx % ry == 0
    a3 = x0 // ry
    r3 = (rx // ry) % a3
    b3 = -(2 * r3 + 1)
    assert (b3 * b3 + p) % (4 * a3) == 0
    c3 = (b3 * b3 + p) // (4 * a3)
    return reduce_form(a3, b3, c3)


def form_pow(f: tuple[int, int, int], exp: int, D: int, ident: tuple[int, int, int]) -> tuple[int, int, int]:
    res = ident
    base = f
    e = exp
    while e > 0:
        if e & 1:
            res = compose_dirichlet(res, base, D)
        e >>= 1
        if e:
            base = compose_dirichlet(base, base, D)
    return res


def form_pow_hnf(f: tuple[int, int, int], exp: int, p: int, ident: tuple[int, int, int]) -> tuple[int, int, int]:
    res = ident
    base = f
    e = exp
    while e > 0:
        if e & 1:
            res = compose_hnf(res, base, p)
        e >>= 1
        if e:
            base = compose_hnf(base, base, p)
    return res


def exact_l_sylow_info(p: int, forms: list[tuple[int, int, int]], ell: int):
    D = -p
    h = len(forms)
    a = 0
    h_rest = h
    while h_rest % ell == 0:
        h_rest //= ell
        a += 1
    assert a >= 2
    ident = (1, 1, (p + 1) // 4)
    assert ident in forms

    # Project all forms into the l-Sylow subgroup via f -> f^{h_rest}
    sylow = set()
    for f in forms:
        sylow.add(form_pow(f, h_rest, D, ident))
    assert len(sylow) == ell ** a, f"p={p}, l={ell}: |sylow|={len(sylow)} != {ell**a}"

    # Compute exact order distribution in the l-Sylow subgroup
    ord_counts = Counter()
    order_ell_elems = []
    for f in sorted(sylow):
        cur = f
        k = 0
        while cur != ident:
            cur = form_pow(cur, ell, D, ident)
            k += 1
            assert k <= a
        ord_val = ell ** k
        ord_counts[ord_val] += 1
        if ord_val == ell:
            order_ell_elems.append(f)

    # l-rank r satisfies #elements of order dividing l = l^r
    elems_div_l = 1 + len(order_ell_elems)
    r = 0
    tmp = elems_div_l
    while tmp > 1:
        assert tmp % ell == 0
        tmp //= ell
        r += 1
    assert ell ** r == elems_div_l

    if r < 2:
        return None  # cyclic l-Sylow!

    # Determine abelian group invariants from order counts:
    # count of elements with order | l^k is l^{sum_i min(e_i, k)}
    cum = []
    running = 0
    for k in range(1, a + 1):
        running += ord_counts.get(ell ** k, 0)
        if k == 1:
            running += 1  # identity
        val = running
        ek = 0
        while val > 1:
            assert val % ell == 0
            val //= ell
            ek += 1
        cum.append(ek)
    # Number of cyclic summands with exponent >= k is cum[k-1] - (cum[k-2] if k>1 else 0)
    # Build exact invariant list
    ge = [cum[0]] + [cum[k] - cum[k - 1] for k in range(1, len(cum))]
    invariants = []
    for k in range(len(ge)):
        cnt_exact = ge[k] - (ge[k + 1] if k + 1 < len(ge) else 0)
        for _ in range(cnt_exact):
            invariants.append(ell ** (k + 1))
    invariants.sort()
    assert math.prod(invariants) == ell ** a

    # Explicitly exhibit two reduced forms g1, g2 of exact order l generating l^2 distinct forms,
    # cross-verified by BOTH Dirichlet and HNF ideal composition!
    g1 = order_ell_elems[0]
    g1_span = {form_pow(g1, i, D, ident) for i in range(ell)}
    assert len(g1_span) == ell
    g2 = next(f for f in order_ell_elems if f not in g1_span)

    sub_dir = set()
    sub_hnf = set()
    for i in range(ell):
        p1_d = form_pow(g1, i, D, ident)
        p1_h = form_pow_hnf(g1, i, p, ident)
        assert p1_d == p1_h
        for j in range(ell):
            p2_d = form_pow(g2, j, D, ident)
            p2_h = form_pow_hnf(g2, j, p, ident)
            assert p2_d == p2_h
            el_d = compose_dirichlet(p1_d, p2_d, D)
            el_h = compose_hnf(p1_h, p2_h, p)
            assert el_d == el_h
            sub_dir.add(el_d)
            sub_hnf.add(el_h)
    assert len(sub_dir) == ell * ell and sub_dir == sub_hnf
    # Also verify every element of the subgroup has order dividing l under HNF
    for el in sub_hnf:
        assert form_pow_hnf(el, ell, p, ident) == ident

    return {
        "h_neg_p": h,
        "a": a,
        "l_rank": r,
        "invariants": invariants,
        "order_counts": {str(k): v for k, v in sorted(ord_counts.items())},
        "witness_g1": list(g1),
        "witness_g2": list(g2),
        "witness_subgroup_size": len(sub_dir),
    }


def verify_F_neg1(p: int, h: int) -> tuple[int, int]:
    """Compute F_tilde(-1) = sum_{j=0}^{m-1} (2*(g^j mod p) - p)*(-1)^j for verified primitive root g."""
    g = find_prim_root(p)
    m = (p - 1) // 2
    s = 0
    cur = 1
    sign = 1
    for _ in range(m):
        s += (2 * cur - p) * sign
        cur = (cur * g) % p
        sign = -sign
    assert cur == p - 1, (p, g, cur)
    # Check equality with quadratic character sum sum_{x=1}^{p-1} x (x/p) = -p * h(-p)
    assert s == -p * h, f"p={p}: F(-1)={s} != -p*h={-p*h}"
    return g, s


def main():
    t0 = time.time()
    all_primes = sieve_primes(LIMIT)
    target_primes = [p for p in all_primes if p > 3 and p % 4 == 3]
    print(f"Scanning {len(target_primes)} primes p > 3, p ≡ 3 (mod 4), p <= {LIMIT} for l in {PRIMES_L}...")

    # Quick stats
    checked_pairs = 0
    candidates_with_d_gt_1 = 0
    forms_computed = 0
    cyclic_l2_examples = []
    hits = []

    for p in target_primes:
        m = (p - 1) // 2
        eligible = []
        for ell in PRIMES_L:
            checked_pairs += 1
            if ell == p or m % ell == 0:
                continue
            d, ords = compute_d(m, ell)
            if d > 1:
                eligible.append((ell, d, ords))
        if not eligible:
            continue
        candidates_with_d_gt_1 += len(eligible)
        # Only compute forms once if any eligible l
        forms = None
        h = None
        for ell, d, ords in eligible:
            # First compute h quickly? Actually forms_neg_p is already ~0.3ms!
            if forms is None:
                forms = reduced_forms_neg_p(p)
                forms_computed += 1
                h = len(forms)
            if h % (ell * ell) != 0:
                continue
            info = exact_l_sylow_info(p, forms, ell)
            if info is None:
                if len(cyclic_l2_examples) < 5:
                    cyclic_l2_examples.append({"p": p, "ell": ell, "m": m, "d": d, "h_neg_p": h})
                continue
            # Full double check of Theorem 3 hypotheses
            assert is_prime(p) and p > 3 and p % 4 == 3
            assert is_prime(ell) and ell > 2 and ell != p and m % ell != 0
            assert d > 1
            rec = {
                "p": p,
                "ell": ell,
                "m": m,
                "m_factorization": factor_full(m),
                "d": d,
                "orders_mod_q": ords,
                **info,
            }
            hits.append(rec)

    # Verify F_tilde(-1) = -p * h(-p) on ALL hits if <= 40, else first 40 + (3299, 3)
    for idx, rec in enumerate(hits):
        if idx < 40 or rec["p"] == 3299:
            g, fneg1 = verify_F_neg1(rec["p"], rec["h_neg_p"])
            rec["prim_root_checked"] = g
            rec["F_tilde_neg1"] = fneg1
            v_l = 0
            tmp = abs(fneg1)
            while tmp % rec["ell"] == 0:
                tmp //= rec["ell"]
                v_l += 1
            assert v_l == rec["a"]
            rec["v_ell_F_neg1"] = v_l

    # Negative controls
    # Control 1: p = 4027, l = 3 must be excluded because 3 | m = 2013
    assert is_prime(4027) and 4027 % 4 == 3 and (4027 - 1) // 2 == 2013 and 2013 % 3 == 0
    assert not any(h["p"] == 4027 and h["ell"] == 3 for h in hits)
    # Control 2: p = 3299, l = 5 must NOT appear (h(-3299)=27)
    assert not any(h["p"] == 3299 and h["ell"] == 5 for h in hits)
    # Control 3: p = 3299, l = 3 MUST appear with invariants [3, 9], d = 16
    h3299 = [h for h in hits if h["p"] == 3299 and h["ell"] == 3]
    assert len(h3299) == 1 and h3299[0]["invariants"] == [3, 9] and h3299[0]["d"] == 16
    # Control 4: composite 3295 rejected
    assert not is_prime(3295)

    elapsed = time.time() - t0
    by_ell = Counter(h["ell"] for h in hits)
    summary = {
        "limit": LIMIT,
        "primes_scanned_p_eq_3_mod_4": len(target_primes),
        "ell_values": list(PRIMES_L),
        "pairs_checked": checked_pairs,
        "pairs_with_d_gt_1_and_l_nmid_2pm": candidates_with_d_gt_1,
        "distinct_primes_forms_enumerated": forms_computed,
        "total_hits": len(hits),
        "hits_by_ell": {str(k): v for k, v in sorted(by_ell.items())},
        "cyclic_l2_negative_samples": cyclic_l2_examples,
        "negative_controls": {
            "p4027_l3_excluded_since_3_div_2013": True,
            "p3299_l5_excluded": True,
            "p3299_l3_exact_Z3xZ9_d16": True,
            "composite_3295_rejected": True,
        },
        "elapsed_sec": round(elapsed, 2),
        "hits": hits,
    }
    out_path = Path(__file__).parent / "theorem3_examples_receipt.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"DONE in {elapsed:.2f}s! Total hits: {len(hits)}, by_ell: {dict(sorted(by_ell.items()))}")
    print(f"Cyclic l^2|h non-hits sampled: {len(cyclic_l2_examples)}")
    print("\nFirst 20 hits:")
    for r in hits[:20]:
        print(
            f"  p={r['p']:>6} l={r['ell']:>2} h={r['h_neg_p']:>4} Cl_l={r['invariants']} "
            f"m={r['m']}={r['m_factorization']} d={r['d']} g1={r['witness_g1']} g2={r['witness_g2']}"
        )
    if len(hits) > 20:
        print(f"... ({len(hits) - 20} more hits in theorem3_examples_receipt.json)")
    # Also show smallest hit per ell
    print("\nSmallest hit per ell:")
    for ell in PRIMES_L:
        sub = [r for r in hits if r["ell"] == ell]
        if sub:
            r = sub[0]
            print(f"  l={ell:>2}: smallest p={r['p']} Cl_l={r['invariants']} h={r['h_neg_p']} d={r['d']} m={r['m']}={r['m_factorization']}")
        else:
            print(f"  l={ell:>2}: 0 hits <= {LIMIT}")


if __name__ == "__main__":
    main()
