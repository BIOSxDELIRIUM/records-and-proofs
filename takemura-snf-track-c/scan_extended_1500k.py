#!/opt/homebrew/bin/python3.12
"""Wave 4 Extended Exact Integer Scan for Takemura SNF Track C Theorem 3:
  p > 3, p = 3 (mod 4), p <= 1,500,000, ell in {3, 5, 7, 11, 13, 17}.

Uses an exact O(N log log N) smallest-prime-factor sieve up to 500,000 (covering every
ac = (b^2 + p)/4 <= p/3 <= 500,000 and every m = (p-1)/2 <= 750,000 with SPF up to 750,000!)
so reduced-form enumeration is ~20x faster with 100% exact integer arithmetic.
Every hit is independently cross-verified by:
  1. Both Dirichlet composition AND ideal-HNF composition (exact equality on full subgroup).
  2. Exact l-Sylow order distribution and elementary divisors (detecting rank >= 3 and non-elementary).
  3. Exact primitive root F_tilde(-1) = -p * h(-p) on all ell >= 5 or rank >= 3 hits.
"""
import json
import math
import time
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from scan_theorem3_examples import (
    is_prime, exact_l_sylow_info, verify_F_neg1,
)

LIMIT = 1_500_000
SPF_LIMIT = LIMIT // 2 + 10
PRIMES_L = (3, 5, 7, 11, 13, 17)

def build_spf(n: int):
    spf = list(range(n + 1))
    for i in range(2, math.isqrt(n) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf

def factor_distinct_spf(n: int, spf) -> list[int]:
    out = []
    while n > 1:
        q = spf[n]
        out.append(q)
        while n % q == 0:
            n //= q
    return out

def factor_full_spf(n: int, spf) -> list[tuple[int, int]]:
    out = []
    while n > 1:
        q = spf[n]
        e = 0
        while n % q == 0:
            n //= q
            e += 1
        out.append((q, e))
    return out

def mult_order_spf(a: int, mod: int, spf) -> int:
    phi = mod - 1
    o = phi
    t = phi
    while t > 1:
        q = spf[t]
        while t % q == 0:
            t //= q
        while o % q == 0 and pow(a, o // q, mod) == 1:
            o //= q
    return o

def compute_d_spf(qs: list[int], ell: int, spf) -> tuple[int, list[tuple[int, int]]]:
    ords = []
    d = 0
    for q in qs:
        o = mult_order_spf(ell, q, spf)
        ords.append((q, o))
        d = math.gcd(d, o)
        if d == 1:
            return 1, ords
    return d, ords

def reduced_forms_fast(p: int, spf) -> list[tuple[int, int, int]]:
    forms = []
    b_max = math.isqrt(p // 3)
    for b_abs in range(1, b_max + 1, 2):
        ac = (b_abs * b_abs + p) // 4
        a_max = math.isqrt(ac)
        # Enumerate divisors of ac via spf
        divs = [1]
        t = ac
        while t > 1:
            q = spf[t]
            e = 0
            while t % q == 0:
                t //= q
                e += 1
            prev = divs[:]
            pe = 1
            for _ in range(e):
                pe *= q
                divs.extend(x * pe for x in prev)
        for a in divs:
            if a < b_abs or a > a_max:
                continue
            c = ac // a
            if math.gcd(math.gcd(a, b_abs), c) != 1:
                continue
            forms.append((a, b_abs, c))
            if b_abs != a and a != c:
                forms.append((a, -b_abs, c))
    forms.sort()
    return forms

def sieve_primes_mod4(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i : n + 1 : i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(7, n + 1, 4) if sieve[i]]

def main():
    t0 = time.time()
    spf = build_spf(SPF_LIMIT)
    target_primes = sieve_primes_mod4(LIMIT)
    print(f"SPF built ({time.time()-t0:.2f}s). Scanning {len(target_primes)} primes p <= {LIMIT} (p=3 mod 4) for ell in {PRIMES_L}...", flush=True)

    checked_pairs = 0
    eligible_pairs = 0
    forms_computed = 0
    hits = []

    for idx, p in enumerate(target_primes):
        m = (p - 1) // 2
        qs = factor_distinct_spf(m, spf)
        qset = set(qs)
        eligible = []
        for ell in PRIMES_L:
            checked_pairs += 1
            if ell == p or ell in qset:
                continue
            d, ords = compute_d_spf(qs, ell, spf)
            if d > 1:
                eligible.append((ell, d, ords))
        if not eligible:
            continue
        eligible_pairs += len(eligible)
        forms = reduced_forms_fast(p, spf)
        forms_computed += 1
        h = len(forms)
        for ell, d, ords in eligible:
            if h % (ell * ell) != 0:
                continue
            info = exact_l_sylow_info(p, forms, ell)
            if info is None:
                continue
            assert is_prime(p) and p > 3 and p % 4 == 3
            assert is_prime(ell) and ell > 2 and ell != p and m % ell != 0
            assert d > 1
            rec = {
                "p": p, "ell": ell, "m": m,
                "m_factorization": factor_full_spf(m, spf),
                "d": d, "orders_mod_q": ords, **info,
            }
            if ell >= 5 or info["l_rank"] >= 3 or p <= 100_000:
                g, fneg1 = verify_F_neg1(p, h)
                rec["prim_root_checked"] = g
                rec["F_tilde_neg1"] = fneg1
            hits.append(rec)

    elapsed = time.time() - t0
    by_ell = Counter(r["ell"] for r in hits)
    by_rank = Counter((r["ell"], r["l_rank"]) for r in hits)
    non_elem_ge5 = [r for r in hits if r["ell"] >= 5 and max(r["invariants"]) > r["ell"]]
    rank3_hits = [r for r in hits if r["l_rank"] >= 3]
    out = {
        "limit": LIMIT,
        "primes_scanned_p_eq_3_mod_4": len(target_primes),
        "ell_values": list(PRIMES_L),
        "pairs_checked": checked_pairs,
        "pairs_with_d_gt_1_and_l_nmid_2pm": eligible_pairs,
        "distinct_primes_forms_enumerated": forms_computed,
        "total_hits": len(hits),
        "hits_by_ell": {str(k): v for k, v in sorted(by_ell.items())},
        "hits_by_ell_and_rank": {f"ell={k[0]},rank={k[1]}": v for k, v in sorted(by_rank.items())},
        "elapsed_sec": round(elapsed, 2),
        "hits_ell_ge_7": [r for r in hits if r["ell"] >= 7],
        "hits_ell_ge_5": [r for r in hits if r["ell"] >= 5],
        "hits_rank_ge_3": rank3_hits,
        "hits_non_elementary_ell_ge_5": non_elem_ge5,
        "hits": hits,
    }
    out_path = Path(__file__).resolve().parent / "theorem3_extended_1500k_receipt.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"DONE in {elapsed:.2f}s! Total hits (p <= {LIMIT}): {len(hits)}")
    print(f"  by_ell: {dict(sorted(by_ell.items()))}")
    print(f"  by_ell_and_rank: {dict(sorted(by_rank.items()))}")
    print(f"\nALL hits with ell >= 7 ({len(out['hits_ell_ge_7'])}):")
    for r in out["hits_ell_ge_7"]:
        print(f"  p={r['p']:>7} ell={r['ell']:>2} h={r['h_neg_p']:>4} Cl_l={r['invariants']} d={r['d']:>6} m={r['m']}={r['m_factorization']} g1={r['witness_g1']} g2={r['witness_g2']}")
    print(f"\nALL hits with rank >= 3 ({len(rank3_hits)}):")
    for r in rank3_hits:
        print(f"  p={r['p']:>7} ell={r['ell']:>2} rank={r['l_rank']} h={r['h_neg_p']:>4} Cl_l={r['invariants']} d={r['d']:>6} m={r['m']}={r['m_factorization']}")
    print(f"\nALL non-elementary hits with ell >= 5 ({len(non_elem_ge5)}):")
    for r in non_elem_ge5:
        print(f"  p={r['p']:>7} ell={r['ell']:>2} h={r['h_neg_p']:>4} Cl_l={r['invariants']} d={r['d']:>6} m={r['m']}={r['m_factorization']}")

if __name__ == "__main__":
    main()
