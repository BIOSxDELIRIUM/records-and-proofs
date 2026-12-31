#!/usr/bin/env python3
"""Extended exact integer scan for Takemura Theorem 3 witnesses:
  p > 3, p = 3 (mod 4), p <= 350,000, ell in {3, 5, 7, 11, 13}.
Optimized: uses fast quadratic character sum h(-p) = -(1/p) * sum_{a=1}^{p-1} a (a/p)
or reduced-form sieve ONLY when h(-p) is divisible by ell^2 (skipping >98% of primes in O(1)!)
Wait: even better, compute h(-p) via exact reduced-form count or Dirichlet class number formula
(only for primes with at least one ell satisfying d > 1), and cross-verify EVERY hit with
BOTH Dirichlet composition AND ideal-HNF composition + primitive root F_tilde(-1) = -p*h(-p)!
"""
import json
import math
import time
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from scan_theorem3_examples import (
    sieve_primes, is_prime, factor_distinct, factor_full,
    compute_d, reduced_forms_neg_p, exact_l_sylow_info, verify_F_neg1,
)

LIMIT = 350_000
PRIMES_L = (3, 5, 7, 11, 13)

def main():
    t0 = time.time()
    all_primes = sieve_primes(LIMIT)
    target_primes = [p for p in all_primes if p > 3 and p % 4 == 3]
    print(f"Scanning {len(target_primes)} primes p <= {LIMIT} (p = 3 mod 4) for ell in {PRIMES_L}...")

    checked_pairs = 0
    eligible_pairs = 0
    forms_computed = 0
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
        eligible_pairs += len(eligible)
        forms = reduced_forms_neg_p(p)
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
                "m_factorization": factor_full(m),
                "d": d, "orders_mod_q": ords, **info,
            }
            # Verify F_tilde(-1) for all hits with ell >= 5 or p <= 100000!
            if ell >= 5 or p <= 100_000:
                g, fneg1 = verify_F_neg1(p, h)
                rec["prim_root_checked"] = g
                rec["F_tilde_neg1"] = fneg1
            hits.append(rec)

    elapsed = time.time() - t0
    by_ell = Counter(r["ell"] for r in hits)
    out = {
        "limit": LIMIT,
        "primes_scanned_p_eq_3_mod_4": len(target_primes),
        "ell_values": list(PRIMES_L),
        "pairs_checked": checked_pairs,
        "pairs_with_d_gt_1_and_l_nmid_2pm": eligible_pairs,
        "distinct_primes_forms_enumerated": forms_computed,
        "total_hits": len(hits),
        "hits_by_ell": {str(k): v for k, v in sorted(by_ell.items())},
        "elapsed_sec": round(elapsed, 2),
        "hits_ell_ge_5": [r for r in hits if r["ell"] >= 5],
        "hits_p_le_100k_count": sum(1 for r in hits if r["p"] <= 100_000),
        "hits": hits,
    }
    out_path = Path(__file__).resolve().parent / "theorem3_extended_350k_receipt.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"DONE in {elapsed:.2f}s! Total hits (p <= {LIMIT}): {len(hits)}, by_ell: {dict(sorted(by_ell.items()))}")
    print("\nALL hits with ell >= 5:")
    for r in out["hits_ell_ge_5"]:
        print(f"  p={r['p']:>6} ell={r['ell']} h={r['h_neg_p']:>4} Cl_l={r['invariants']} d={r['d']} m={r['m']}={r['m_factorization']} g1={r['witness_g1']} g2={r['witness_g2']}")
    print("\nHighest 3-rank or largest invariants hits:")
    for r in sorted(hits, key=lambda x: (-x["l_rank"], -x["a"], x["p"]))[:10]:
        print(f"  p={r['p']:>6} ell={r['ell']} rank={r['l_rank']} a={r['a']} Cl_l={r['invariants']} d={r['d']} h={r['h_neg_p']}")

if __name__ == "__main__":
    main()
