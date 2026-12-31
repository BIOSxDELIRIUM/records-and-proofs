"""Wave 3 Exact Independent Verifier for Erdos #65(ii) Order & Nonbipartite Upgrade.

Certifies using 100% exact Python Fraction / integer arithmetic (zero floats in any check):
1. light() (695,640 6-tuples): induced subgraph avg deg >= 18/5 has v > 1043 => Delta >= 209.
2. Row A (4,126,200 6-tuples): handles v >= 728 -> 1044 -> 81400 -> 82800 and all Delta >= 300
   giving T(H) > 82805.69 at v = 82804, Delta >= 300.
3. Stationary 5-step coboundary + all-distance cross-pair certificate (heavy.json from
   erdos65_stationary_20261228): exact infinite-orthant verification across all 6-tuples in
   [4, infinity)^6 (585,874 boxes, 0 violations, strict positive gap 1193/17500), plus
   poisoned negative control (perturbing b0 by +5000 MUST fail with violations > 0).
4. Exact rational synthesis for ALL Delta >= 209, ALL p >= 0, v = 82804:
   - T(H) > 82804.586818 => n >= 82,805 (beats 82,803 by +2, beats 82,800 by +5!).
   - For v <= 82823: T(H) > T_H_82800 + 5p/2.
5. Nonbipartite graph upgrade (outside.py logic with T(H) >= T_H_82800 > 82804.5868, v >= 82805, s in 1..18):
   - Every nonbipartite graph has n >= 82,824 (beats 82,821 by +3!).
6. Nonbipartite 4-core upgrade (odd.py logic with LOW = 82805, T(H) >= T_H_82800):
   - Every nonbipartite 4-core has |V(4-core)| >= 84,068 (beats 84,065 by +3!).
7. Sharpness witness for GAP.md section 4 at D = 9 (M = 23, B = 32, F = 52):
   - Exact cycle enumeration of C_52 + chords (0, 21) and (30, 51) proving girth = 12,
     exact cycle spectrum = {12, 22, 32, 52}, and every edge covered by a cycle <= 22 <= M.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as multisets, product
from functools import cache
from collections import Counter
from pathlib import Path
from math import ceil, lcm, prod
import hashlib, json, time

OUT_DIR = Path(__file__).resolve().parent
ST_DIR = Path(__file__).resolve().parent

def need(ok, *ctx):
    if not ok:
        raise ValueError(("VERIFICATION_FAILED", *ctx))

def short(t):
    return 2 * t * (1 + (t - 1) ** 2)

# --- 1. Exact light() & Row A (independent implementation) ---
def verify_light_and_rowA():
    # light(): 23*Q >= 58108 - 93240*(1/d + 1/f) - 2u(d) - 2u(f) + sum u(Di)
    L1 = lcm(*range(2, 33))
    def u_light(x):
        if x < 6:
            return (0, 4208, 6660, 8416)[x - 2] * L1
        return 17528 * L1 - 46620 * (L1 // x)
    need(23 * 2 * 32 ** 2 > 46620, "light tail derivative")
    dp1 = {1: 0}
    for _ in range(4):
        ndp = {}
        for p0, v0 in dp1.items():
            for x in range(2, 33):
                p1 = p0 * (x - 1)
                v1 = v0 + u_light(x)
                if p1 not in ndp or v1 > ndp[p1]:
                    ndp[p1] = v1
        dp1 = ndp
    for d, f in multisets(range(2, 7), 2):
        A = 23 * L1 * ((d - 2) * (f - 1) + 2)
        B = 58108 * L1 - 93240 * (L1 // d + L1 // f) - 2 * (u_light(d) + u_light(f))
        need(min(P * A - c for P, c in dp1.items()) >= B, "light", d, f)

    t0 = F(18, 5)
    min_order_light = t0 * (58108 - 2 * 93240 / t0) / 23 + short(t0)
    need(min_order_light == F(2999232, 2875) and min_order_light > 1043)
    delta_lb = 2 * 1043 - (1043 * 9) // 5
    need(delta_lb == 209)

    # Row A: (be=94500, ce=-1750, bi=102900, ci=2150, tau=0)
    L2 = 6 * lcm(*range(4, 27))
    be, ce, bi, ci = 94500, -1750, 102900, 2150
    need(2 * 3 ** 4 * 26 ** 2 > be and 8 * 3 ** 3 * 26 ** 2 > bi, "Row A tail")
    def u_rowA(x, b, c):
        return b * (L2 // 6 - L2 // x) + c * max(6 - x, 0) * (L2 // x)
    dp2 = {1: 0}
    for _ in range(4):
        ndp = {}
        for p0, v0 in dp2.items():
            for x in range(4, 27):
                p1 = p0 * (x - 1)
                v1 = v0 + u_rowA(x, bi, ci)
                if p1 not in ndp or v1 > ndp[p1]:
                    ndp[p1] = v1
        dp2 = ndp
    for d, f in multisets(range(4, 27), 2):
        A = L2 * ((d - 2) * (f - 1) + 2)
        B = L2 * 13750 + u_rowA(d, be, ce) + u_rowA(f, be, ce)
        need(min(P * A - c for P, c in dp2.items()) >= B, "Row A", d, f)

    return {
        "light_min_order": str(min_order_light),
        "delta_lb": delta_lb,
        "light_dp_states": len(dp1),
        "rowA_dp_states": len(dp2),
    }

# --- 2. Independent exact orthant verifier for stationary heavy.json ---
def verify_stationary_orthants(data, expect_fail=False):
    need(all(type(v) is int for v in data.values()), "integer values")
    b = [data[f"b{i}"] for i in range(3)]
    c = [data[f"c{i}"] for i in range(3)]
    tau = data["cross"]
    need(min(b) > 0 and tau >= 0 and len(data) == 115, "header")

    def phi(word):
        s = "".join(str(z) for z in word)
        r = s[::-1]
        if s == r:
            return 0
        return data["g" + min(s, r)] * (1 if s < r else -1)

    @cache
    def u_pos(pos, deg):
        idx = min(pos, 5 - pos)
        if deg is None:
            return F(b[idx], 6)
        return b[idx] * (F(1, 6) - F(1, deg)) + F(c[idx] * max(6 - deg, 0), deg)

    stats = Counter()
    min_pos_gap = None
    max_deg = 0

    for letter in product(range(3), repeat=6):
        shift = phi(letter[:5]) - phi(letter[1:])
        fees = [
            (j, k, F(tau, 6 - (k - j)))
            for j in range(6)
            for k in range(j + 1, 6)
            if {letter[j], letter[k]} == {0, 2}
        ]
        # Iterative explicit stack (independent of recursive certificate.py!)
        free_init = tuple(i for i, cat in enumerate(letter) if cat == 2)
        for base_v in product(*[([4, 5], [6], [7])[cat] for cat in letter]):
            stack = [(base_v, free_init)]
            while stack:
                x, free = stack.pop()
                stats["boxes"] += 1
                mx = max(x)
                if mx > max_deg:
                    max_deg = mx
                need(mx < 500, "tail runaway")
                d_end, f_end = (x[0], x[5]) if x[0] <= x[5] else (x[5], x[0])
                q_val = prod(v - 1 for v in x[1:5]) * ((d_end - 2) * (f_end - 1) + 2)
                lhs = 1000 * q_val + sum(z * prod(r - 1 for r in x[j + 1 : k]) for j, k, z in fees)
                free_set = set(free)
                rhs = 13750000 + shift + sum(u_pos(i, None if i in free_set else x[i]) for i in range(6))
                if lhs >= rhs:
                    stats["rays" if free else "points"] += 1
                    diff = lhs - rhs
                    if diff == 0:
                        stats["equality"] += 1
                    elif min_pos_gap is None or diff < min_pos_gap:
                        min_pos_gap = diff
                    continue
                if not free:
                    if expect_fail:
                        return {"rejected": True, "witness_violation": list(x), "deficit": str((rhs - lhs) / 1000)}
                    raise ValueError(("VIOLATION", x, float((rhs - lhs) / 1000)))
                j = max(free, key=lambda i: b[min(i, 5 - i)] / x[i])
                nxt_free = tuple(k for k in free if k != j)
                nxt_x = tuple(v + (1 if i == j else 0) for i, v in enumerate(x))
                stack.append((nxt_x, free))
                stack.append((x, nxt_free))

    need(not expect_fail, "poisoned control unexpectedly passed!")
    return {
        "boxes": stats["boxes"],
        "points": stats["points"],
        "rays": stats["rays"],
        "equality": stats["equality"],
        "max_endpoint": max_deg,
        "min_positive_gap": str(min_pos_gap / 1000),
    }

# --- 3. Exact rational order, nonbipartite, and nonbipartite 4-core bounds ---
def verify_order_and_nonbipartite(data):
    B_A, C_A = 600600, 5100
    B_H = 2 * (data["b0"] + data["b1"] + data["b2"])
    C_H = 2 * (data["c0"] + data["c1"] + data["c2"])
    tau_H = data["cross"]

    def T_rowA(v, delta, p=0):
        t = 6 + F(2 * p - 18, v)
        return 13750 * t + short(t) + (B_A * (F(p, 3) - 3) + C_A * delta) / v

    def T_heavy(v, delta, p=0):
        t = 6 + F(2 * p - 18, v)
        num = F(B_H) * (F(p, 3) - 3) + F(C_H) * delta - F(2 * tau_H) * delta * (delta + 2 * p - 18)
        return 13750 * t + short(t) + num / (1000 * v)

    # Bootstrap v >= 728 -> > 1043 (v>=1044) -> > 81400 (v>=81401) -> > 82799 (v>=82800) using Row A
    need(T_rowA(728, 0) > 1043)
    need(T_rowA(728, 209) > 81400)
    need(T_rowA(81400, 209) > 82799)

    # Monotonicity checks for heavy.json on Delta in [209, 300] and p >= 0:
    # 1) Quadratic in Delta: C_H * delta - 2 * tau_H * delta * (delta - 18) has derivative
    #    C_H + 36*tau_H - 4*tau_H*delta > 0 for all delta <= 300:
    need(C_H + 36 * tau_H - 4 * tau_H * 300 > 0, "heavy increasing on [209, 300]")
    # 2) Coefficient of p in T_heavy(v, delta, p) for delta <= 300, v <= 82823:
    #    Since J(t) is strictly increasing for t >= 5, d/dp >= (2*13750 + B_H/3000 - 4*tau_H*delta/1000) / v
    p_num_heavy = F(2 * 13750) + F(B_H, 3000) - F(4 * tau_H * 300, 1000)
    p_num_rowA = F(2 * 13750) + F(B_A, 3)
    need(p_num_heavy > F(5, 2) * 82823, "heavy p-slope > 5/2 for v <= 82823")
    need(p_num_rowA > F(5, 2) * 82823, "rowA p-slope > 5/2 for v <= 82823")
    # 3) Monotonicity in v for v >= 82800:
    #    Let num(delta) = -18*13750 + (-3*B + C*delta - 2*tau*delta*(delta-18))/1000.
    #    If num(delta) < 0, then num(delta)/v is strictly INCREASING in v (and J(6-18/v) is strictly increasing in v)!
    num_heavy_209 = -18 * 13750 + F(-3 * B_H + C_H * 209 - 2 * tau_H * 209 * (209 - 18), 1000)
    num_rowA_300 = -18 * 13750 + (-3 * B_A + C_A * 300)
    need(num_heavy_209 < 0 and num_rowA_300 < 0, "monotone increasing in v")

    # Evaluate at v = 82800 (hence valid for ALL v >= 82800!):
    T_H_82800 = T_heavy(82800, 209)
    T_A_82800 = T_rowA(82800, 300)
    need(T_H_82800 > 82804, "T_heavy(82800, 209) > 82804", float(T_H_82800))
    need(T_A_82800 > 82804, "T_rowA(82800, 300) > 82804", float(T_A_82800))
    # Thus v >= T(H) > 82804 => v >= 82,805!
    NEW_ORDER = 82805

    # --- 4. Nonbipartite graph (outside.py logic with T(H) >= T_H_82800 > 82804.5868, v >= 82805, target n >= 82824) ---
    # Any nonbipartite graph of order <= 82823 has bipartite 4-core (else odd.py gives >= 84068)
    # and s = n - v in [1, 18] vertices outside the 4-core (since v >= 82805; s + 1 <= 19 < 25 odd girth).
    need(4 * F(49, 100) * F(51, 100) * 82823 < T_H_82800, "49/51 bipartition imbalance")
    for size, extra in ((16, 1), (17, 2), (18, 2)):
        ratio = 1 + F(2 * extra, size)
        need(2 * sum(ratio ** j for j in range(6)) > size)
    outside_cases = []
    for s in range(1, 19):
        for length in range(2, s + 2):
            depth_pairs = {
                2: [(2, 3, 12)], 3: [(2, 2, 12)], 4: [(2, 3, 12)], 5: [(2, 2, 12)],
                6: [(1, 2, 4), (2, 1, 4)], 7: [(1, 1, 4)],
                8: [(0, 1, 1), (1, 0, 1)], 9: [(0, 0, 1)],
            }.get(length, [])
            sizes = [1, 4, 12, 36]
            for r, t, cnt in depth_pairs:
                need(r + t + length <= 9 and (r + t + length) % 2 == 1 and cnt <= min(sizes[r], sizes[t]))
            if len(depth_pairs) == 2:
                need((depth_pairs[0][0] + depth_pairs[1][0]) % 2 == 1)
            k = sum(cnt for _, _, cnt in depth_pairs)
            p = max(0, 3 * (length - 3) - s - int(s >= 17))
            loss = s + F(5 * p, 2) + F(49 * k, 25) - F(4 * k * k, NEW_ORDER)
            need(T_H_82800 + loss > 82823, "outside T_H + loss > 82823", s, length, float(T_H_82800 + loss))
            outside_cases.append((loss, s, length, k, p))
    min_loss, s_min, l_min, k_min, p_min = min(outside_cases)
    exact_nonbip_lb = T_H_82800 + min_loss
    need(exact_nonbip_lb > 82823)
    NEW_NONBIP = 82824  # Since v + s = n >= T(H) + loss > 82823.5066 => n >= 82,824!

    # --- 5. Nonbipartite 4-core (odd.py logic with LOW = 82805, T(H) > 82804) ---
    BASE = F(5, 12) - sum(F(1, q) for q in (12, 16, 18, 20, 22))
    need(BASE == F(949, 7920))
    def reserve(n):
        if 23 <= n <= 84: return F(4, 3 * n)
        if 85 <= n <= 140: return F(5, 4 * n)
        return F(0)
    @cache
    def eligible(*lengths):
        s_acc = F(0)
        for a in sorted(x for x in set(lengths) if x > 23):
            s_acc += F(1, a)
            if s_acc + reserve(a) >= BASE:
                return False
        return True
    def extensions(g):
        for c in [(m,) for m in range(24, 35, 2)] + list(combinations(range(36, 43, 2), 2)):
            if eligible(g, *c):
                yield c
    def arcs(g, c, q):
        return {a for a in range(q, 0, -2) if q + a >= 12 and q + a != 14 and eligible(g, *c, q + a, g + q - a)}
    def angular(g, c, h):
        support = {min(a, g - a) for q in range(6, h + 1, 2) for a in arcs(g, c, q)}
        def largest(active):
            if not active: return 0
            return 1 + max(largest([y for y in active[i + 1 :] if min(y - x, g - y + x) in support]) for i, x in enumerate(active))
        return 1 + largest([x for x in range(1, g) if min(x, g - x) in support])
    def weights(g):
        return [F(1), F(3, 4), F(3, 4), F(1, 2), F(1, 4), F(1, 4)] if g == 33 else [F(1)] + [F(1, 2)] * 5

    odd_gains = []
    for g in range(25, 34, 2):
        ext = list(extensions(g))
        need(ext)
        M4 = max(angular(g, c, 22) for c in ext)
        M5 = max(angular(g, c, 24) for c in ext)
        w = weights(g)
        size = [1, 2, 6, 18, 54, 114 if g == 25 else 162]
        cap = [8, 9, 10, 11, 12, 25 if g == 25 else 13]
        h = g * sum(x * y for x, y in zip(size, w))
        nominal = sum(x * y * z for x, y, z in zip(size, w, cap))
        far = 1 - F(g, NEW_ORDER) - F(13, 81) / w[5]
        need(far > 0 and M4 < cap[4] and M5 < cap[5])
        reduction = far * (50 * w[4] * (cap[4] - M4) + 114 * w[5] * (cap[5] - M5))
        gain = 2 * h - 4 * (nominal - reduction) - h * h / NEW_ORDER
        need(gain > 1262, g, gain)
        odd_gains.append((g, gain))
    # g >= 35
    w35 = [F(6 - r, 6) for r in range(6)]
    size35 = [1, 2, 6, 18, 54, 162]
    h35 = 35 * sum(x * y for x, y in zip(w35, size35))
    nom35 = sum((8 + r) * x * y for r, (x, y) in enumerate(zip(w35, size35)))
    gain35 = 2 * h35 - 4 * nom35 - h35 * h35 / NEW_ORDER
    need(nom35 == 729 and gain35 > 1276)
    min_gain_g, min_gain = min(odd_gains, key=lambda t: t[1])
    # Exact v >= T(H) + gain >= 82804.5868... + 1262.7613... = 84067.3481... => v >= 84,068!
    exact_core_lb = T_H_82800 + min_gain
    need(exact_core_lb > 84067, "core > 84067", float(exact_core_lb))
    NEW_NONBIP_CORE = 84068

    return {
        "T_heavy_82800_209_exact": str(T_H_82800),
        "T_heavy_82800_209_float": round(float(T_H_82800), 6),
        "T_rowA_82800_300_float": round(float(T_A_82800), 6),
        "new_order_lb": NEW_ORDER,
        "prior_order_lb": 82803,
        "outside_min_loss": str(min_loss),
        "outside_exact_lb_float": round(float(exact_nonbip_lb), 6),
        "outside_cases": len(outside_cases),
        "new_nonbipartite_lb": NEW_NONBIP,
        "prior_nonbipartite_lb": 82821,
        "odd_min_gain_g": min_gain_g,
        "odd_min_gain_exact": str(min_gain),
        "odd_min_gain_float": round(float(min_gain), 6),
        "odd_core_exact_lb_float": round(float(exact_core_lb), 6),
        "new_nonbipartite_core_lb": NEW_NONBIP_CORE,
        "prior_nonbipartite_core_lb": 84065,
    }

# --- 6. Verify GAP.md §4 D=9 sharpness witness: C_52 + chords (0, 21), (30, 51) ---
def verify_gap_d9_sharpness():
    n = 52
    edges = [(i, (i + 1) % n) for i in range(n)] + [(0, 21), (30, 51)]
    adj = {i: [] for i in range(n)}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    # Enumerate all simple cycles by DFS from minimum vertex
    cycles = []
    for start in range(n):
        stack = [(start, [start], {start})]
        while stack:
            u, path, vis = stack.pop()
            for w in adj[u]:
                if w == start and len(path) >= 3:
                    if path[1] < path[-1]:
                        cycles.append(tuple(path))
                elif w > start and w not in vis:
                    stack.append((w, path + [w], vis | {w}))
    lengths = sorted(set(len(c) for c in cycles))
    need(lengths == [12, 22, 32, 52], "D=9 witness spectrum", lengths)
    # Verify every edge lies on a cycle of length <= 22 <= M=23, and the short cycles (<=22) form a single edge class
    short_edges = set()
    for c in cycles:
        if len(c) <= 22:
            for i in range(len(c)):
                a, b = c[i], c[(i + 1) % len(c)]
                short_edges.add((min(a, b), max(a, b)))
    all_edges = {(min(u, v), max(u, v)) for u, v in edges}
    need(short_edges == all_edges, "all edges covered by cycles <= 22")
    return {
        "graph": "C_52 + chords (0, 21) and (30, 51)",
        "M": 23,
        "B": 32,
        "D": 9,
        "F_M_B": 52,
        "total_simple_cycles": len(cycles),
        "exact_cycle_spectrum": lengths,
        "all_edges_covered_le_22": True,
    }

def main():
    t0 = time.time()
    heavy_bytes = (ST_DIR / "heavy.json").read_bytes()
    heavy_sha = hashlib.sha256(heavy_bytes).hexdigest()
    heavy_data = json.loads(heavy_bytes.decode())

    part1 = verify_light_and_rowA()
    part2 = verify_stationary_orthants(heavy_data, expect_fail=False)

    # Poisoned negative control: bump b0 by +5000 (5.0 unscaled) -> MUST fail!
    poisoned = dict(heavy_data)
    poisoned["b0"] += 5000
    neg_ctrl = verify_stationary_orthants(poisoned, expect_fail=True)
    need(neg_ctrl["rejected"] is True)

    part3 = verify_order_and_nonbipartite(heavy_data)
    part4 = verify_gap_d9_sharpness()

    receipt = {
        "ok": True,
        "elapsed_sec": round(time.time() - t0, 2),
        "heavy_json_path": "heavy.json",
        "heavy_json_sha256": heavy_sha,
        "light_and_rowA": part1,
        "stationary_orthants": part2,
        "negative_control_b0_plus_5000": neg_ctrl,
        "upgraded_bounds": part3,
        "gap_d9_sharpness_witness": part4,
    }
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    (OUT_DIR / "verification" / "VERIFICATION_RECEIPT_ERDOS65_WAVE3.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))

if __name__ == "__main__":
    main()
