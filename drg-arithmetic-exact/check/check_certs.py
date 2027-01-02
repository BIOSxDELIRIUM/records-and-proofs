import json
import math
import random
import sys
from fractions import Fraction


def is_exact_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def parse_frac(x):
    if is_exact_int(x):
        return Fraction(x, 1)
    if not isinstance(x, str):
        raise ValueError("not a rational string")
    s = x.strip()
    if not s:
        raise ValueError("empty rational string")
    if "/" in s:
        parts = s.split("/")
        if len(parts) != 2:
            raise ValueError("invalid rational format")
        num = int(parts[0].strip())
        den = int(parts[1].strip())
        if den == 0:
            raise ValueError("zero denominator")
        return Fraction(num, den)
    return Fraction(int(s), 1)


def is_prime(n):
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small_primes:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_rho(n):
    if (n & 1) == 0:
        return 2
    if n % 3 == 0:
        return 3
    c = 1
    while True:
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


def prime_factors(n):
    n = abs(n)
    if n <= 1:
        return set()
    factors = set()
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            factors.add(p)
            while n % p == 0:
                n //= p
    d = 41
    while d * d <= n and d <= 1000:
        if n % d == 0:
            factors.add(d)
            while n % d == 0:
                n //= d
        d += 2
    stack = [n] if n > 1 else []
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_prime(cur):
            factors.add(cur)
        else:
            g = _pollard_rho(cur)
            stack.append(g)
            stack.append(cur // g)
    return factors


def vp_and_unit(x, p):
    if isinstance(x, int):
        num, den = x, 1
    else:
        num, den = x.numerator, x.denominator
    if num == 0:
        raise ValueError("zero has no p-adic valuation")
    v = 0
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v, num, den


def legendre_unit(num, den, p):
    r = pow((num * den) % p, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sq_class(x, p):
    v, num, den = vp_and_unit(x, p)
    if p == 2:
        return (v & 1, (num * den) % 8)
    return (v & 1, legendre_unit(num, den, p))


def mul_sq_class(c1, c2, p):
    if p == 2:
        return (c1[0] ^ c2[0], (c1[1] * c2[1]) % 8)
    return (c1[0] ^ c2[0], c1[1] * c2[1])


def hilbert_sq_class(c1, c2, p):
    a1, u1 = c1
    a2, u2 = c2
    if p == 2:
        eps_u = 1 if (u1 & 3) == 3 else 0
        eps_v = 1 if (u2 & 3) == 3 else 0
        om_u = 1 if u1 in (3, 5) else 0
        om_v = 1 if u2 in (3, 5) else 0
        exp = (eps_u * eps_v + a1 * om_v + a2 * om_u) & 1
        return -1 if exp else 1
    res = -1 if (a1 and a2 and (p & 3) == 3) else 1
    if a2:
        res *= u1
    if a1:
        res *= u2
    return res


def hilbert_p(a, b, p):
    alpha, ua_num, ua_den = vp_and_unit(a, p)
    beta, ub_num, ub_den = vp_and_unit(b, p)
    if p == 2:
        u = (ua_num * ua_den) % 8
        v = (ub_num * ub_den) % 8
        eps_u = 1 if (u & 3) == 3 else 0
        eps_v = 1 if (v & 3) == 3 else 0
        om_u = 1 if u in (3, 5) else 0
        om_v = 1 if v in (3, 5) else 0
        exp = (eps_u * eps_v + (alpha & 1) * om_v + (beta & 1) * om_u) & 1
        return -1 if exp else 1
    res = -1 if ((alpha & 1) and (beta & 1) and (p & 3) == 3) else 1
    if beta & 1:
        res *= legendre_unit(ua_num, ua_den, p)
    if alpha & 1:
        res *= legendre_unit(ub_num, ub_den, p)
    return res


def hilbert_inf(a, b):
    return -1 if (a < 0 and b < 0) else 1


def self_test_hilbert():
    rng = random.Random()
    fixed_pairs = [
        (Fraction(-1), Fraction(-1)),
        (Fraction(2), Fraction(-1)),
        (Fraction(2), Fraction(3)),
        (Fraction(3), Fraction(5)),
        (Fraction(3), Fraction(7)),
        (Fraction(-6), Fraction(-15)),
        (Fraction(1), Fraction(-7)),
        (Fraction(-2, 3), Fraction(5, 7)),
    ]
    pairs = list(fixed_pairs)
    for _ in range(150):
        a = rng.randint(-100000, 100000)
        b = rng.randint(-100000, 100000)
        if a == 0:
            a = 1
        if b == 0:
            b = -1
        pairs.append((Fraction(a), Fraction(b)))
    for _ in range(50):
        an = rng.randint(-10000, 10000) or 1
        ad = rng.randint(1, 10000)
        bn = rng.randint(-10000, 10000) or -1
        bd = rng.randint(1, 10000)
        pairs.append((Fraction(an, ad), Fraction(bn, bd)))

    for a, b in pairs:
        m = 2 * abs(a.numerator) * a.denominator * abs(b.numerator) * b.denominator
        ps = prime_factors(m)
        prod = hilbert_inf(a, b)
        for p in ps:
            hp = hilbert_p(a, b, p)
            hc = hilbert_sq_class(sq_class(a, p), sq_class(b, p), p)
            if hp != hc:
                raise RuntimeError(f"Hilbert class mismatch at p={p} for ({a}, {b})")
            prod *= hp
        if prod != 1:
            raise RuntimeError(f"Hilbert reciprocity failed for ({a}, {b})")


def diag_det_and_hasse(norms_list, h, p):
    det_cls = (0, 1)
    cp = 1
    for x in norms_list:
        xc = sq_class(x, p)
        cp *= hilbert_sq_class(det_cls, xc, p)
        det_cls = mul_sq_class(det_cls, xc, p)
    if h > 0:
        neg1_cls = sq_class(-1, p)
        if h & 1:
            cp *= hilbert_sq_class(det_cls, neg1_cls, p)
            det_cls = mul_sq_class(det_cls, neg1_cls, p)
        if ((h * (h - 1)) // 2) & 1:
            cp *= hilbert_sq_class(neg1_cls, neg1_cls, p)
    return det_cls, cp


def int_det(mat):
    n = len(mat)
    if n == 0:
        return 1
    A = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            swap_row = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    swap_row = i
                    break
            if swap_row is None:
                return 0
            A[k], A[swap_row] = A[swap_row], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pivot - aik * A[k][j]) // prev_pivot
        prev_pivot = pivot
    return sign * A[n - 1][n - 1]


def mat_inv_and_det(mat):
    n = len(mat)
    if n == 0:
        return [], Fraction(1)
    A = [row[:] for row in mat]
    I = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        pivot_row = None
        for r in range(col, n):
            if A[r][col] != 0:
                pivot_row = r
                break
        if pivot_row is None:
            return None
        if pivot_row != col:
            A[col], A[pivot_row] = A[pivot_row], A[col]
            I[col], I[pivot_row] = I[pivot_row], I[col]
            det = -det
        piv = A[col][col]
        det *= piv
        inv_piv = Fraction(1) / piv
        row_a = A[col]
        row_i = I[col]
        for j in range(col, n):
            row_a[j] *= inv_piv
        for j in range(n):
            row_i[j] *= inv_piv
        for r in range(n):
            if r == col:
                continue
            factor = A[r][col]
            if factor != 0:
                ra = A[r]
                ri = I[r]
                for j in range(col, n):
                    ra[j] -= factor * row_a[j]
                for j in range(n):
                    ri[j] -= factor * row_i[j]
    return I, det


def parse_array(arr_str):
    if not isinstance(arr_str, str):
        raise ValueError("array is not a string")
    s = arr_str.strip()
    if not (s.startswith("{") and s.endswith("}")):
        raise ValueError("missing braces")
    inner = s[1:-1]
    parts = inner.split(";")
    if len(parts) != 2:
        raise ValueError("missing semicolon")
    b_toks = [t.strip() for t in parts[0].split(",")]
    c_toks = [t.strip() for t in parts[1].split(",")]
    if not b_toks or any(t == "" for t in b_toks) or any(t == "" for t in c_toks):
        raise ValueError("empty entry")
    b_raw = [int(t) for t in b_toks]
    c_raw = [int(t) for t in c_toks]
    if len(b_raw) != len(c_raw):
        raise ValueError("mismatched b and c lengths")
    d = len(b_raw)
    if any(x <= 0 for x in b_raw) or any(x <= 0 for x in c_raw):
        raise ValueError("non-positive b_i or c_i")
    if c_raw[0] != 1:
        raise ValueError("c_1 != 1")
    b = b_raw + [0]
    c = [0] + c_raw
    k_val = b[0]
    a = [k_val - b[i] - c[i] for i in range(d + 1)]
    if any(x < 0 for x in a):
        raise ValueError("negative a_i")
    k = [1]
    for i in range(1, d + 1):
        num = k[i - 1] * b[i - 1]
        if num % c[i] != 0:
            raise ValueError(f"non-integer valency k_{i}")
        k.append(num // c[i])
    return d, a, b, c, k


def eval_sturm(x, a, b, c, d):
    p_prev = 1
    p_curr = x - a[0]
    last_sign = 1
    changes = 0
    if p_curr != 0:
        s = 1 if p_curr > 0 else -1
        if s != last_sign:
            changes += 1
        last_sign = s
    for i in range(1, d + 1):
        p_next = (x - a[i]) * p_curr - b[i - 1] * c[i] * p_prev
        if p_next != 0:
            s = 1 if p_next > 0 else -1
            if s != last_sign:
                changes += 1
            last_sign = s
        p_prev, p_curr = p_curr, p_next
    return changes, p_curr


def find_integral_eigenvalues(a, b, c, d):
    k_val = b[0]
    if eval_sturm(-k_val - 1, a, b, c, d)[0] != d + 1:
        return None
    if eval_sturm(k_val, a, b, c, d)[0] != 0:
        return None
    thetas = []
    for t in range(d + 1):
        lo = -k_val - 1
        hi = k_val if t == 0 else thetas[-1] - 1
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if eval_sturm(mid, a, b, c, d)[0] <= t:
                hi = mid
            else:
                lo = mid
        _, val = eval_sturm(hi, a, b, c, d)
        if val != 0:
            return None
        thetas.append(hi)
    if thetas[0] != k_val:
        return None
    for t in range(d):
        if thetas[t] <= thetas[t + 1]:
            return None
    return thetas


def check_certificate(obj):
    if not isinstance(obj, dict):
        return "?", 1, "JSON line is not an object"
    arr_str = obj.get("array", "?")
    if not isinstance(arr_str, str):
        return "?", 1, "missing or non-string array"

    # Check 1: P, m, eigenvalues, intersection numbers
    try:
        d, a, b, c, k = parse_array(arr_str)
    except Exception as exc:
        return arr_str, 1, f"invalid intersection array ({exc})"

    N = sum(k)
    thetas = find_integral_eigenvalues(a, b, c, d)
    if thetas is None:
        return arr_str, 1, "non-integral eigenvalue"

    P_frac = []
    for t in range(d + 1):
        th = thetas[t]
        row = [Fraction(1), Fraction(th)]
        for i in range(1, d):
            nxt = ((th - a[i]) * row[i] - b[i - 1] * row[i - 1]) / c[i + 1]
            row.append(nxt)
        if (th - a[d]) * row[d] - b[d - 1] * row[d - 1] != 0:
            return arr_str, 1, "distance polynomial recurrence failed at i=d"
        P_frac.append(row)

    P = []
    for t in range(d + 1):
        row = []
        for i in range(d + 1):
            if P_frac[t][i].denominator != 1:
                return arr_str, 1, f"non-integer P[{t}][{i}]"
            row.append(P_frac[t][i].numerator)
        P.append(row)

    for t in range(d + 1):
        if P[t][0] != 1:
            return arr_str, 1, f"P[{t}][0] != 1"
    for i in range(d + 1):
        if P[0][i] != k[i]:
            return arr_str, 1, f"P[0][{i}] != k_{i}"

    m = []
    for t in range(d + 1):
        denom = Fraction(0)
        for i in range(d + 1):
            denom += Fraction(P[t][i] * P[t][i], k[i])
        if denom == 0:
            return arr_str, 1, f"zero denominator for m_{t}"
        mt = Fraction(N) / denom
        if mt.denominator != 1 or mt <= 0:
            return arr_str, 1, f"non-positive or non-integer multiplicity m_{t}"
        m.append(mt.numerator)
    if m[0] != 1 or sum(m) != N:
        return arr_str, 1, "multiplicities inconsistent with N"

    for i in range(d + 1):
        for l in range(i, d + 1):
            for h in range(d + 1):
                s = 0
                for t in range(d + 1):
                    s += m[t] * P[t][i] * P[t][l] * P[t][h]
                if s % (N * k[h]) != 0:
                    return arr_str, 1, f"non-integer intersection number p^{h}_{{{i},{l}}}"

    det_P = int_det(P)
    if det_P == 0:
        return arr_str, 1, "det P == 0"
    if det_P * det_P * math.prod(m) != (N ** (d + 1)) * math.prod(k):
        return arr_str, 1, "det P orthogonality relation failed"

    # Check 2: primes in "lattices"
    cand_primes = prime_factors(N)
    for ki in k:
        cand_primes |= prime_factors(ki)
    rem_det = abs(det_P)
    det_primes = set()
    for p in cand_primes:
        if rem_det % p == 0:
            det_primes.add(p)
            while rem_det % p == 0:
                rem_det //= p
    if rem_det > 1:
        det_primes |= prime_factors(rem_det)
    expected_primes = {2} | det_primes

    lattices_raw = obj.get("lattices")
    if not isinstance(lattices_raw, dict):
        return arr_str, 2, "missing or invalid lattices dict"
    lattices = {}
    for key, val in lattices_raw.items():
        if not isinstance(key, str) or not key.isdigit():
            return arr_str, 2, f"invalid prime key {key!r}"
        p = int(key)
        if str(p) != key or not is_prime(p):
            return arr_str, 2, f"non-prime or non-canonical key {key!r}"
        lattices[p] = val
    if set(lattices.keys()) != expected_primes:
        return arr_str, 2, "primes in lattices do not match {2} U primes(det P)"

    sorted_primes = sorted(expected_primes)

    # Check 3: D_t positive square-free with primes in expected_primes, N * prod(D_t) square
    D_list = obj.get("D")
    if not isinstance(D_list, list) or len(D_list) != d:
        return arr_str, 3, "D must be a list of length d"
    prod_D = N
    for idx, dt in enumerate(D_list, 1):
        if not is_exact_int(dt) or dt <= 0:
            return arr_str, 3, f"D_{idx} is not a positive integer"
        rem = dt
        for p in sorted_primes:
            if rem % p == 0:
                rem //= p
                if rem % p == 0:
                    return arr_str, 3, f"D_{idx} not square-free (divisible by {p}^2)"
        if rem != 1:
            return arr_str, 3, f"D_{idx} has prime factor outside lattices primes"
        prod_D *= dt
    root = math.isqrt(prod_D)
    if root * root != prod_D:
        return arr_str, 3, "N * prod(D_t) is not a perfect square"

    # Check 4: pieces at each prime p
    parsed_pieces = {}
    for p in sorted_primes:
        pieces_raw = lattices[p]
        if not isinstance(pieces_raw, list):
            return arr_str, 4, f"p={p}: pieces is not a list"
        p_parsed = []
        for piece_idx, piece in enumerate(pieces_raw):
            if not isinstance(piece, dict):
                return arr_str, 4, f"p={p} piece {piece_idx}: not an object"
            for field in ("tags", "norms", "basis", "j"):
                if field not in piece:
                    return arr_str, 4, f"p={p} piece {piece_idx}: missing {field}"
            tags = piece["tags"]
            norms_raw = piece["norms"]
            basis_raw = piece["basis"]
            j_raw = piece["j"]
            if not isinstance(tags, list) or not isinstance(norms_raw, list) or not isinstance(basis_raw, list):
                return arr_str, 4, f"p={p} piece {piece_idx}: tags/norms/basis must be lists"
            r = len(tags)
            if len(norms_raw) != r or len(basis_raw) != r:
                return arr_str, 4, f"p={p} piece {piece_idx}: mismatched dimensions"
            for tag in tags:
                if not is_exact_int(tag) or tag < 0 or tag > d:
                    return arr_str, 4, f"p={p} piece {piece_idx}: invalid tag {tag!r}"
            try:
                norms = [parse_frac(x) for x in norms_raw]
            except Exception:
                return arr_str, 4, f"p={p} piece {piece_idx}: invalid norm"
            if any(x == 0 for x in norms):
                return arr_str, 4, f"p={p} piece {piece_idx}: zero norm"
            B = []
            for row in basis_raw:
                if not isinstance(row, list) or len(row) != r:
                    return arr_str, 4, f"p={p} piece {piece_idx}: invalid basis row length"
                try:
                    B.append([parse_frac(x) for x in row])
                except Exception:
                    return arr_str, 4, f"p={p} piece {piece_idx}: invalid basis entry"
            if j_raw is None:
                j_vec = None
                if 0 in tags:
                    return arr_str, 4, f"p={p} piece {piece_idx}: piece with tag 0 has null j"
            else:
                if not isinstance(j_raw, list) or len(j_raw) != r:
                    return arr_str, 4, f"p={p} piece {piece_idx}: invalid j length"
                try:
                    j_vec = [parse_frac(x) for x in j_raw]
                except Exception:
                    return arr_str, 4, f"p={p} piece {piece_idx}: invalid j entry"
                if r == 0 or tags[0] != 0:
                    return arr_str, 4, f"p={p} piece {piece_idx}: j given but tags[0] != 0"
                if any(j_vec[y] != 0 for y in range(1, r)):
                    return arr_str, 4, f"p={p} piece {piece_idx}: j nonzero outside first coordinate"
                if j_vec[0] * j_vec[0] * norms[0] != N:
                    return arr_str, 4, f"p={p} piece {piece_idx}: j.j != N"

            # Gram matrix G = B diag(norms) B^T
            G = [[Fraction(0)] * r for _ in range(r)]
            for a_idx in range(r):
                row_a = B[a_idx]
                for b_idx in range(a_idx, r):
                    row_b = B[b_idx]
                    val = Fraction(0)
                    for y in range(r):
                        val += row_a[y] * row_b[y] * norms[y]
                    if val.denominator % p == 0:
                        return arr_str, 4, f"p={p} piece {piece_idx}: G[{a_idx}][{b_idx}] not in Z_p"
                    G[a_idx][b_idx] = val
                    G[b_idx][a_idx] = val

            inv_res = mat_inv_and_det(B)
            if inv_res is None:
                return arr_str, 4, f"p={p} piece {piece_idx}: singular basis matrix"
            B_inv, det_B = inv_res

            det_G = det_B * det_B
            for nm in norms:
                det_G *= nm
            if det_G == 0 or det_G.numerator % p == 0 or det_G.denominator % p == 0:
                return arr_str, 4, f"p={p} piece {piece_idx}: det G is not a unit in Z_p"

            if j_vec is not None:
                j0 = j_vec[0]
                coeffs = [j0 * B_inv[0][b_idx] for b_idx in range(r)]
                has_unit = False
                for coeff in coeffs:
                    if coeff.denominator % p == 0:
                        return arr_str, 4, f"p={p} piece {piece_idx}: j coefficient not in Z_p"
                    if coeff.numerator % p != 0:
                        has_unit = True
                if not has_unit:
                    return arr_str, 4, f"p={p} piece {piece_idx}: j has no unit coefficient in basis"

            # Check A_i in basis: B diag(P[tags[y]][i]) B^{-1} has entries in Z_p
            for i in range(d + 1):
                eig_diag = [P[tags[y]][i] for y in range(r)]
                for a_idx in range(r):
                    row_a = B[a_idx]
                    scaled = [row_a[y] * eig_diag[y] for y in range(r)]
                    for b_idx in range(r):
                        val = Fraction(0)
                        for y in range(r):
                            val += scaled[y] * B_inv[y][b_idx]
                        if val.denominator % p == 0:
                            return arr_str, 4, f"p={p} piece {piece_idx}: A_{i} matrix not in Z_p"

            # Extra checks for p == 2
            if p == 2:
                for a_idx in range(r):
                    row_a = B[a_idx]
                    u_dot_u = G[a_idx][a_idx]
                    u_dot_j = Fraction(0) if j_vec is None else row_a[0] * j_vec[0] * norms[0]
                    diff = u_dot_u - u_dot_j
                    if diff.denominator % 2 == 0 or diff.numerator % 2 != 0:
                        return arr_str, 4, f"p=2 piece {piece_idx}: u.u - u.j not even for basis row {a_idx}"
                    for i in range(1, d + 1):
                        val = Fraction(0)
                        for y in range(r):
                            val += row_a[y] * row_a[y] * norms[y] * P[tags[y]][i]
                        if val.denominator % 2 == 0 or val.numerator % 2 != 0:
                            return arr_str, 4, f"p=2 piece {piece_idx}: u.A_{i}u not even for basis row {a_idx}"

            p_parsed.append((tags, norms))
        parsed_pieces[p] = p_parsed

    # Check 5: tag counts, hyperbolic planes, det and Hasse invariant
    det_classes = {}
    hasse_invs = {}
    for p in sorted_primes:
        tag0_count = 0
        norms_by_tag = [[] for _ in range(d + 1)]
        for tags, norms in parsed_pieces[p]:
            for tag, nm in zip(tags, norms):
                if tag == 0:
                    tag0_count += 1
                else:
                    norms_by_tag[tag].append(nm)
        if tag0_count != 1:
            return arr_str, 5, f"p={p}: tag 0 occurs {tag0_count} times (expected 1)"
        det_classes[p] = {}
        hasse_invs[p] = {}
        for t in range(1, d + 1):
            nt = len(norms_by_tag[t])
            rem = m[t] - nt
            if rem < 0 or (rem & 1) != 0:
                return arr_str, 5, f"p={p} t={t}: m_t - n_t = {rem} not even >= 0"
            h = rem // 2
            det_cls, cp = diag_det_and_hasse(norms_by_tag[t], h, p)
            det_classes[p][t] = det_cls
            hasse_invs[p][t] = cp

    # Check 6: determinant of V_t over Q_p matches D_t up to a square
    for p in sorted_primes:
        for t in range(1, d + 1):
            if det_classes[p][t] != sq_class(D_list[t - 1], p):
                return arr_str, 6, f"p={p} t={t}: det(V_{t}) not in D_{t} * (Q_p*)^2"

    # Check 7: product of Hasse invariants over primes in lattices is 1
    for t in range(1, d + 1):
        prod_cp = 1
        for p in sorted_primes:
            prod_cp *= hasse_invs[p][t]
        if prod_cp != 1:
            return arr_str, 7, f"t={t}: product of Hasse invariants is {prod_cp} != 1"

    return arr_str, 0, "OK"


def main():
    if len(sys.argv) != 2:
        sys.stderr.write("USAGE: python3 check_certs.py CERTS.jsonl\n")
        sys.exit(2)

    self_test_hilbert()

    lines_read = 0
    ok_count = 0
    fail_count = 0

    with open(sys.argv[1], "r", encoding="utf-8") as fh:
        for raw_line in fh:
            line = raw_line.strip()
            if not line:
                continue
            lines_read += 1
            try:
                obj = json.loads(line)
            except Exception as exc:
                print(f"? FAIL check 1: invalid JSON ({exc})")
                fail_count += 1
                continue
            arr_str, status, msg = check_certificate(obj)
            if status == 0:
                print(f"{arr_str} OK")
                ok_count += 1
            else:
                print(f"{arr_str} FAIL check {status}: {msg}")
                fail_count += 1

    print(f"lines read: {lines_read}, OK: {ok_count}, failed: {fail_count}")


if __name__ == "__main__":
    main()
