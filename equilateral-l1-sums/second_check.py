# Written by Gemini 4 Neon on 25 December 2026 from a description of Lemma 3 alone, without seeing verify.py. Needs mpmath.
# Unchanged except for this comment.   python3 second_check.py     about a minute
import mpmath as mp


def get_tetrahedron():
    s = 1 / mp.sqrt(3)
    return [
        (s, s, s),
        (s, -s, -s),
        (-s, s, -s),
        (-s, -s, s),
    ]


def compute_sigma(q):
    q_mp = mp.mpf(q)
    return (1 / q_mp) / (1 + mp.sqrt(1 - 1 / q_mp))


def build_M(w, R, Q2_minus_half, sqrt_m, v, pairs):
    pts = list(v)
    for i, j in pairs:
        ux = v[i][0] + w * v[j][0]
        uy = v[i][1] + w * v[j][1]
        uz = v[i][2] + w * v[j][2]
        unorm = mp.sqrt(ux * ux + uy * uy + uz * uz)
        pts.append((ux / unorm, uy / unorm, uz / unorm))

    M = mp.matrix(16, 16)
    half = mp.mpf("0.5")
    for p in range(16):
        M[p, p] = sqrt_m[p] * Q2_minus_half * sqrt_m[p] + half
        px, py, pz = pts[p]
        for q_idx in range(p + 1, 16):
            dx = px - pts[q_idx][0]
            dy = py - pts[q_idx][1]
            dz = pz - pts[q_idx][2]
            r = R * mp.sqrt(dx * dx + dy * dy + dz * dz)
            B_pq = Q2_minus_half + r - (r * r) / 2
            val = sqrt_m[p] * B_pq * sqrt_m[q_idx]
            M[p, q_idx] = val
            M[q_idx, p] = val
    return M


def orthonormalize_weighted(raw_funcs, sqrt_m):
    basis = []
    for func in raw_funcs:
        vec = [sqrt_m[p] * func[p] for p in range(16)]
        for u in basis:
            dot = mp.fsum(vec[p] * u[p] for p in range(16))
            vec = [vec[p] - dot * u[p] for p in range(16)]
        norm = mp.sqrt(mp.fsum(x * x for x in vec))
        basis.append([x / norm for x in vec])
    return basis


def build_subspaces(sqrt_m, pairs):
    zero = mp.mpf(0)
    one = mp.mpf(1)

    inv1 = [one if p < 4 else zero for p in range(16)]
    inv2 = [zero if p < 4 else one for p in range(16)]
    Q1 = orthonormalize_weighted([inv1, inv2], sqrt_m)

    s12 = mp.sqrt(12)
    a_vec = [mp.mpf(3) / s12, mp.mpf(-1) / s12, mp.mpf(-1) / s12, mp.mpf(-1) / s12]

    std1 = [a_vec[p] if p < 4 else zero for p in range(16)]
    std2 = [zero] * 4 + [a_vec[i] for i, _ in pairs]
    std3 = [zero] * 4 + [a_vec[j] for _, j in pairs]
    Q2 = orthonormalize_weighted([std1, std2, std3], sqrt_m)

    return Q1, Q2


def project_matrix(M, basis):
    d = len(basis)
    Mu = []
    for u in basis:
        Mu.append([mp.fsum(M[r, c] * u[c] for c in range(16)) for r in range(16)])
    return [
        [mp.fsum(basis[i][r] * Mu[j][r] for r in range(16)) for j in range(d)]
        for i in range(d)
    ]


def det2(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def det3(A):
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def solve_q(q, prev_sol=None):
    pairs = [(i, j) for i in range(4) for j in range(4) if i != j]

    def run_findroot(start, tol):
        v = get_tetrahedron()
        sigma = compute_sigma(q)
        Q2_minus_half = -mp.mpf(1) / (2 * q)
        sqrt_m = [mp.sqrt(q - 2)] * 4 + [mp.mpf(1)] * 12
        Q1, Q2_sub = build_subspaces(sqrt_m, pairs)

        def residual(w, rho):
            R = rho * sigma
            M = build_M(w, R, Q2_minus_half, sqrt_m, v, pairs)
            M1 = project_matrix(M, Q1)
            M2 = project_matrix(M, Q2_sub)
            return det2(M1), det3(M2)

        sol = mp.findroot(residual, start, tol=tol)
        return sol[0], sol[1]

    mp.mp.dps = 45
    w0 = mp.mpf("0.32") + mp.mpf("0.35") / q
    rho0 = mp.sqrt(mp.mpf(3) / 8) * (1 + mp.mpf("0.05") / q)
    starts = [(w0, rho0)]
    if prev_sol is not None:
        starts.append((+prev_sol[0], +prev_sol[1]))

    w_mid = None
    rho_mid = None
    inv_sqrt2 = 1 / mp.sqrt(2)
    for st in starts:
        try:
            w_try, rho_try = run_findroot(st, mp.mpf("1e-25"))
            if 0 < w_try < 1 and 0 < rho_try < inv_sqrt2:
                w_mid, rho_mid = w_try, rho_try
                break
        except Exception:
            continue

    if w_mid is None:
        return None, None, None, None, False

    mp.mp.dps = 85
    w_sol, rho_sol = run_findroot((+w_mid, +rho_mid), mp.mpf("1e-55"))
    sigma = compute_sigma(q)
    R_sol = rho_sol * sigma

    v = get_tetrahedron()
    Q2_minus_half = -mp.mpf(1) / (2 * q)
    sqrt_m = [mp.sqrt(q - 2)] * 4 + [mp.mpf(1)] * 12
    M = build_M(w_sol, R_sol, Q2_minus_half, sqrt_m, v, pairs)
    E = mp.eigsy(M, eigvals_only=True)
    evals = sorted(E[i] for i in range(16))

    num_small = sum(1 for e in evals if abs(e) < mp.mpf("1e-25"))
    num_large = sum(1 for e in evals if e > mp.mpf("0.05"))
    ok = (num_small == 4) and (num_large == 12) and (R_sol < sigma / mp.sqrt(2))
    return w_sol, R_sol, rho_sol, evals[4], ok


def regular_simplex(q):
    pts = []
    for u in range(q):
        coords = []
        for k in range(1, q):
            scale = 1 / mp.sqrt(2 * k * (k + 1))
            if u < k:
                coords.append(scale)
            elif u == k:
                coords.append(-k * scale)
            else:
                coords.append(mp.mpf(0))
        pts.append(coords)
    return pts


def build_block_xy(q, w, R):
    v = get_tetrahedron()
    pairs = [(i, j) for i in range(4) for j in range(4) if i != j]
    x_pts = []
    for i in range(4):
        pt = (R * v[i][0], R * v[i][1], R * v[i][2])
        for _ in range(q - 2):
            x_pts.append(pt)
    for i, j in pairs:
        ux = v[i][0] + w * v[j][0]
        uy = v[i][1] + w * v[j][1]
        uz = v[i][2] + w * v[j][2]
        unorm = mp.sqrt(ux * ux + uy * uy + uz * uz)
        x_pts.append((R * ux / unorm, R * uy / unorm, R * uz / unorm))

    N = len(x_pts)
    Q2 = mp.mpf(q - 1) / (2 * q)
    G = mp.matrix(N, N)
    for i in range(N):
        G[i, i] = Q2
        for j in range(i + 1, N):
            dx = x_pts[i][0] - x_pts[j][0]
            dy = x_pts[i][1] - x_pts[j][1]
            dz = x_pts[i][2] - x_pts[j][2]
            dist = mp.sqrt(dx * dx + dy * dy + dz * dz)
            t = 1 - dist
            val = Q2 - (t * t) / 2
            G[i, j] = val
            G[j, i] = val

    E, Q = mp.eigsy(G)
    order = sorted(range(N), key=lambda idx: E[idx], reverse=True)
    rank = 4 * q
    top_indices = order[:rank]
    sqrt_eigs = [mp.sqrt(E[idx]) for idx in top_indices]

    y_pts = [
        [sqrt_eigs[k] * Q[i, top_indices[k]] for k in range(rank)]
        for i in range(N)
    ]

    fact_err = mp.mpf(0)
    for i in range(N):
        for j in range(i, N):
            dot = mp.fsum(y_pts[i][k] * y_pts[j][k] for k in range(rank))
            err = abs(dot - G[i, j])
            if err > fact_err:
                fact_err = err
    return x_pts, y_pts, fact_err


def project_shifts_isometrically(shifts):
    m = len(shifts)
    if m <= 1:
        return [[] for _ in range(m)]
    c0 = shifts[0]
    diffs = [[shifts[k][t] - c0[t] for t in range(m)] for k in range(1, m)]
    basis = []
    for vec in diffs:
        v = list(vec)
        for u in basis:
            dot = mp.fsum(v[t] * u[t] for t in range(m))
            v = [v[t] - dot * u[t] for t in range(m)]
        norm = mp.sqrt(mp.fsum(x * x for x in v))
        basis.append([x / norm for x in v])
    projected = []
    for k in range(m):
        diff = [shifts[k][t] - c0[t] for t in range(m)]
        projected.append([mp.fsum(diff[t] * u[t] for t in range(m)) for u in basis])
    return projected


def affine_dim(points, tol):
    n = len(points)
    if n <= 1:
        return 0
    d = len(points[0])
    if d == 0:
        return 0
    mean = [mp.fsum(points[i][c] for i in range(n)) / n for c in range(d)]
    centered = [[points[i][c] - mean[c] for c in range(d)] for i in range(n)]
    C = mp.matrix(d, d)
    for r in range(d):
        for c in range(r, d):
            val = mp.fsum(centered[i][r] * centered[i][c] for i in range(n))
            C[r, c] = val
            C[c, r] = val
    E = mp.eigsy(C, eigvals_only=True)
    thresh = tol * tol
    return sum(1 for i in range(d) if E[i] > thresh)


def euclid_dist(p, q_pt):
    return mp.sqrt(mp.fsum((p[k] - q_pt[k]) ** 2 for k in range(len(p))))


def find_task_b_params(a, b):
    for q in range(3, b + 2):
        r = b - (q - 1) * (a + 1)
        if 0 <= r <= a and r % 4 == 0:
            return q, r, False
    for q in range(3, b + 2):
        r = b - (q - 1) * a
        if 0 <= r <= a - 1 and r % 4 == 0:
            return q, r, True
    raise ValueError(f"No valid decomposition found for (a, b) = ({a}, {b})")


def build_and_check_task_b(a, b, solutions, block_cache):
    mp.mp.dps = 75
    q, r, use_extra = find_task_b_params(a, b)
    a_base = a - 1 if use_extra else a
    j = r // 4
    s = a_base + 1 - r
    m = j + s

    w_sol, R_sol = solutions[q]
    w = +w_sol
    R = +R_sol
    sigma = compute_sigma(q)
    Q2 = mp.mpf(q - 1) / (2 * q)

    if q not in block_cache:
        block_cache[q] = build_block_xy(q, w, R)
    blk_x, blk_y, fact_err = block_cache[q]
    simp_y = regular_simplex(q)

    w_blk = (sigma * sigma) / 2 - R * R
    w_simp = (sigma * sigma) / 2
    weights = [w_blk] * j + [w_simp] * s

    zero = mp.mpf(0)
    shifts_raw = []
    for idx in range(m):
        vec = [zero] * m
        vec[idx] = mp.sqrt(weights[idx])
        shifts_raw.append(vec)

    shifts_proj = project_shifts_isometrically(shifts_raw)

    raw_x_pts = []
    x_pts = []
    y_pts = []

    y_block_dim = 4 * q
    y_simp_dim = q - 1

    for b_idx in range(j):
        for p_idx in range(len(blk_x)):
            x_local = [zero] * (3 * j)
            x_local[3 * b_idx : 3 * b_idx + 3] = list(blk_x[p_idx])
            raw_x_pts.append(x_local + shifts_raw[b_idx])
            if use_extra:
                x_pts.append(x_local + shifts_raw[b_idx])
            else:
                x_pts.append(x_local + shifts_proj[b_idx])

            y_vec = [zero] * b
            y_start = b_idx * y_block_dim
            y_vec[y_start : y_start + y_block_dim] = blk_y[p_idx]
            y_pts.append(y_vec)

    for s_idx in range(s):
        shift_idx = j + s_idx
        for v_idx in range(q):
            x_local = [zero] * (3 * j)
            raw_x_pts.append(x_local + shifts_raw[shift_idx])
            if use_extra:
                x_pts.append(x_local + shifts_raw[shift_idx])
            else:
                x_pts.append(x_local + shifts_proj[shift_idx])

            y_vec = [zero] * b
            y_start = j * y_block_dim + s_idx * y_simp_dim
            y_vec[y_start : y_start + y_simp_dim] = simp_y[v_idx]
            y_pts.append(y_vec)

    if use_extra:
        n_vec = [1 / mp.sqrt(wt) for wt in weights]
        n2 = mp.fsum(val * val for val in n_vec)
        target_d = 1 - mp.sqrt(Q2)
        t_val = (1 + mp.sqrt(1 + n2 * (target_d * target_d - (sigma * sigma) / 2))) / n2
        x_star = [zero] * (3 * j) + [t_val * val for val in n_vec]
        raw_x_pts.append(x_star)
        x_pts.append(x_star)
        y_pts.append([zero] * b)

    tol = mp.mpf("1e-30")
    raw_x_dim = affine_dim(raw_x_pts, tol)
    x_dim = affine_dim(x_pts, tol)
    y_dim = affine_dim(y_pts, tol)

    n_pts = len(x_pts)
    max_pair_err = mp.mpf(0)
    for i in range(n_pts):
        for k in range(i + 1, n_pts):
            d_sum = euclid_dist(x_pts[i], x_pts[k]) + euclid_dist(y_pts[i], y_pts[k])
            err = abs(d_sum - 1)
            if err > max_pair_err:
                max_pair_err = err

    ok = (
        n_pts == a + b + 1
        and len(x_pts[0]) == a
        and len(y_pts[0]) == b
        and raw_x_dim <= a
        and x_dim <= a
        and y_dim <= b
        and fact_err < tol
        and max_pair_err < tol
    )
    return {
        "a": a,
        "b": b,
        "q": q,
        "n_pts": n_pts,
        "x_dim": x_dim,
        "y_dim": y_dim,
        "fact_err": fact_err,
        "max_pair_err": max_pair_err,
        "ok": ok,
    }


def main():
    q_list = list(range(3, 61)) + [100, 300, 1000, 10000]
    solutions = {}
    prev_sol = None

    for q in q_list:
        w, R, rho, eig5, ok = solve_q(q, prev_sol=prev_sol)
        if ok:
            solutions[q] = (w, R)
            prev_sol = (w, rho)
            print(
                f"q={q} w={mp.nstr(w, 40)} R/sigma={mp.nstr(rho, 40)} "
                f"eig5={mp.nstr(eig5, 12)} OK"
            )
        else:
            print(
                f"q={q} w={mp.nstr(w, 40) if w is not None else 'None'} "
                f"R/sigma={mp.nstr(rho, 40) if rho is not None else 'None'} "
                f"eig5={mp.nstr(eig5, 12) if eig5 is not None else 'None'} FAILED"
            )

    cases = [(7, 20), (11, 28), (9, 35), (13, 46)]
    block_cache = {}
    overall_max_err = mp.mpf(0)

    for a, b in cases:
        res = build_and_check_task_b(a, b, solutions, block_cache)
        if res["max_pair_err"] > overall_max_err:
            overall_max_err = res["max_pair_err"]
        status = "OK" if res["ok"] else "FAILED"
        print(
            f"(a,b)=({a},{b}) q={res['q']} points={res['n_pts']} "
            f"dim_x={res['x_dim']}<={a} dim_y={res['y_dim']}<={b} "
            f"max_err={mp.nstr(res['max_pair_err'], 12)} {status}"
        )

    print(f"Task B largest error: {mp.nstr(overall_max_err, 12)}")


if __name__ == "__main__":
    main()
