# Written by Gemini 4 Neon on 25 December 2026 from the statement alone, without seeing verify.py. Unchanged except for this comment.
#   python3 second_check.py 14
import multiprocessing as mp
import sys
import time


class _BitCountMap:
    def __getitem__(self, x):
        return x.bit_count()


def construct_and_verify(n, p):
    pivots = {}
    for i in range(n):
        row = (1 << i) ^ (1 << ((i + 1) % n)) ^ (1 << p[i])
        for col, prow in pivots.items():
            if (row >> col) & 1:
                row ^= prow
        if row:
            pcol = (row & -row).bit_length() - 1
            for col in list(pivots.keys()):
                if (pivots[col] >> pcol) & 1:
                    pivots[col] ^= row
            pivots[pcol] = row

    free_cols = [c for c in range(n) if c not in pivots]
    dim = len(free_cols)
    free_idx = {c: idx for idx, c in enumerate(free_cols)}

    xs = [0] * n
    for i in range(n):
        if i in free_idx:
            xs[i] = 1 << free_idx[i]
        else:
            row = pivots[i]
            val = 0
            for idx, fc in enumerate(free_cols):
                if (row >> fc) & 1:
                    val |= 1 << idx
            xs[i] = val

    if len(p) != n or len(set(p)) != n:
        raise AssertionError("p is not a valid permutation")
    if any(x == 0 for x in xs):
        raise AssertionError("Zero vector encountered")
    if len(set(xs)) != n:
        raise AssertionError("Vectors x_i are not pairwise distinct")
    sums = [xs[i] ^ xs[(i + 1) % n] for i in range(n)]
    for i in range(n):
        if sums[i] != xs[p[i]]:
            raise AssertionError(f"Relation failed at index {i}")
    if set(sums) != set(xs):
        raise AssertionError("Set of adjacent sums does not match set of vectors")

    return dim, xs


def _apply_update(new_span, unfilled, b, lsb_to_idx, pc, n_minus_1, forb, forced):
    for nw in new_span:
        c = pc[nw]
        if c > 5:
            continue
        r = (nw >> 1) | ((nw & 1) << n_minus_1)
        if c == 3:
            adj = nw & r & unfilled
            while adj:
                lsb = adj & -adj
                adj ^= lsb
                idx = lsb_to_idx[lsb]
                forced[idx] = nw ^ b[idx]
            one = (nw ^ r) & unfilled
            while one:
                lsb = one & -one
                one ^= lsb
                idx = lsb_to_idx[lsb]
                forb[idx] |= nw ^ b[idx]
        else:
            adj = nw & r & unfilled
            while adj:
                lsb = adj & -adj
                adj ^= lsb
                idx = lsb_to_idx[lsb]
                forb[idx] |= nw ^ b[idx]


def worker(task):
    n, k0, k1 = task
    all_mask = (1 << n) - 1
    n_minus_1 = n - 1
    b = [(1 << i) | (1 << ((i + 1) % n)) for i in range(n)]
    lsb_to_idx = {1 << i: i for i in range(n)}
    if n <= 18:
        pc = bytearray(1 << n)
        for x in range(1, 1 << n):
            pc[x] = pc[x >> 1] + (x & 1)
    else:
        pc = _BitCountMap()

    forb = b[:]
    forced = [0] * n

    unfilled = all_mask ^ 1
    used = 1 << k0
    v0 = b[0] ^ (1 << k0)
    span = [0, v0]
    _apply_update([v0], unfilled, b, lsb_to_idx, pc, n_minus_1, forb, forced)

    unfilled ^= 2
    bit_k1 = 1 << k1
    used |= bit_k1
    v1 = b[1] ^ bit_k1
    if v1 != v0:
        new_span = [v1, v0 ^ v1]
        _apply_update(new_span, unfilled, b, lsb_to_idx, pc, n_minus_1, forb, forced)
        span = span + new_span

    p = [0] * n
    p[0] = k0
    p[1] = k1

    nodes = 0
    sol_count = 0
    samples = []

    def dfs(unfilled_mask, used_mask, cur_span, cur_forb, cur_forced):
        nonlocal nodes, sol_count
        nodes += 1

        best_i = -1
        best_cnt = n + 1
        best_avail = 0
        rem = unfilled_mask
        while rem:
            lsb = rem & -rem
            rem ^= lsb
            idx = lsb_to_idx[lsb]
            f = cur_forced[idx]
            if f:
                if f & used_mask:
                    return
                if best_cnt > 0:
                    best_cnt = 0
                    best_i = idx
                    best_avail = f
            else:
                avail = all_mask ^ (used_mask | cur_forb[idx])
                if not avail:
                    return
                if best_cnt > 1:
                    cnt = pc[avail]
                    if cnt < best_cnt:
                        best_cnt = cnt
                        best_i = idx
                        best_avail = avail

        new_unfilled = unfilled_mask ^ (1 << best_i)

        if best_cnt == 0:
            bit_k = best_avail
            p[best_i] = lsb_to_idx[bit_k]
            if not new_unfilled:
                nodes += 1
                sol = tuple(p)
                dim, xs = construct_and_verify(n, sol)
                sol_count += 1
                if len(samples) < 3:
                    samples.append((sol, dim, xs))
                return
            dfs(new_unfilled, used_mask | bit_k, cur_span, cur_forb, cur_forced)
            return

        if not new_unfilled:
            avail = best_avail
            while avail:
                bit_k = avail & -avail
                avail ^= bit_k
                nodes += 1
                p[best_i] = lsb_to_idx[bit_k]
                sol = tuple(p)
                dim, xs = construct_and_verify(n, sol)
                sol_count += 1
                if len(samples) < 3:
                    samples.append((sol, dim, xs))
            return

        b_best = b[best_i]
        avail = best_avail
        while avail:
            bit_k = avail & -avail
            avail ^= bit_k
            new_used = used_mask | bit_k
            v = b_best ^ bit_k
            nforb = cur_forb[:]
            nforced = cur_forced[:]
            added = []
            append = added.append
            dead = False
            for w in cur_span:
                nw = w ^ v
                append(nw)
                c = pc[nw]
                if c > 5:
                    continue
                r = (nw >> 1) | ((nw & 1) << n_minus_1)
                if c == 3:
                    adj = nw & r & new_unfilled
                    while adj:
                        lsb = adj & -adj
                        adj ^= lsb
                        idx = lsb_to_idx[lsb]
                        fv = nw ^ b[idx]
                        if fv & new_used:
                            dead = True
                            break
                        nforced[idx] = fv
                    if dead:
                        break
                    one = (nw ^ r) & new_unfilled
                    while one:
                        lsb = one & -one
                        one ^= lsb
                        idx = lsb_to_idx[lsb]
                        nf = nforb[idx] | (nw ^ b[idx])
                        nforb[idx] = nf
                        if (nf | new_used) == all_mask:
                            dead = True
                            break
                    if dead:
                        break
                else:
                    adj = nw & r & new_unfilled
                    while adj:
                        lsb = adj & -adj
                        adj ^= lsb
                        idx = lsb_to_idx[lsb]
                        nf = nforb[idx] | (nw ^ b[idx])
                        nforb[idx] = nf
                        if (nf | new_used) == all_mask:
                            dead = True
                            break
                    if dead:
                        break
            if dead:
                nodes += 1
                continue
            p[best_i] = lsb_to_idx[bit_k]
            dfs(new_unfilled, new_used, cur_span + added, nforb, nforced)

    dfs(unfilled, used, span, forb, forced)
    return sol_count, nodes, samples


def main():
    if len(sys.argv) != 2:
        print(f"Usage: {sys.argv[0]} n", file=sys.stderr)
        sys.exit(1)
    try:
        n = int(sys.argv[1])
    except ValueError:
        print("n must be an integer >= 3", file=sys.stderr)
        sys.exit(1)
    if n < 3:
        print("n must be >= 3", file=sys.stderr)
        sys.exit(1)

    t0 = time.perf_counter()

    b0 = 1 | 2
    b1 = 2 | (1 << (2 % n))
    top_nodes = 1
    tasks = []
    for k0 in range(2, n):
        top_nodes += 1
        v0 = b0 ^ (1 << k0)
        for k1 in range(n):
            if k1 == k0 or k1 == 1 or k1 == (2 % n):
                continue
            v1 = b1 ^ (1 << k1)
            diff = v0 ^ v1
            if diff == 0 or diff.bit_count() >= 3:
                tasks.append((n, k0, k1))

    total_solutions = 0
    total_nodes = top_nodes
    samples = []

    with mp.Pool(processes=6) as pool:
        for sol_count, node_count, worker_samples in pool.imap_unordered(
            worker, tasks, chunksize=1
        ):
            total_solutions += sol_count
            total_nodes += node_count
            if len(samples) < 3 and worker_samples:
                for item in worker_samples:
                    if len(samples) < 3:
                        samples.append(item)

    elapsed = time.perf_counter() - t0

    print(f"n = {n}")
    print(f"Exists: {'yes' if total_solutions > 0 else 'no'}")
    print(f"Permutations p: {total_solutions}")
    print(f"Search nodes: {total_nodes}")
    print(f"Time: {elapsed:.3f} s")
    for idx, (sol_p, dim, xs) in enumerate(samples, 1):
        vecs = [format(x, f"0{dim}b") for x in xs]
        print(f"Solution {idx} (dim = {dim}, verified):")
        print(f"  p = {list(sol_p)}")
        print(f"  x = {vecs}")


if __name__ == "__main__":
    main()
