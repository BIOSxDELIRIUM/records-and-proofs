# Written by Gemini 4 Neon on 24 December 2026 from the statements alone, without seeing verify.py. Needs cadical.
# Unchanged except for this comment. S1 and S2 are the first two parts of Theorem 1, S3 is the colouring of K_7 + Q,
# S4 and S5 are controls: the graphs with one vertex less must not have the property.
import multiprocessing as mp
import os
import subprocess
import tempfile
import time


def complete_graph(n):
    return [{j for j in range(n) if j != i} for i in range(n)]


def cycle_graph(n):
    adj = [set() for _ in range(n)]
    for i in range(n):
        j = (i + 1) % n
        adj[i].add(j)
        adj[j].add(i)
    return adj


def graph_Q():
    n = 13
    forbidden = {1, 5, n - 1, n - 5}
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if (j - i) % n not in forbidden:
                adj[i].add(j)
                adj[j].add(i)
    return adj


def join_graphs(*graphs):
    offsets = []
    total = 0
    for g in graphs:
        offsets.append(total)
        total += len(g)
    adj = [set() for _ in range(total)]
    for g, off in zip(graphs, offsets):
        for u, nbrs in enumerate(g):
            for v in nbrs:
                adj[off + u].add(off + v)
    for i in range(len(graphs)):
        off_i = offsets[i]
        n_i = len(graphs[i])
        for j in range(i + 1, len(graphs)):
            off_j = offsets[j]
            n_j = len(graphs[j])
            for u in range(off_i, off_i + n_i):
                for v in range(off_j, off_j + n_j):
                    adj[u].add(v)
                    adj[v].add(u)
    return adj


def find_cliques(adj, k):
    cliques = []
    current = []

    def dfs(candidates):
        need = k - len(current)
        if need == 0:
            cliques.append(tuple(current))
            return
        n_cand = len(candidates)
        if n_cand < need:
            return
        for i in range(n_cand - need + 1):
            v = candidates[i]
            nbrs = adj[v]
            current.append(v)
            nxt = [u for u in candidates[i + 1:] if u in nbrs]
            dfs(nxt)
            current.pop()

    dfs(list(range(len(adj))))
    return cliques


def build_edge_vars(adj):
    edge_var = {}
    vid = 1
    for u in range(len(adj)):
        for v in sorted(adj[u]):
            if u < v:
                edge_var[(u, v)] = vid
                vid += 1
    return edge_var


def build_base_clauses(edge_var, cliques_a, cliques_b):
    clauses = []
    for c in cliques_a:
        a = len(c)
        clauses.append(
            [-edge_var[(c[i], c[j])] for i in range(a) for j in range(i + 1, a)]
        )
    for c in cliques_b:
        b = len(c)
        clauses.append(
            [edge_var[(c[i], c[j])] for i in range(b) for j in range(i + 1, b)]
        )
    return clauses


def format_clauses(clauses):
    return "".join(f"{' '.join(map(str, cl))} 0\n" for cl in clauses)


def lex_leq_clauses(xs, ys):
    clauses = []
    for i in range(len(xs)):
        for mask in range(1 << i):
            clause = []
            for j in range(i):
                if (mask >> j) & 1:
                    clause.append(-xs[j])
                    clause.append(-ys[j])
                else:
                    clause.append(xs[j])
                    clause.append(ys[j])
            clause.append(-xs[i])
            clause.append(ys[i])
            clauses.append(clause)
    return clauses


def run_cadical(num_vars, num_clauses, base_body, extra_body=""):
    fd, path = tempfile.mkstemp(suffix=".cnf")
    try:
        with os.fdopen(fd, "w") as f:
            f.write(f"p cnf {num_vars} {num_clauses}\n")
            f.write(base_body)
            if extra_body:
                f.write(extra_body)
        proc = subprocess.run(
            ["cadical", "-q", path],
            capture_output=True,
            text=True,
        )
        if proc.returncode == 20:
            return 20, None
        if proc.returncode == 10:
            model = {}
            for line in proc.stdout.splitlines():
                if line.startswith("v"):
                    for tok in line[1:].split():
                        lit = int(tok)
                        if lit != 0:
                            model[abs(lit)] = lit > 0
            return 10, model
        raise RuntimeError(
            f"cadical exited with code {proc.returncode}: {proc.stderr}"
        )
    finally:
        if os.path.exists(path):
            os.unlink(path)


def verify_model(adj, edge_var, model, cliques_a, cliques_b):
    color = {e: model.get(var, False) for e, var in edge_var.items()}
    for c in cliques_a:
        a = len(c)
        all_red = True
        for i in range(a):
            for j in range(i + 1, a):
                u, v = c[i], c[j]
                if v not in adj[u]:
                    raise AssertionError(f"Invalid clique of size {a}: {c}")
                if not color[(u, v)]:
                    all_red = False
                    break
            if not all_red:
                break
        if all_red:
            raise AssertionError(f"Model contains red K_{a}: {c}")
    for c in cliques_b:
        b = len(c)
        all_blue = True
        for i in range(b):
            for j in range(i + 1, b):
                u, v = c[i], c[j]
                if v not in adj[u]:
                    raise AssertionError(f"Invalid clique of size {b}: {c}")
                if color[(u, v)]:
                    all_blue = False
                    break
            if not all_blue:
                break
        if all_blue:
            raise AssertionError(f"Model contains blue K_{b}: {c}")


def tuples_sum_4(m):
    res = []
    for n0 in range(m + 1):
        for n1 in range(m - n0 + 1):
            for n2 in range(m - n0 - n1 + 1):
                n3 = m - n0 - n1 - n2
                res.append((n0, n1, n2, n3))
    return res


_WORKER_STATE = {}


def _init_worker(num_vars, num_base_clauses, base_body, edge_var, m):
    _WORKER_STATE["num_vars"] = num_vars
    _WORKER_STATE["num_base_clauses"] = num_base_clauses
    _WORKER_STATE["base_body"] = base_body
    _WORKER_STATE["edge_var"] = edge_var
    _WORKER_STATE["m"] = m


def _solve_case(counts):
    num_vars = _WORKER_STATE["num_vars"]
    num_base_clauses = _WORKER_STATE["num_base_clauses"]
    base_body = _WORKER_STATE["base_body"]
    edge_var = _WORKER_STATE["edge_var"]
    m = _WORKER_STATE["m"]

    c1r, c1b, c2r, c2b = counts
    cycle1 = list(range(m, m + 5))
    cycle2 = list(range(m + 5, m + 10))

    extra = []
    pos = 0
    groups = (
        (c1r, cycle1, 1, cycle2),
        (c1b, cycle1, -1, cycle2),
        (c2r, cycle2, 1, cycle1),
        (c2b, cycle2, -1, cycle1),
    )
    for count, fixed_cycle, sign, other_cycle in groups:
        verts = list(range(pos, pos + count))
        pos += count
        for v in verts:
            for u in fixed_cycle:
                extra.append([sign * edge_var[(v, u)]])
        for i in range(len(verts) - 1):
            xs = [edge_var[(verts[i], u)] for u in other_cycle]
            ys = [edge_var[(verts[i + 1], u)] for u in other_cycle]
            extra.extend(lex_leq_clauses(xs, ys))

    extra_body = format_clauses(extra)
    return run_cadical(num_vars, num_base_clauses + len(extra), base_body, extra_body)


def solve_plain(name, desc, adj, a, b):
    t0 = time.perf_counter()
    edge_var = build_edge_vars(adj)
    cliques_a = find_cliques(adj, a)
    cliques_b = cliques_a if a == b else find_cliques(adj, b)
    base_clauses = build_base_clauses(edge_var, cliques_a, cliques_b)
    base_body = format_clauses(base_clauses)

    status, model = run_cadical(len(edge_var), len(base_clauses), base_body)
    if status == 10:
        verify_model(adj, edge_var, model, cliques_a, cliques_b)
        verdict = "FALSE"
    else:
        verdict = "TRUE"

    elapsed = time.perf_counter() - t0
    print(
        f"{name} ({desc}): {verdict} | "
        f"vertices={len(adj)}, edges={len(edge_var)}, "
        f"K_{a}={len(cliques_a)}, K_{b}={len(cliques_b)}, "
        f"cases=1, time={elapsed:.2f}s",
        flush=True,
    )


def solve_split(name, desc, m, a, b):
    t0 = time.perf_counter()
    adj = join_graphs(complete_graph(m), cycle_graph(5), cycle_graph(5))
    edge_var = build_edge_vars(adj)
    cliques_a = find_cliques(adj, a)
    cliques_b = cliques_a if a == b else find_cliques(adj, b)
    base_clauses = build_base_clauses(edge_var, cliques_a, cliques_b)
    base_body = format_clauses(base_clauses)
    cases = tuples_sum_4(m)

    sat_model = None
    done = 0
    with mp.Pool(
        processes=6,
        initializer=_init_worker,
        initargs=(len(edge_var), len(base_clauses), base_body, edge_var, m),
    ) as pool:
        for status, model in pool.imap_unordered(_solve_case, cases):
            done += 1
            if done % 20 == 0:
                print(
                    f"  {name} progress: {done}/{len(cases)} cases ({time.perf_counter() - t0:.2f}s)",
                    flush=True,
                )
            if status == 10:
                sat_model = model
                pool.terminate()
                break

    if sat_model is not None:
        verify_model(adj, edge_var, sat_model, cliques_a, cliques_b)
        verdict = "FALSE"
    else:
        verdict = "TRUE"

    elapsed = time.perf_counter() - t0
    print(
        f"{name} ({desc}): {verdict} | "
        f"vertices={len(adj)}, edges={len(edge_var)}, "
        f"K_{a}={len(cliques_a)}, K_{b}={len(cliques_b)}, "
        f"cases={len(cases)}, time={elapsed:.2f}s",
        flush=True,
    )


def main():
    solve_split("S1", "K_8 + C_5 + C_5 -> (3,5)", 8, 3, 5)
    solve_split("S2", "K_12 + C_5 + C_5 -> (4,4)", 12, 4, 4)
    solve_plain(
        "S3",
        "K_7 + Q -> (3,5)",
        join_graphs(complete_graph(7), graph_Q()),
        3,
        5,
    )
    solve_plain(
        "S4",
        "K_7 + C_5 + C_5 -> (3,5)",
        join_graphs(complete_graph(7), cycle_graph(5), cycle_graph(5)),
        3,
        5,
    )
    solve_plain(
        "S5",
        "K_11 + C_5 + C_5 -> (4,4)",
        join_graphs(complete_graph(11), cycle_graph(5), cycle_graph(5)),
        4,
        4,
    )


if __name__ == "__main__":
    main()
