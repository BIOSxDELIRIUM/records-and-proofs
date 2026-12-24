# Written by Gemini 4 Neon on 24 December 2026 from the statement alone, without seeing verify.py. Needs cadical.
# Unchanged except for this comment. K_5 + 3 C_5 -> (3,5):   python3 third_check.py 3 5 5 4 3600
import itertools
import multiprocessing
import os
import signal
import subprocess
import sys
import tempfile
import time

_base_cnf_body = ""
_num_base_clauses = 0
_num_vars = 0
_cycles = []
_edge_var = {}
_time_limit = 0.0
_current_proc = None
_current_tmp = None


def _handle_sigterm(signum, frame):
    proc = _current_proc
    if proc is not None:
        try:
            proc.kill()
        except OSError:
            pass
    tmp = _current_tmp
    if tmp is not None:
        try:
            os.unlink(tmp)
        except OSError:
            pass
    os._exit(1)


def init_worker(base_cnf_body, num_base_clauses, num_vars, cycles, edge_var, time_limit):
    global _base_cnf_body, _num_base_clauses, _num_vars, _cycles, _edge_var, _time_limit
    _base_cnf_body = base_cnf_body
    _num_base_clauses = num_base_clauses
    _num_vars = num_vars
    _cycles = cycles
    _edge_var = edge_var
    _time_limit = time_limit
    if hasattr(signal, "SIGTERM"):
        signal.signal(signal.SIGTERM, _handle_sigterm)


def build_graph(m):
    n = m + 15
    km = list(range(m))
    cycles = [list(range(m + 5 * i, m + 5 * (i + 1))) for i in range(3)]
    adj = [set() for _ in range(n)]

    def add_edge(u, v):
        adj[u].add(v)
        adj[v].add(u)

    for i in range(m):
        for j in range(i + 1, m):
            add_edge(i, j)

    for cyc in cycles:
        for k in range(5):
            add_edge(cyc[k], cyc[(k + 1) % 5])

    parts = [km, cycles[0], cycles[1], cycles[2]]
    for p1 in range(len(parts)):
        for p2 in range(p1 + 1, len(parts)):
            for u in parts[p1]:
                for v in parts[p2]:
                    add_edge(u, v)

    edges = [(u, v) for u in range(n) for v in sorted(adj[u]) if u < v]
    edge_var = {e: idx + 1 for idx, e in enumerate(edges)}
    return n, cycles, adj, edges, edge_var


def find_cliques(adj, size):
    n = len(adj)
    if size < 0 or size > n:
        return []
    if size == 0:
        return [()]
    cliques = []

    def dfs(current, candidates):
        need = size - len(current)
        if need == 0:
            cliques.append(tuple(current))
            return
        if len(candidates) < need:
            return
        for i in range(len(candidates) - need + 1):
            v = candidates[i]
            adj_v = adj[v]
            next_cands = [u for u in candidates[i + 1:] if u in adj_v]
            current.append(v)
            dfs(current, next_cands)
            current.pop()

    dfs([], list(range(n)))
    return cliques


def generate_compositions(k, total):
    if k == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in generate_compositions(k - 1, total - x):
            yield (x,) + rest


def apply_symmetry(tup, perm, flip):
    res = [0] * 6
    for i in range(3):
        for c in range(2):
            res[2 * perm[i] + (c ^ flip)] = tup[2 * i + c]
    return tuple(res)


def compute_orbits(m, swap_colors):
    all_tuples = list(generate_compositions(6, m))
    perms = list(itertools.permutations((0, 1, 2)))
    flips = (0, 1) if swap_colors else (0,)

    seen = set()
    representatives = []
    for tup in all_tuples:
        if tup in seen:
            continue
        orbit = {apply_symmetry(tup, perm, flip) for perm in perms for flip in flips}
        seen.update(orbit)
        representatives.append(min(orbit))
    return all_tuples, representatives


def build_base_cnf(cliques_a, cliques_b, edge_var):
    lines = []
    for clique in cliques_a:
        lits = [str(-edge_var[(u, v)]) for u, v in itertools.combinations(clique, 2)]
        lits.append("0\n")
        lines.append(" ".join(lits))
    for clique in cliques_b:
        lits = [str(edge_var[(u, v)]) for u, v in itertools.combinations(clique, 2)]
        lits.append("0\n")
        lines.append(" ".join(lits))
    return "".join(lines), len(lines)


def lex_le_clauses(vec_a, vec_b, length=7):
    clauses = []
    limit = min(length, len(vec_a), len(vec_b))
    for k in range(limit):
        ak = vec_a[k]
        bk = vec_b[k]
        for mask in range(1 << k):
            clause = []
            for j in range(k):
                if (mask >> j) & 1:
                    clause.append(-vec_a[j])
                    clause.append(-vec_b[j])
                else:
                    clause.append(vec_a[j])
                    clause.append(vec_b[j])
            clause.append(-ak)
            clause.append(bk)
            clauses.append(clause)
    return clauses


def build_case_clauses(case_tuple, cycles, edge_var):
    extra_clauses = []
    v_idx = 0
    for cycle_idx in range(3):
        other_verts = [w for ci in range(3) if ci != cycle_idx for w in cycles[ci]]
        other_verts_7 = other_verts[:7]
        for color_idx in range(2):
            count = case_tuple[2 * cycle_idx + color_idx]
            is_red = color_idx == 0
            group = list(range(v_idx, v_idx + count))
            v_idx += count

            for v in group:
                for w in cycles[cycle_idx]:
                    var = edge_var[(v, w)]
                    extra_clauses.append([var if is_red else -var])

            for idx in range(len(group) - 1):
                u = group[idx]
                v = group[idx + 1]
                vec_u = [edge_var[(u, w)] for w in other_verts_7]
                vec_v = [edge_var[(v, w)] for w in other_verts_7]
                extra_clauses.extend(lex_le_clauses(vec_u, vec_v, 7))
    return extra_clauses


def solve_case(task):
    global _current_proc, _current_tmp
    case_idx, case_tuple = task
    t0 = time.monotonic()

    extra_clauses = build_case_clauses(case_tuple, _cycles, _edge_var)
    total_clauses = _num_base_clauses + len(extra_clauses)

    tmp_path = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w", prefix=f"ramsey_case_{case_idx}_", suffix=".cnf", delete=False
        ) as f:
            tmp_path = f.name
            _current_tmp = tmp_path
            f.write(f"p cnf {_num_vars} {total_clauses}\n")
            f.write(_base_cnf_body)
            if extra_clauses:
                f.write("".join(" ".join(map(str, cl)) + " 0\n" for cl in extra_clauses))

        proc = subprocess.Popen(
            ["cadical", "-q", tmp_path],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        _current_proc = proc
        try:
            stdout, stderr = proc.communicate(timeout=_time_limit)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.communicate()
            return (case_idx, case_tuple, "TIMEOUT", None, time.monotonic() - t0)
        finally:
            _current_proc = None

        rc = proc.returncode
        elapsed = time.monotonic() - t0
        if rc == 20:
            return (case_idx, case_tuple, "UNSAT", None, elapsed)
        if rc == 10:
            assignment = {}
            for line in stdout.splitlines():
                if line.startswith("v"):
                    for tok in line[1:].split():
                        lit = int(tok)
                        if lit == 0:
                            break
                        assignment[abs(lit)] = lit > 0
            return (case_idx, case_tuple, "SAT", assignment, elapsed)
        return (case_idx, case_tuple, "ERROR", f"exit code {rc}: {stderr.strip()}", elapsed)
    except FileNotFoundError:
        return (case_idx, case_tuple, "ERROR", "cadical command not found", time.monotonic() - t0)
    finally:
        _current_tmp = None
        if tmp_path is not None:
            try:
                os.unlink(tmp_path)
            except OSError:
                pass


def verify_model(n, adj, edge_colors, a, b):
    for subset in itertools.combinations(range(n), a):
        all_red = True
        for u, v in itertools.combinations(subset, 2):
            if v not in adj[u] or not edge_colors[(u, v)]:
                all_red = False
                break
        if all_red:
            return False, f"found red K_{a}: {subset}"

    for subset in itertools.combinations(range(n), b):
        all_blue = True
        for u, v in itertools.combinations(subset, 2):
            if v not in adj[u] or edge_colors[(u, v)]:
                all_blue = False
                break
        if all_blue:
            return False, f"found blue K_{b}: {subset}"

    return True, "OK"


def print_model(n, m, cycles, adj, edge_colors, case_idx, case_tuple):
    print(f"Model found in case {case_idx} with label counts {case_tuple} (order: C1-R, C1-B, C2-R, C2-B, C3-R, C3-B):")
    print(f"Vertices: K_{m} = {list(range(m))}, C5_1 = {cycles[0]}, C5_2 = {cycles[1]}, C5_3 = {cycles[2]}")
    print("Adjacency colouring matrix (R=red, B=blue, .=non-edge):")
    header = "    " + " ".join(f"{v:2d}" for v in range(n))
    print(header)
    for u in range(n):
        row = []
        for v in range(n):
            if u == v or v not in adj[u]:
                row.append(" .")
            else:
                e = (u, v) if u < v else (v, u)
                row.append(" R" if edge_colors[e] else " B")
        print(f"{u:2d}: " + " ".join(row))
    red_edges = [e for e, col in edge_colors.items() if col]
    blue_edges = [e for e, col in edge_colors.items() if not col]
    print(f"Red edges ({len(red_edges)}): {red_edges}")
    print(f"Blue edges ({len(blue_edges)}): {blue_edges}")


def main():
    if len(sys.argv) != 6:
        print(f"Usage: {sys.argv[0]} a b m num_processes time_limit", file=sys.stderr)
        sys.exit(1)

    a = int(sys.argv[1])
    b = int(sys.argv[2])
    m = int(sys.argv[3])
    num_procs = int(sys.argv[4])
    time_limit = float(sys.argv[5])

    if a < 1 or b < 1 or m < 0 or num_procs < 1 or time_limit <= 0:
        print("Invalid arguments: require a >= 1, b >= 1, m >= 0, num_processes >= 1, time_limit > 0", file=sys.stderr)
        sys.exit(1)

    start_time = time.monotonic()

    n, cycles, adj, edges, edge_var = build_graph(m)
    cliques_a = find_cliques(adj, a)
    cliques_b = cliques_a if a == b else find_cliques(adj, b)

    all_tuples, representatives = compute_orbits(m, swap_colors=(a == b))
    print(f"6-tuples: {len(all_tuples)}, Orbits: {len(representatives)}", flush=True)

    base_cnf_body, num_base_clauses = build_base_cnf(cliques_a, cliques_b, edge_var)
    num_vars = len(edges)
    total_cases = len(representatives)
    tasks = [(idx + 1, tup) for idx, tup in enumerate(representatives)]

    verdict = None
    completed = 0
    timed_out = []
    errors = []

    pool = multiprocessing.Pool(
        processes=min(num_procs, max(1, total_cases)),
        initializer=init_worker,
        initargs=(base_cnf_body, num_base_clauses, num_vars, cycles, edge_var, time_limit),
    )
    pool_closed = False
    try:
        for case_idx, case_tuple, status, payload, case_time in pool.imap_unordered(solve_case, tasks):
            completed += 1
            if status == "SAT":
                pool.terminate()
                pool.join()
                pool_closed = True

                edge_colors = {e: payload.get(var, False) for e, var in edge_var.items()}
                ok, msg = verify_model(n, adj, edge_colors, a, b)
                if not ok:
                    print(f"ERROR: brute-force check failed on case {case_idx} {case_tuple}: {msg}", file=sys.stderr, flush=True)
                    verdict = "UNKNOWN"
                else:
                    print(f"Brute-force verification over all {a}-subsets and {b}-subsets: PASSED", flush=True)
                    print_model(n, m, cycles, adj, edge_colors, case_idx, case_tuple)
                    verdict = "FALSE"
                break
            elif status == "TIMEOUT":
                timed_out.append((case_idx, case_tuple))
                print(
                    f"Case {case_idx}/{total_cases} {case_tuple}: TIME LIMIT EXCEEDED ({case_time:.2f}s)",
                    flush=True,
                )
            elif status == "ERROR":
                errors.append((case_idx, case_tuple, payload))
                print(
                    f"Case {case_idx}/{total_cases} {case_tuple}: ERROR ({payload})",
                    flush=True,
                )

            if completed % 10 == 0:
                print(
                    f"Progress: {completed}/{total_cases} cases ({time.monotonic() - start_time:.2f}s)",
                    flush=True,
                )
        else:
            pool.close()
            pool.join()
            pool_closed = True
            if timed_out or errors:
                verdict = "UNKNOWN"
            else:
                verdict = "TRUE"
    finally:
        if not pool_closed:
            pool.terminate()
            pool.join()

    total_time = time.monotonic() - start_time
    print(f"Verdict: {verdict}")
    print(f"Vertices: {n}")
    print(f"Edges: {len(edges)}")
    print(f"Cliques of size {a}: {len(cliques_a)}")
    print(f"Cliques of size {b}: {len(cliques_b)}")
    print(f"Cases: {total_cases} (completed: {completed}, timed out: {len(timed_out)})")
    print(f"Time: {total_time:.2f}s")


if __name__ == "__main__":
    main()
