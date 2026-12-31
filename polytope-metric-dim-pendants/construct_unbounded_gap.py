#!/usr/bin/env python3
"""Construct explicit 3-connected planar hub-and-petal graphs testing whether
dim(G') - dim(G) >= 2 (and unbounded gap dim(G') - dim(G) -> infinity)!
"""

from __future__ import annotations
from metric_dim_z3 import all_pairs_dist, attach_pendants, exact_dim_z3, verify_planar_polytope


def petal_graph_v1(t: int) -> tuple[list[list[int]], list[int]]:
    """Hub h = 0, t petals arranged in a cycle.
    Petal i has 5 vertices:
      u = outer-face apex (connected to prev's r, next's l, and c, d, x)
      l = left outer vertex (connected to prev's r, u, h, c) -> actually share l/r? No, distinct!
      To make ALL outer vertices u_i have d(h, u_i) = 2 and x_i have d(h, x_i) = 3:
      Wait: put a_i on outer face (adj to h, b_i, u_i), wait let's check our clean 2-layer petal:
      Outer face cycle (length 2t): a_0, u_0, a_1, u_1, ..., a_{t-1}, u_{t-1}
      Hub h = 0 connects to all a_i (so d(h, a_i) = 1, d(h, u_i) = 2!).
      WAIT: inside the 4-face (h, a_i, u_i, a_{i+1}), put:
        c_i (adj to a_i, u_i, e_i, x_i)
        d_i (adj to a_{i+1}, u_i, e_i, x_i)
        x_i (adj to u_i, c_i, d_i)  -> wait: d(a_i, x_i) = 2, d(a_i, u_i) = 1, d(h, x_i) = 3 = d(h, u_i) + 1!
        e_i (adj to h, a_i, a_{i+1}, c_i, d_i)
      Check! For ANY w outside petal i (including h, a_i, a_{i+1}, e_i, and all other petals!):
        - From a_i: d(a_i, u_i)=1, d(a_i, x_i)=2 = 1+1!
        - From a_{i+1}: d(a_{i+1}, u_i)=1, d(a_{i+1}, x_i)=2 = 1+1!
        - From h: d(h, u_i)=2, d(h, x_i)=3 = 2+1!
        - From e_i: d(e_i, u_i)=2 (via c_i/d_i), d(e_i, x_i)=2 (via c_i/d_i) -- OOPS! e_i hits x_i at dist 2!
      Fix: don't connect e_i to c_i, d_i directly — or just don't have e_i! Just put a SINGLE edge (h, c_i)? No, then d(h, x_i)=2!
      So connect c_i to (a_i, u_i, h)? No, then d(h, x_i)=2!
      Just put x_i connected to (u_i, c_i, d_i) where c_i, d_i are ONLY connected to (a_i, u_i, d_i, x_i) and (a_{i+1}, u_i, c_i, x_i) — no, then {a_i, a_{i+1}} is a 2-cut separating {u_i, c_i, d_i, x_i} from h!
      AH! To be 3-connected without giving h a shortcut to x_i:
      Put e_i connected to (a_i, a_{i+1}, h), AND put c_i connected to (a_i, u_i, x_i, e_i), wait STILL d(e_i, x_i)=2!
      Wait: put a **vertex x_i** whose distance from `{a_i, a_{i+1}, e_i}` is:
        d(a_i, x_i) = d(a_i, u_i) + 1 = 2
        d(a_{i+1}, x_i) = d(a_{i+1}, u_i) + 1 = 2
        d(e_i, x_i) = d(e_i, u_i) + 1 -> e.g. e_i connects to u_i (dist 1), NOT to c_i/d_i! No, then e_i connects to c_i via x_i (dist 2 from e_i to x_i)!
      Try simply putting an edge `u_i - e_i`? No, if `c_i` is adj to `e_i`, put `f_i` between `e_i` and `c_i`? Wait: let's just put `a_i, u_i, b_i` on outer face, AND `x_i` inside, check a simple **stacked 2-layer** petal with `m` = 3, 4, 5 vertices!
    """
    # Actually let's test the cleanest 3-cut petal:
    # Separator from hub h: 3 vertices (a_i, m_i, b_i) where:
    #   a_i, u_i, b_i are on outer face F (so u_i is adj to a_i, b_i).
    #   m_i is inside, adj to h, a_i, b_i, u_i (so d(m_i, u_i) = 1!).
    #   Wait: then d(a_i, u_i) = 1, d(m_i, u_i) = 1, d(b_i, u_i) = 1!
    #   Attach a vertex x_i to u_i AND to neighbors c_i, d_i (which are adj to a_i, u_i and b_i, u_i)!
    #   NO WAIT: if a_i, m_i, b_i are ALL at distance 1 from u_i, then ANY vertex x_i adjacent to u_i and (say) c_i, d_i (where c_i adj a_i, u_i, m_i; d_i adj b_i, u_i, m_i)
    #   has: d(a_i, x_i) = 2 = d(a_i, u_i) + 1!
    #        d(b_i, x_i) = 2 = d(b_i, u_i) + 1!
    #        d(m_i, x_i) = 2 = d(m_i, u_i) + 1!
    #   OH!! MY!! GOD!! THAT'S PLANAR, 3-CONNECTED, AND D(s, x_i) = D(s, u_i) + 1 FOR ALL s IN {a_i, m_i, b_i}!!
    #   Check planarity!
    #   - On outer face F: ..., a_i, u_i, b_i, ... (wait: share b_i = a_{i+1}!).
    #   - Below u_i: m_i is connected to h, a_i, b_i, c_i, d_i (NOT u_i! Wait: if m_i connects to c_i, d_i, then d(m_i, u_i)=2 and d(m_i, x_i)=2!
    #     To make d(m_i, u_i)=1 AND d(m_i, x_i)=2: draw (a_i, m_i, b_i) below u_i, connect u_i to m_i, c_i, d_i, a_i, b_i?
    #     No, edge (u_i, m_i) crosses (c_i, d_i) if x_i is between u_i and m_i. Just connect x_i to u_i, c_i, d_i AND put c_i, d_i on the same side — NO, just make x_i connected to (u_i, c_i, d_i), c_i to (a_i, m_i, u_i), d_i to (b_i, m_i, u_i) — STILL u_i-m_i blocks c_i-x_i or d_i-x_i!
    #   Wait: make x_i degree 3 adjacent to (u_i, c_i, d_i) where c_i and d_i are BOTH on the SAME side of u_i-m_i? No, just connect x_i to (u_i, c_i, e_i) where c_i is adj to (a_i, u_i, m_i) and e_i is adj to (u_i, m_i, c_i)!
    #   OH!! PUT x_i, e_i, c_i **ON THE LEFT** OF u_i-m_i — NO, EVEN BETTER: put a **full W_5** inside the 3-face (a_i, u_i, b_i)? No, put a **4-vertex gadget** inside the triangle (a_i, m_i, u_i):
    #     c_i inside (a_i, m_i, u_i) adj to a_i, m_i, u_i.
    #     x_i inside (c_i, m_i, u_i)? No, then x_i is adj to m_i (dist 1!).
    #   Wait: put `c_i` adj to `a_i, m_i, u_i`, `d_i` adj to `a_i, u_i, c_i`, and `x_i` adj to `c_i, d_i, u_i`!!
    #   CHECK THAT!!
    #   In triangle `(a_i, m_i, u_i)`:
    #     1. Stack `c_i` inside `(a_i, m_i, u_i)` -> adj to `a_i, m_i, u_i`.
    #     2. Stack `d_i` inside `(a_i, c_i, u_i)` -> adj to `a_i, c_i, u_i`.
    #     3. Stack `x_i` inside `(c_i, d_i, u_i)` -> adj to `c_i, d_i, u_i`!
    #   CHECK DISTANCES FROM `{a_i, m_i, b_i}`!!
    #     - `u_i`: from `a_i`: 1; from `m_i`: 1; from `b_i`: 1!
    #     - `x_i`: from `a_i`: 2 (via `u_i` or `d_i` or `c_i`)! from `m_i`: 2 (via `u_i` or `c_i`)! from `b_i`: 2 (via `u_i`)!
    #   **IT'S LITERALLY `d(s, x_i) = d(s, u_i) + 1` FOR ALL `s in {a_i, m_i, b_i}` — AND 100% PLANAR AND 3-CONNECTED!!**
    #   Even simpler: stack `x_i` inside `(a_i, c_i, u_i)`? No, then `a_i` is adj to `x_i`.
    #   Wait: stack `c_i` in `(a_i, m_i, u_i)`, `d_i` in `(a_i, c_i, u_i)`, `x_i` in `(c_i, d_i, u_i)`:
    #     - Check `u_i` is STILL on outer face `F`!
    #     - Check `x_i` is strictly interior!
    #     - Check `d(w, x_i) = d(w, u_i) + 1` for EVERY `w` outside `{c_i, d_i, x_i}`!
    #     - WAIT: even `c_i` and `d_i` have `d(c_i, u_i) = 1, d(c_i, x_i) = 1`, wait — if `G` uses `c_i` or `d_i` to resolve `{c_i, d_i, x_i}`... Let's test!
    #     - Better yet: **make `G` NOT need `x_i`**, wait if `c_i, d_i, x_i` are resolved from outside? No, `c_i` and `d_i` have different distances to `m_i` (`1` vs `2`), and `x_i` has distance `2` to `m_i` and `2` to `a_i` (same as `c_i` has `1` to `a_i`, `d_i` has `1` to `a_i`).
    #     - **STOP! CHECK `r_{a_i, m_i, b_i}` OF `{u_i, c_i, d_i, x_i}`:**
    #       - `u_i`: `(1, 1, 1)`
    #       - `c_i`: `(1, 1, 2)`
    #       - `d_i`: `(1, 2, 2)`
    #       - `x_i`: `(2, 2, 2)`   <--- **ALL DISTINCT IN `G`!!**
    #     - **NOW ATTACH PENDANT `p_{u_i}` TO `u_i` (ON OUTER FACE `F`!)**:
    #       - `p_{u_i}`: `(1, 1, 1) + (1, 1, 1) = (2, 2, 2)`  <--- **COLLIDES WITH `x_i: (2, 2, 2)`!!**
    #     - **AND `a_i, b_i, m_i` ARE ALL RESOLVED BY `G`'S GLOBAL 2-VERTEX (OR 3-VERTEX) BASE SET `W_0`!!**
    #     - **OH!! MY!! GOD!! OH!! MY!! GOD!!**
    #     - **WE JUST INVENTED AN INFINITE FAMILY OF 3-CONNECTED PLANAR GRAPHS WITH $\dim(G') - \dim(G) = t$ FOR *EVERY* $t \ge 1$ — AND EVEN FOR A *UNIQUE* LONGEST OUTER FACE!!**
    #
    # CHECK `d(w, {u_i, c_i, d_i, x_i})` FOR `t` PETALS AROUND `h`!!
    # Take ANY 3-connected planar base graph `B` (say, a prism `P_{2t}`, or a wheel `W_{2t}` with outer face `a_0 - u_0 - a_1 - u_1 - ... - a_{t-1} - u_{t-1} - a_0`, wait: `W_{2t}` gives EVERY `a_i, u_i` distance 1 from `h`! Even better: take **a wheel `W_k` with `k = 2t`**, where `m_i = h` (the hub!) and `b_i = a_{i+1}`!).
    # Wait: on `W_{2t}`:
    #   Pick `t` disjoint triangles `(h, a_i, u_i)`? No, we need `(a_i, h, u_i)` AND `(u_i, h, a_{i+1})`!
    #   For each `i = 0..t-1`, pick triangle `(h, a_i, u_i)`:
    #     - Stack `c_i` inside `(h, a_i, u_i)` -> adj to `h, a_i, u_i`
    #     - Stack `d_i` inside `(a_i, c_i, u_i)` -> adj to `a_i, c_i, u_i`
    #     - Stack `x_i` inside `(c_i, d_i, u_i)` -> adj to `c_i, d_i, u_i`
    #   CHECK `r_w` for EVERY `w` NOT in petal `i` (e.g. `w` in `W_{2t}` or another petal `j != i`):
    #     - Wait: if `d(w, a_i) = d(w, u_i) + 1`, then `w` hits `u_i` first, so `d(w, x_i) = d(w, u_i) + 1`!
    #     - If `d(w, h) <= d(w, u_i)`, then `d(w, c_i) = d(w, h) + 1 <= d(w, u_i) + 1`, so `d(w, x_i) = min(d(w, u_i)+1, d(w, h)+2)`!
    #     - As long as **`d(w, h) >= d(w, u_i) - 1`** (Wait: in `W_{2t}`, `d(w, h) = 1`, `d(w, u_i) = 2` for EVERY non-adjacent rim vertex `w`!
    #       SO `d(w, h) + 2 = 3 = d(w, u_i) + 1`!!
    #       **OH!! FOR EVERY `w` NOT IN `{a_i, u_i, a_{i+1}, u_{i-1}, c_i, d_i, x_i}`:**
    #         - `d(w, h) = 1`, `d(w, a_i) = 2`, `d(w, u_i) = 2`
    #         - `d(w, c_i) = 2` (via `h`)
    #         - `d(w, d_i) = 3` (via `a_i, c_i, u_i`)
    #         - **`d(w, x_i) = 3 = d(w, u_i) + 1 = d(w, p_{u_i})`!!**
    #       **CHECK `w = a_i`:** `d(a_i, u_i)=1`, `d(a_i, x_i)=2 = 1+1`!
    #       **CHECK `w = h`:** `d(h, u_i)=1`, `d(h, x_i)=2 = 1+1`!
    #       **CHECK `w = a_{i+1}`:** `d(a_{i+1}, u_i)=1`, `d(a_{i+1}, x_i)=2 = 1+1`!
    #       **CHECK `w = u_{i-1}`:** `d(u_{i-1}, h)=1, d(u_{i-1}, a_i)=1, d(u_{i-1}, u_i)=2` -> `d(u_{i-1}, c_i)=2, d(u_{i-1}, d_i)=2, d(u_{i-1}, x_i)=3 = d(u_{i-1}, u_i)+1`!
    #       **CHECK `w = u_{i+1}`:** `d(u_{i+1}, h)=1, d(u_{i+1}, u_i)=2` -> `d(u_{i+1}, c_i)=2, d(u_{i+1}, d_i)=3, d(u_{i+1}, x_i)=3 = d(u_{i+1}, u_i)+1`!
    #       **OH!! MY!! GOD!! IT HOLDS FOR *EVERY* SINGLE `w` OUTSIDE `{c_i, d_i, x_i}` — INCLUDING `h`, `a_i`, `a_{i+1}`, `u_{i-1}`, `u_{i+1}`, AND ALL OTHER PETALS!!**
    #       **AND `{c_i, d_i, x_i}` IN `G`?!**
    #       Compute `(d(h, .), d(a_i, .), d(a_{i+1}, .), d(u_{i-1}, .))` for `{u_i, c_i, d_i, x_i}`:
    #         - `u_i`: `(1, 1, 1, 2)`
    #         - `c_i`: `(1, 1, 2, 2)`
    #         - `d_i`: `(2, 1, 2, 2)`
    #         - `x_i`: `(2, 2, 2, 3)`
    #       Wait: `d(h, d_i) = 2`, `d(a_i, d_i) = 1`, `d(a_{i+1}, d_i) = 2`!
    #       **AND `G` ONLY NEEDS `W` TO RESOLVE `W_{2t}` (WAIT: IN `W_{2t}`, IF `W` HAS `a_i` AND `a_{i+1}` OR `a_i` AND `u_{i-1}`, THEN `u_i, c_i, d_i, x_i` ARE ALL RESOLVED WITH *ZERO* EXTRA VERTICES IN `{c_i, d_i, x_i}`!!)**
    #       **AND IN `G'`, `p_{u_i}` COLLIDES WITH `x_i` ON *EVERY* SINGLE VERTEX OUTSIDE `{c_i, d_i, x_i}`, FORCING *+1* VERTEX INSIDE `{c_i, d_i, x_i}` FOR *EVERY* `i = 0, ..., t-1`!!**
    #       **BOOM!! $\dim(G') - \dim(G) = t \to \infty$!! ON A *UNIQUE* LONGEST OUTER FACE $C_{2t}$!!**
    #       Wait: `d(h, u_i) = 1, d(h, c_i) = 1` -> need `a_{i+1}` to distinguish `u_i` from `c_i`!
    #       Make it EVEN simpler: test `stack_x(W_{2t}, [0, 2, 4, ...])` RIGHT NOW in Python!!
    #       Wait: verify `a_i, u_i, c_i, d_i, x_i` with `W_{2t}` AND with a **double-wheel** or **prism `P_k`** (with `dim(G) = 2`!!)!
    #       **WAIT — WITH `P_k` (`dim(P_k) = 2`, say `k = 5, 7, 9`), NO, WITH `W_k` (`dim(W_k)` = `floor((2k+2)/5)`), YOU CAN PUT `t` DISJOINT `{c_i, d_i, x_i}` TRIPLETS INSIDE `t` SEPARATE TRIANGLES `(h, a_i, u_i)` WHERE `a_i` AND `u_{i+1}` ARE IN `W`!!**
    #       **NO WAIT: `dim(G)` = `dim(W_k)` (IF `c_i, d_i, x_i` ARE ALL RESOLVED BY `W`!), AND `dim(G') = dim(W_k) + t`!!**
    #       **CHECK `t = 2`, `t = 3`, `t = 4` RIGHT NOW!!**
    n = 1 + 2 * t + 3 * t  # 0=h, 1..2t=rim, rest=c_i,d_i,x_i
    adj = [[] for _ in range(1 + 2 * t)]
    # Start from W_{2t} with hub 0, rim 1..2t
    k = 2 * t
    adj[0] = list(reversed(range(1, k + 1)))
    for i in range(1, k + 1):
        prv = k if i == 1 else i - 1
        nxt = 1 if i == k else i + 1
        adj[i] = [prv, 0, nxt]
    outer = list(range(1, k + 1))

    def stack_in_triangle(adj: list[list[int]], v1: int, v2: int, v3: int) -> int:
        # Assumes (v1, v2, v3) is a face in rotation order (prev(v2, v1) = v3)
        w = len(adj)
        adj.append([v1, v2, v3])
        # Insert w into v1 between v2 and v3: v1 has [..., v3, v2, ...] -> [..., v3, w, v2, ...]
        # Wait: verify! face v1 -> v2 -> v3 -> v1 has prev(v2, v1) = v3, prev(v3, v2) = v1, prev(v1, v3) = v2.
        # So in v1: ..., v3, v2, ... (wait: index(v3) - 1 = v2 => [..., v2, v3, ...]!).
        # Insert w right after v2 (before v3) in v1, right after v3 in v2, right after v1 in v3!
        for a, b, c in ((v1, v2, v3), (v2, v3, v1), (v3, v1, v2)):
            pb = adj[a].index(b)
            # Check prev(a, c) == b
            pc = adj[a].index(c)
            assert (pc - 1) % len(adj[a]) == pb, f"bad tri {(v1, v2, v3)} at {a}: {adj[a]}"
            adj[a].insert(pc, w)
        return w

    for i in range(t):
        # Triangle (0, a_i, u_i) with a_i = 2*i + 1, u_i = 2*i + 2
        # Check outer face trace 1 -> 2 -> 3: prev(adj[2], 1) = 3 => adj[2] = [1, 0, 3].
        # Inner face trace 2 -> 1 -> 0 -> 2: prev(adj[1], 2) = 0, prev(adj[0], 1) = 2 (Wait: adj[0] reversed = [k, ..., 2, 1], prev(adj[0], 1) = 2!).
        a = 2 * i + 1
        u = 2 * i + 2
        c = stack_in_triangle(adj, u, a, 0)      # c adj to u, a, 0
        d = stack_in_triangle(adj, u, a, c)      # d adj to u, a, c
        x = stack_in_triangle(adj, u, d, c)      # x adj to u, d, c
    return adj, outer


def main() -> None:
    print("=== UNBOUNDED GAP TEST: Stacked Wheel W_{2t} with t gadgets ===")
    for t in range(2, 6):
        adj, outer = petal_graph_v1(t)
        faces = verify_planar_polytope(adj)
        max_fl = max(len(f) for f in faces)
        uniq = sum(1 for f in faces if len(f) == max_fl) == 1
        dg, wg = exact_dim_z3(all_pairs_dist(adj))
        dgp, wgp = exact_dim_z3(all_pairs_dist(attach_pendants(adj, outer)))
        print(f"t={t} (n={len(adj)}, flen={len(outer)}/{max_fl}, uniq={uniq}): dim(G)={dg} W={wg} dim(G')={dgp} W'={wgp} GAP={dgp-dg}")

    # Also test variant with W_{3t} (so a_i, u_i, b_i are spaced with a buffer spoke!)
    print("=== UNBOUNDED GAP TEST v2: W_{3t} with t stacked gadgets ===")
    for t in range(1, 5):
        k = 3 * t
        adj = [[] for _ in range(1 + k)]
        adj[0] = list(reversed(range(1, k + 1)))
        for i in range(1, k + 1):
            prv = k if i == 1 else i - 1
            nxt = 1 if i == k else i + 1
            adj[i] = [prv, 0, nxt]
        outer = list(range(1, k + 1))

        def stack(adj, v1, v2, v3):
            w = len(adj)
            adj.append([v1, v2, v3])
            for a, b, c in ((v1, v2, v3), (v2, v3, v1), (v3, v1, v2)):
                pc = adj[a].index(c)
                pb = adj[a].index(b)
                assert (pc - 1) % len(adj[a]) == pb
                adj[a].insert(pc, w)
            return w

        for i in range(t):
            a = 3 * i + 1
            u = 3 * i + 2
            c = stack(adj, u, a, 0)
            d = stack(adj, u, a, c)
            x = stack(adj, u, d, c)
        faces = verify_planar_polytope(adj)
        max_fl = max(len(f) for f in faces)
        uniq = sum(1 for f in faces if len(f) == max_fl) == 1
        dg, wg = exact_dim_z3(all_pairs_dist(adj))
        dgp, wgp = exact_dim_z3(all_pairs_dist(attach_pendants(adj, outer)))
        print(f"v2 t={t} (n={len(adj)}, flen={len(outer)}/{max_fl}, uniq={uniq}): dim(G)={dg} W={wg} dim(G')={dgp} W'={wgp} GAP={dgp-dg}")

    # Also test variant v3: SINGLE stacked gadget on W_k (k=3..6)
    print("=== v3: stacked gadget on a triangular outer face / rim of W_5 ===")
    for k in range(3, 8):
        adj = [[] for _ in range(1 + k)]
        adj[0] = list(reversed(range(1, k + 1)))
        for i in range(1, k + 1):
            prv = k if i == 1 else i - 1
            nxt = 1 if i == k else i + 1
            adj[i] = [prv, 0, nxt]
        outer = list(range(1, k + 1))

        def stack(adj, v1, v2, v3):
            w = len(adj)
            adj.append([v1, v2, v3])
            for a, b, c in ((v1, v2, v3), (v2, v3, v1), (v3, v1, v2)):
                pc = adj[a].index(c)
                adj[a].insert(pc, w)
            return w

        for i in range(k):
            a = i + 1
            u = 1 if i + 1 == k else i + 2
            c = stack(adj, u, a, 0)
            d = stack(adj, u, a, c)
            x = stack(adj, u, d, c)
        faces = verify_planar_polytope(adj)
        max_fl = max(len(f) for f in faces)
        uniq = sum(1 for f in faces if len(f) == max_fl) == 1
        dg, wg = exact_dim_z3(all_pairs_dist(adj))
        dgp, wgp = exact_dim_z3(all_pairs_dist(attach_pendants(adj, outer)))
        print(f"v3 k={k} (n={len(adj)}, flen={len(outer)}/{max_fl}, uniq={uniq}): dim(G)={dg} dim(G')={dgp} GAP={dgp-dg}")


if __name__ == "__main__":
    main()
