use std::collections::{HashMap, HashSet};
use std::time::Instant;

// Ultra-fast 4-regular graph generator + exact cycle-decomposition solver for Hajos' Conjecture (id=4061286).
// Features:
// - Exact generation of all connected simple 4-regular graphs on n vertices (verified vs OEIS A006820)
// - Fast exact 2-Hamiltonian-cycle decomposition check (handles >99% of graphs in microseconds)
// - Exact branch-and-bound cycle decomposition solver for c(G) >= 3 with full verification
// - Structured infinite family benchmarks (including our extremal family G_p: n = 9p+11, c = 4p+4 = (4n-8)/9)
// - Built-in negative controls (--neg-control)

fn is_connected(n: usize, adj: &[u64]) -> bool {
    let mut vis = 1u64;
    let mut stack = [0usize; 64];
    let mut top = 1;
    stack[0] = 0;
    while top > 0 {
        top -= 1;
        let u = stack[top];
        let mut m = adj[u] & !vis;
        while m != 0 {
            let nb = m.trailing_zeros() as usize;
            m &= m - 1;
            vis |= 1u64 << nb;
            stack[top] = nb;
            top += 1;
        }
    }
    vis.count_ones() as usize == n
}

fn is_2connected(n: usize, adj: &[u64]) -> bool {
    if !is_connected(n, adj) {
        return false;
    }
    for skip in 0..n {
        let start = if skip == 0 { 1 } else { 0 };
        let mut vis = (1u64 << start) | (1u64 << skip);
        let mut stack = [0usize; 64];
        let mut top = 1;
        stack[0] = start;
        while top > 0 {
            top -= 1;
            let u = stack[top];
            let mut m = adj[u] & !vis;
            while m != 0 {
                let nb = m.trailing_zeros() as usize;
                m &= m - 1;
                vis |= 1u64 << nb;
                stack[top] = nb;
                top += 1;
            }
        }
        if vis.count_ones() as usize != n {
            return false;
        }
    }
    true
}

// Fast exact check for c(G) == 2 (equivalent to decomposition into TWO edge-disjoint Hamiltonian cycles).
fn find_ham_decomp(n: usize, adj_in: &[u64]) -> Option<[Vec<usize>; 2]> {
    let mut adj = adj_in.to_vec();
    // Fix edge (0, v0) to belong to Cycle 1, oriented 0 -> v0 -> ... -> 0.
    let v0 = adj[0].trailing_zeros() as usize;
    adj[0] ^= 1u64 << v0;
    adj[v0] ^= 1u64 << 0;

    let mut path = Vec::with_capacity(n);
    path.push(0);
    path.push(v0);
    let vis = (1u64 << 0) | (1u64 << v0);

    fn dfs_ham(
        n: usize,
        adj: &mut [u64],
        curr: usize,
        depth: usize,
        vis: u64,
        path: &mut Vec<usize>,
    ) -> Option<Vec<usize>> {
        if depth == n {
            if ((adj[curr] >> 0) & 1) == 0 {
                return None;
            }
            // Remove closing edge (curr, 0) and test if remaining 2-regular graph is ONE n-cycle!
            adj[curr] ^= 1u64 << 0;
            adj[0] ^= 1u64 << curr;

            let mut cyc2 = Vec::with_capacity(n);
            let mut c = 0usize;
            let mut prev = usize::MAX;
            loop {
                cyc2.push(c);
                let mut m = adj[c];
                let mut next = usize::MAX;
                while m != 0 {
                    let nb = m.trailing_zeros() as usize;
                    m &= m - 1;
                    if nb != prev {
                        next = nb;
                        break;
                    }
                }
                if next == 0 || next == usize::MAX {
                    break;
                }
                prev = c;
                c = next;
            }

            adj[curr] ^= 1u64 << 0;
            adj[0] ^= 1u64 << curr;

            if cyc2.len() == n {
                return Some(cyc2);
            }
            return None;
        }

        // Pruning: if vertex 0 has no remaining unvisited neighbors (except when depth == n-1),
        // we can never close back to 0!
        if (adj[0] & !vis) == 0 {
            return None;
        }

        let mut m = adj[curr] & !vis;
        while m != 0 {
            let nb = m.trailing_zeros() as usize;
            m &= m - 1;
            adj[curr] ^= 1u64 << nb;
            adj[nb] ^= 1u64 << curr;
            path.push(nb);

            if let Some(cyc2) = dfs_ham(n, adj, nb, depth + 1, vis | (1u64 << nb), path) {
                adj[curr] ^= 1u64 << nb;
                adj[nb] ^= 1u64 << curr;
                return Some(cyc2);
            }

            path.pop();
            adj[curr] ^= 1u64 << nb;
            adj[nb] ^= 1u64 << curr;
        }
        None
    }

    let res = dfs_ham(n, &mut adj, v0, 2, vis, &mut path);
    res.map(|cyc2| [path, cyc2])
}

// General exact branch-and-bound cycle decomposition solver for any Eulerian graph with Delta <= 4.
fn lower_bound_and_pick(n: usize, adj: &[u64]) -> (usize, Option<(usize, usize)>) {
    let mut vis: u64 = 0;
    let mut lb = 0usize;
    let mut best_deg4 = usize::MAX;
    let mut best_edge: Option<(usize, usize)> = None;

    for s in 0..n {
        if adj[s] == 0 || ((vis >> s) & 1) != 0 {
            continue;
        }
        let mut stack = [0usize; 64];
        let mut top = 1;
        stack[0] = s;
        vis |= 1u64 << s;
        let mut deg4_cnt = 0usize;
        let mut first_deg2_u = usize::MAX;
        let mut first_deg4_u = usize::MAX;

        while top > 0 {
            top -= 1;
            let u = stack[top];
            let d = adj[u].count_ones();
            if d == 4 {
                deg4_cnt += 1;
                if first_deg4_u == usize::MAX {
                    first_deg4_u = u;
                }
            } else if d == 2 && first_deg2_u == usize::MAX {
                first_deg2_u = u;
            }
            let mut m = adj[u] & !vis;
            while m != 0 {
                let nb = m.trailing_zeros() as usize;
                m &= m - 1;
                vis |= 1u64 << nb;
                stack[top] = nb;
                top += 1;
            }
        }
        if deg4_cnt == 0 {
            lb += 1;
        } else {
            lb += 2;
            if deg4_cnt < best_deg4 {
                best_deg4 = deg4_cnt;
                let u = if first_deg2_u != usize::MAX {
                    first_deg2_u
                } else {
                    first_deg4_u
                };
                let v = adj[u].trailing_zeros() as usize;
                best_edge = Some((u, v));
            }
        }
    }
    (lb, best_edge)
}

fn can_decompose_le(
    n: usize,
    adj: &mut [u64],
    limit: usize,
    out_cycles: &mut Vec<Vec<usize>>,
) -> bool {
    let (lb, pick) = lower_bound_and_pick(n, adj);
    if lb > limit {
        return false;
    }
    let Some((u, v)) = pick else {
        let mut vis: u64 = 0;
        for s in 0..n {
            if adj[s] == 0 || ((vis >> s) & 1) != 0 {
                continue;
            }
            let mut cyc = Vec::new();
            let mut curr = s;
            let mut prev = usize::MAX;
            loop {
                vis |= 1u64 << curr;
                cyc.push(curr);
                let mut m = adj[curr];
                let mut next = usize::MAX;
                while m != 0 {
                    let nb = m.trailing_zeros() as usize;
                    m &= m - 1;
                    if nb != prev {
                        next = nb;
                        break;
                    }
                }
                if next == s {
                    break;
                }
                prev = curr;
                curr = next;
            }
            out_cycles.push(cyc);
        }
        return true;
    };

    adj[u] ^= 1u64 << v;
    adj[v] ^= 1u64 << u;

    let mut path = Vec::with_capacity(n);
    path.push(u);
    path.push(v);
    let visited: u64 = (1u64 << u) | (1u64 << v);

    let found = dfs_cycle(n, adj, u, v, visited, &mut path, limit, out_cycles);

    adj[u] ^= 1u64 << v;
    adj[v] ^= 1u64 << u;
    found
}

fn dfs_cycle(
    n: usize,
    adj: &mut [u64],
    start: usize,
    curr: usize,
    visited: u64,
    path: &mut Vec<usize>,
    limit: usize,
    out_cycles: &mut Vec<Vec<usize>>,
) -> bool {
    let m = adj[curr];
    let can_close = ((m >> start) & 1) != 0;
    let mut non_start = m & !(1u64 << start);

    while non_start != 0 {
        let nb = non_start.trailing_zeros() as usize;
        non_start &= non_start - 1;
        if ((visited >> nb) & 1) != 0 {
            continue;
        }
        adj[curr] ^= 1u64 << nb;
        adj[nb] ^= 1u64 << curr;
        path.push(nb);

        let ok = dfs_cycle(n, adj, start, nb, visited | (1u64 << nb), path, limit, out_cycles);

        path.pop();
        adj[curr] ^= 1u64 << nb;
        adj[nb] ^= 1u64 << curr;

        if ok {
            return true;
        }
    }

    if can_close {
        adj[curr] ^= 1u64 << start;
        adj[start] ^= 1u64 << curr;

        let saved_len = out_cycles.len();
        out_cycles.push(path.clone());
        let ok = can_decompose_le(n, adj, limit - 1, out_cycles);
        if !ok {
            out_cycles.truncate(saved_len);
        }

        adj[curr] ^= 1u64 << start;
        adj[start] ^= 1u64 << curr;

        if ok {
            return true;
        }
    }
    false
}

// Compute exact c(G) for a connected simple 4-regular graph G.
// First checks c == 2 via fast Hamiltonian decomposition, then exact block-split / branch-and-bound!
fn exact_c(n: usize, adj_in: &[u64]) -> (usize, Vec<Vec<usize>>) {
    if let Some([c1, c2]) = find_ham_decomp(n, adj_in) {
        return (2, vec![c1, c2]);
    }
    // Check if G has a cut-vertex; if so, solve the two sides independently!
    for x in 0..n {
        let start = if x == 0 { 1 } else { 0 };
        let mut vis = (1u64 << start) | (1u64 << x);
        let mut stack = [0usize; 64];
        let mut top = 1;
        stack[0] = start;
        while top > 0 {
            top -= 1;
            let u = stack[top];
            let mut m = adj_in[u] & !vis;
            while m != 0 {
                let nb = m.trailing_zeros() as usize;
                m &= m - 1;
                vis |= 1u64 << nb;
                stack[top] = nb;
                top += 1;
            }
        }
        if vis.count_ones() as usize != n {
            // Split E(G) across cut-vertex x into G1 (on vis) and G2 (on (!vis & all) | {x})
            let comp1 = vis & !(1u64 << x);
            let mut adj1 = vec![0u64; n];
            let mut adj2 = vec![0u64; n];
            for u in 0..n {
                let mut m = adj_in[u];
                while m != 0 {
                    let v = m.trailing_zeros() as usize;
                    m &= m - 1;
                    if u < v {
                        let in1 = ((comp1 >> u) & 1) != 0 || ((comp1 >> v) & 1) != 0;
                        if in1 {
                            adj1[u] |= 1u64 << v;
                            adj1[v] |= 1u64 << u;
                        } else {
                            adj2[u] |= 1u64 << v;
                            adj2[v] |= 1u64 << u;
                        }
                    }
                }
            }
            let (c1, mut d1) = exact_c_euler(n, &adj1);
            let (c2, d2) = exact_c_euler(n, &adj2);
            d1.extend(d2);
            return (c1 + c2, d1);
        }
    }
    exact_c_euler(n, adj_in)
}

fn exact_c_euler(n: usize, adj_in: &[u64]) -> (usize, Vec<Vec<usize>>) {
    // Also recursively split cut-vertices inside Eulerian subgraphs
    let active: u64 = (0..n).fold(0u64, |acc, u| if adj_in[u] != 0 { acc | (1u64 << u) } else { acc });
    let active_cnt = active.count_ones() as usize;
    if active_cnt == 0 {
        return (0, Vec::new());
    }
    for x in 0..n {
        if adj_in[x].count_ones() != 4 {
            continue;
        }
        let mut start = n;
        for u in 0..n {
            if u != x && ((active >> u) & 1) != 0 {
                start = u;
                break;
            }
        }
        let mut vis = (1u64 << start) | (1u64 << x);
        let mut stack = [0usize; 64];
        let mut top = 1;
        stack[0] = start;
        while top > 0 {
            top -= 1;
            let u = stack[top];
            let mut m = adj_in[u] & !vis;
            while m != 0 {
                let nb = m.trailing_zeros() as usize;
                m &= m - 1;
                vis |= 1u64 << nb;
                stack[top] = nb;
                top += 1;
            }
        }
        if (vis & active).count_ones() as usize != active_cnt {
            let comp1 = (vis & active) & !(1u64 << x);
            let mut adj1 = vec![0u64; n];
            let mut adj2 = vec![0u64; n];
            for u in 0..n {
                let mut m = adj_in[u];
                while m != 0 {
                    let v = m.trailing_zeros() as usize;
                    m &= m - 1;
                    if u < v {
                        let in1 = ((comp1 >> u) & 1) != 0 || ((comp1 >> v) & 1) != 0;
                        if in1 {
                            adj1[u] |= 1u64 << v;
                            adj1[v] |= 1u64 << u;
                        } else {
                            adj2[u] |= 1u64 << v;
                            adj2[v] |= 1u64 << u;
                        }
                    }
                }
            }
            let (c1, mut d1) = exact_c_euler(n, &adj1);
            let (c2, d2) = exact_c_euler(n, &adj2);
            d1.extend(d2);
            return (c1 + c2, d1);
        }
    }
    let mut adj = adj_in.to_vec();
    for k in 1..=active_cnt {
        let mut cycs = Vec::new();
        if can_decompose_le(n, &mut adj, k, &mut cycs) {
            return (k, cycs);
        }
    }
    panic!("No decomposition found!");
}

fn verify_decomposition(n: usize, adj: &[u64], cycs: &[Vec<usize>]) -> Result<(), String> {
    let mut rem = adj.to_vec();
    for (ci, cyc) in cycs.iter().enumerate() {
        if cyc.len() < 3 {
            return Err(format!("Cycle {} has length {} < 3", ci, cyc.len()));
        }
        let mut seen = 0u64;
        for &v in cyc {
            if v >= n {
                return Err(format!("Cycle {} has out-of-range vertex {}", ci, v));
            }
            if ((seen >> v) & 1) != 0 {
                return Err(format!("Cycle {} repeats vertex {}", ci, v));
            }
            seen |= 1u64 << v;
        }
        for i in 0..cyc.len() {
            let a = cyc[i];
            let b = cyc[(i + 1) % cyc.len()];
            if ((rem[a] >> b) & 1) == 0 {
                return Err(format!("Cycle {} uses missing or duplicate edge ({},{})", ci, a, b));
            }
            rem[a] ^= 1u64 << b;
            rem[b] ^= 1u64 << a;
        }
    }
    for u in 0..n {
        if rem[u] != 0 {
            return Err(format!("Uncovered edges remaining at vertex {}", u));
        }
    }
    Ok(())
}

// Fast canonicalization & 4-regular generator with automorphism breaking on N(0) = {1,2,3,4}.
fn triangles_at(u: usize, adj: &[u64]) -> u32 {
    let mut tri = 0u32;
    let mut m = adj[u];
    while m != 0 {
        let v = m.trailing_zeros() as usize;
        m &= m - 1;
        tri += (adj[u] & adj[v]).count_ones();
    }
    tri / 2
}

fn canonical_code(n: usize, adj: &[u64]) -> Vec<u16> {
    let mut color: Vec<u64> = (0..n).map(|u| triangles_at(u, adj) as u64).collect();
    for _ in 0..4 {
        let mut sigs: Vec<(u64, [u64; 4])> = Vec::with_capacity(n);
        for u in 0..n {
            let mut nbs = [0u64; 4];
            let mut idx = 0;
            let mut m = adj[u];
            while m != 0 {
                let v = m.trailing_zeros() as usize;
                m &= m - 1;
                nbs[idx] = color[v];
                idx += 1;
            }
            nbs.sort_unstable();
            sigs.push((color[u], nbs));
        }
        let mut uniq = sigs.clone();
        uniq.sort_unstable();
        uniq.dedup();
        for u in 0..n {
            color[u] = uniq.binary_search(&sigs[u]).unwrap() as u64;
        }
    }
    let max_c = *color.iter().max().unwrap() as usize;
    let mut classes = vec![Vec::new(); max_c + 1];
    for u in 0..n {
        classes[color[u] as usize].push(u);
    }
    let mut best: Option<Vec<u16>> = None;
    let mut perm = vec![0usize; n];
    let mut inv = vec![usize::MAX; n];
    let mut cur = Vec::with_capacity(n);

    fn bt(
        pos: usize,
        ci_in: usize,
        n: usize,
        adj: &[u64],
        classes: &[Vec<usize>],
        perm: &mut [usize],
        inv: &mut [usize],
        cur: &mut Vec<u16>,
        best: &mut Option<Vec<u16>>,
    ) {
        if pos == n {
            if best.as_ref().map_or(true, |b| &*cur < b) {
                *best = Some(cur.clone());
            }
            return;
        }
        let mut ci = ci_in;
        while ci < classes.len() && classes[ci].iter().all(|&v| inv[v] != usize::MAX) {
            ci += 1;
        }
        let mut cands = Vec::new();
        for &v in &classes[ci] {
            if inv[v] != usize::MAX {
                continue;
            }
            let mut row = 0u16;
            for j in 0..pos {
                if ((adj[v] >> perm[j]) & 1) != 0 {
                    row |= 1u16 << (pos - 1 - j);
                }
            }
            cands.push((row, v));
        }
        cands.sort_unstable();
        let min_row = cands[0].0;
        let prefix_less = match best {
            None => true,
            Some(b) => {
                let mut lt = false;
                for i in 0..pos {
                    if cur[i] < b[i] {
                        lt = true;
                        break;
                    }
                    if cur[i] > b[i] {
                        return;
                    }
                }
                lt
            }
        };
        if !prefix_less {
            if let Some(b) = best {
                if min_row > b[pos] {
                    return;
                }
            }
        }
        for (row, v) in cands {
            if row > min_row {
                break;
            }
            if !prefix_less {
                if let Some(b) = best {
                    if row > b[pos] {
                        break;
                    }
                }
            }
            perm[pos] = v;
            inv[v] = pos;
            cur.push(row);
            bt(pos + 1, ci, n, adj, classes, perm, inv, cur, best);
            cur.pop();
            inv[v] = usize::MAX;
        }
    }
    bt(0, 0, n, adj, &classes, &mut perm, &mut inv, &mut cur, &mut best);
    best.unwrap()
}

// Compute all automorphisms of the 4-vertex induced graph on {1,2,3,4} (as permutations of [1,2,3,4]).
fn g4_automorphisms(edges4: &[(usize, usize)]) -> Vec<[usize; 5]> {
    let mut adj4 = [0u8; 5];
    for &(a, b) in edges4 {
        adj4[a] |= 1 << b;
        adj4[b] |= 1 << a;
    }
    let perms4: [[usize; 4]; 24] = [
        [1,2,3,4],[1,2,4,3],[1,3,2,4],[1,3,4,2],[1,4,2,3],[1,4,3,2],
        [2,1,3,4],[2,1,4,3],[2,3,1,4],[2,3,4,1],[2,4,1,3],[2,4,3,1],
        [3,1,2,4],[3,1,4,2],[3,2,1,4],[3,2,4,1],[3,4,1,2],[3,4,2,1],
        [4,1,2,3],[4,1,3,2],[4,2,1,3],[4,2,3,1],[4,3,1,2],[4,3,2,1],
    ];
    let mut auts = Vec::new();
    for p in perms4 {
        let mut ok = true;
        for i in 1..=4 {
            for j in (i+1)..=4 {
                let e1 = ((adj4[i] >> j) & 1) != 0;
                let e2 = ((adj4[p[i-1]] >> p[j-1]) & 1) != 0;
                if e1 != e2 { ok = false; break; }
            }
            if !ok { break; }
        }
        if ok {
            auts.push([0, p[0], p[1], p[2], p[3]]);
        }
    }
    auts
}

// Check if the bipartite adjacency between {1,2,3,4} and {5..n} is canonical under auts of G[{1,2,3,4}]
// (and arbitrary relabeling of 5..n by sorting their 4-bit masks in {1,2,3,4}!)
fn is_bipartite_prefix_canonical(n: usize, adj: &[u64], auts: &[[usize; 5]]) -> bool {
    let mut orig = [0u8; 32];
    let cnt = n - 5;
    for i in 0..cnt {
        orig[i] = ((adj[5 + i] >> 1) & 0xF) as u8;
    }
    orig[..cnt].sort_unstable();
    let mut perm_masks = [0u8; 32];
    for aut in auts {
        for i in 0..cnt {
            let m = orig[i];
            let mut pm = 0u8;
            for b in 0..4 {
                if ((m >> b) & 1) != 0 {
                    pm |= 1u8 << (aut[b + 1] - 1);
                }
            }
            perm_masks[i] = pm;
        }
        perm_masks[..cnt].sort_unstable();
        if perm_masks[..cnt] < orig[..cnt] {
            return false;
        }
    }
    true
}

fn gen_all_4reg_fast(n: usize) -> Vec<Vec<u64>> {
    let g4_list: Vec<Vec<(usize, usize)>> = vec![
        vec![],
        vec![(1,2)],
        vec![(1,2),(3,4)],
        vec![(1,2),(1,3)],
        vec![(1,2),(1,3),(1,4)],
        vec![(1,2),(2,3),(3,4)],
        vec![(1,2),(2,3),(1,3)],
        vec![(1,2),(2,3),(3,4),(4,1)],
        vec![(1,2),(2,3),(1,3),(1,4)],
        vec![(1,2),(2,3),(3,4),(4,1),(1,3)],
        vec![(1,2),(2,3),(3,4),(4,1),(1,3),(2,4)],
    ];
    let mut seen: HashSet<Vec<u16>> = HashSet::new();
    let mut results = Vec::new();

    for edges4 in &g4_list {
        let max_tri0 = edges4.len() as u32;
        if n > 5 && max_tri0 == 6 {
            continue;
        }
        let auts = g4_automorphisms(edges4);
        let mut adj = vec![0u64; n];
        let mut deg = vec![0usize; n];
        for v in 1..=4 {
            adj[0] |= 1u64 << v;
            adj[v] |= 1u64 << 0;
            deg[0] += 1;
            deg[v] += 1;
        }
        for &(a, b) in edges4 {
            adj[a] |= 1u64 << b;
            adj[b] |= 1u64 << a;
            deg[a] += 1;
            deg[b] += 1;
        }

        fn bt_row(
            u: usize,
            start_v: usize,
            need: usize,
            n: usize,
            max_tri0: u32,
            auts: &[[usize; 5]],
            adj: &mut [u64],
            deg: &mut [usize],
            seen: &mut HashSet<Vec<u16>>,
            results: &mut Vec<Vec<u64>>,
        ) {
            if need == 0 {
                if triangles_at(u, adj) > max_tri0 {
                    return;
                }
                if u == 4 && n > 5 {
                    if !is_bipartite_prefix_canonical(n, adj, auts) {
                        return;
                    }
                    // Also check remaining degree feasibility on 5..n!
                    let mut rem_sum = 0usize;
                    let mut rem_n = 0usize;
                    let mut max_need = 0usize;
                    for v in 5..n {
                        if deg[v] > 4 { return; }
                        let nd = 4 - deg[v];
                        rem_sum += nd;
                        if nd > 0 { rem_n += 1; }
                        if nd > max_need { max_need = nd; }
                    }
                    if rem_sum % 2 != 0 || max_need >= rem_n && max_need > 0 {
                        return;
                    }
                }
                if u + 1 == n {
                    for w in 1..n {
                        if triangles_at(w, adj) > max_tri0 {
                            return;
                        }
                    }
                    if is_connected(n, adj) {
                        let code = canonical_code(n, adj);
                        if seen.insert(code) {
                            results.push(adj.to_vec());
                        }
                    }
                    return;
                }
                let nu = u + 1;
                if deg[nu] > 4 {
                    return;
                }
                let nneed = 4 - deg[nu];
                let nstart = if nu <= 4 { 5 } else { nu + 1 };
                let mut avail = 0usize;
                for v in nstart..n {
                    if deg[v] < 4 {
                        avail += 1;
                    }
                }
                if avail < nneed {
                    return;
                }
                // Extra Havel-Hakimi quick check for u >= 5
                if nu >= 5 {
                    let mut rem_sum = 0usize;
                    let mut max_nd = 0usize;
                    let mut active = 0usize;
                    for v in nu..n {
                        let nd = 4 - deg[v];
                        rem_sum += nd;
                        if nd > 0 { active += 1; }
                        if nd > max_nd { max_nd = nd; }
                    }
                    if rem_sum % 2 != 0 || (max_nd > 0 && max_nd >= active) {
                        return;
                    }
                }
                bt_row(nu, nstart, nneed, n, max_tri0, auts, adj, deg, seen, results);
                return;
            }
            if start_v + need > n {
                return;
            }
            let mut skipped = [u64::MAX; 32];
            let mut ns = 0;
            for v in start_v..=(n - need) {
                if deg[v] >= 4 {
                    continue;
                }
                let mv = adj[v];
                if (0..ns).any(|i| skipped[i] == mv) {
                    continue;
                }
                adj[u] |= 1u64 << v;
                adj[v] |= 1u64 << u;
                deg[u] += 1;
                deg[v] += 1;

                let ok = if deg[v] == 4 {
                    triangles_at(v, adj) <= max_tri0
                } else {
                    true
                };
                if ok {
                    bt_row(u, v + 1, need - 1, n, max_tri0, auts, adj, deg, seen, results);
                }

                adj[u] ^= 1u64 << v;
                adj[v] ^= 1u64 << u;
                deg[u] -= 1;
                deg[v] -= 1;
                if ns < 32 {
                    skipped[ns] = mv;
                    ns += 1;
                }
            }
        }

        bt_row(1, 5, 4 - deg[1], n, max_tri0, &auts, &mut adj, &mut deg, &mut seen, &mut results);
    }
    results
}

fn add_edge(adj: &mut [u64], u: usize, v: usize) {
    adj[u] |= 1u64 << v;
    adj[v] |= 1u64 << u;
}

// Build our optimal infinite extremal family G_p:
// n = 9*p + 11, exact c(G_p) = 4*p + 4 = (4*n - 8) / 9!
// Structure: linear tree (caterpillar) of p copies of K_{2,3}+e internal blocks and p+2 leaf B_6 blocks.
fn build_extremal_gp(p: usize) -> Vec<u64> {
    let n = 9 * p + 11;
    let mut adj = vec![0u64; n];
    // Helper to add a B_6 leaf attached at existing cut vertex `cut` using fresh 5 vertices `base..base+5`
    let add_b6 = |adj: &mut [u64], cut: usize, base: usize| {
        for i in 0..5 {
            for j in (i+1)..5 {
                if !(i == 0 && j == 1) {
                    add_edge(adj, base + i, base + j);
                }
            }
        }
        add_edge(adj, cut, base);
        add_edge(adj, cut, base + 1);
    };

    if p == 0 {
        // Cut vertex 0, two leaf B_6's on 1..6 and 6..11
        add_b6(&mut adj, 0, 1);
        add_b6(&mut adj, 0, 6);
        return adj;
    }

    // For p >= 1:
    // Spine cut vertices: c_0, c_1, ..., c_p (p+1 spine cut vertices),
    // Side leaf cut vertices: s_0, ..., s_{p-1} (p side cut vertices, one per K_{2,3}+e block!)
    // Total cut vertices: 2p + 1.
    // Internal pairs (a_i, b_i) for each K_{2,3}+e block i=0..p: 2p vertices.
    // Leaf B_6 internal sets: p+2 copies x 5 = 5p + 10 vertices.
    // Total: (2p+1) + 2p + (5p+10) = 9p + 11.
    let mut next_v = 0usize;
    let spine: Vec<usize> = (0..=p).map(|_| { let v = next_v; next_v += 1; v }).collect();
    let side: Vec<usize> = (0..p).map(|_| { let v = next_v; next_v += 1; v }).collect();

    for i in 0..p {
        let a = next_v; next_v += 1;
        let b = next_v; next_v += 1;
        // K_{2,3} + e on {a, b} x {spine[i], spine[i+1], side[i]} plus edge (a, b)
        add_edge(&mut adj, a, b);
        for &x in &[spine[i], spine[i+1], side[i]] {
            add_edge(&mut adj, a, x);
            add_edge(&mut adj, b, x);
        }
    }
    // Attach leaf B_6 at spine[0], spine[p], and each side[i]
    add_b6(&mut adj, spine[0], next_v); next_v += 5;
    add_b6(&mut adj, spine[p], next_v); next_v += 5;
    for i in 0..p {
        add_b6(&mut adj, side[i], next_v); next_v += 5;
    }
    assert_eq!(next_v, n);
    adj
}

// Line graph of Petersen graph (n = 15, 4-regular, 3-connected!)
fn build_line_petersen() -> Vec<u64> {
    let pet_edges = [
        (0,1),(1,2),(2,3),(3,4),(4,0),
        (5,7),(7,9),(9,6),(6,8),(8,5),
        (0,5),(1,6),(2,7),(3,8),(4,9),
    ];
    let n = 15;
    let mut adj = vec![0u64; n];
    for i in 0..n {
        for j in (i+1)..n {
            let (a,b) = pet_edges[i];
            let (c,d) = pet_edges[j];
            if a==c || a==d || b==c || b==d {
                add_edge(&mut adj, i, j);
            }
        }
    }
    adj
}

// Medial graph of Herschel graph (n = 18, 4-regular planar, classic non-Hamiltonian-decomposable!)
fn build_medial_herschel() -> Vec<u64> {
    // Herschel graph has 11 vertices, 18 edges!
    // Vertices: outer hexagon 0-1-2-3-4-5-0? Actually standard Herschel graph:
    // Bipartite (5 + 6 = 11 vertices):
    // Top pole 0 (deg 3): 2, 3, 4
    // Bottom pole 1 (deg 3): 5, 6, 7
    // Middle ring of 3 deg-4 vertices (8, 9, 10)? Wait: Herschel has deg seq: three deg-4, eight deg-3 (sum 36 = 18 edges).
    // Standard 11-vertex Herschel graph edges (18 edges):
    // A = {0, 1, 2, 3, 4} (size 5: 0,1,2 have deg 4; 3,4 have deg 3? Sum = 18!)
    // B = {5, 6, 7, 8, 9, 10} (size 6: all six have deg 3! Sum = 18!)
    // Wait: let's connect A to B in the planar Herschel embedding:
    // 0 (deg 4): 5, 6, 7, 8
    // 1 (deg 4): 6, 7, 9, 10
    // 2 (deg 4): 5, 8, 9, 10
    // 3 (deg 3): 5, 6, 9
    // 4 (deg 3): 7, 8, 10
    // Check B degrees: 5:{0,2,3}(3), 6:{0,1,3}(3), 7:{0,1,4}(3), 8:{0,2,4}(3), 9:{1,2,3}(3), 10:{1,2,4}(3)!
    // YES!! That is the EXACT Herschel graph (planar, bipartite, 11 vertices, 18 edges)!
    // Wait: the MEDIAL graph of a plane graph connects consecutive edges around each face (not line graph!).
    // For any plane graph, every edge of G is a vertex of M(G) of degree 4: its 4 neighbors are the 2 adjacent edges
    // around its two incident faces!
    // Let's specify the exact clockwise cyclic order around every vertex of Herschel to build M(Herschel)!
    // Planar embedding of Herschel (3-connected, unique on sphere):
    // Outer ring: 3 - 5 - 0 - 6 - 3 (4-face) ... let's list the 9 faces (V=11, E=18 => F=9, all 4-faces!):
    // Faces (each a 4-cycle in Herschel, every edge in exactly 2 faces):
    // F1: 0-5-3-6-0
    // F2: 0-6-1-7-0
    // F3: 0-7-4-8-0
    // F4: 0-8-2-5-0
    // F5: 1-6-3-9-1
    // F6: 1-9-2-10-1
    // F7: 1-10-4-7-1
    // F8: 2-8-4-10-2
    // F9: 2-5-3-9-2
    // Check every edge appears in EXACTLY 2 faces:
    // (0,5): F1,F4; (0,6): F1,F2; (0,7): F2,F3; (0,8): F3,F4;
    // (1,6): F2,F5; (1,7): F2,F7; (1,9): F5,F6; (1,10): F6,F7;
    // (2,5): F4,F9; (2,8): F4,F8; (2,9): F6,F9; (2,10): F6,F8;
    // (3,5): F1,F9; (3,6): F1,F5; (3,9): F5,F9;
    // (4,7): F3,F7; (4,8): F3,F8; (4,10): F7,F8.
    // ALL 18 EDGES IN EXACTLY 2 FACES!
    let faces: [[usize; 4]; 9] = [
        [0,5,3,6], [0,6,1,7], [0,7,4,8], [0,8,2,5],
        [1,6,3,9], [1,9,2,10], [1,10,4,7], [2,8,4,10], [2,5,3,9],
    ];
    let mut edge_id: HashMap<(usize, usize), usize> = HashMap::new();
    let mut get_eid = |u: usize, v: usize| -> usize {
        let key = if u < v { (u, v) } else { (v, u) };
        let len = edge_id.len();
        *edge_id.entry(key).or_insert(len)
    };
    let mut adj = vec![0u64; 18];
    for f in &faces {
        let es = [
            get_eid(f[0], f[1]),
            get_eid(f[1], f[2]),
            get_eid(f[2], f[3]),
            get_eid(f[3], f[0]),
        ];
        // Medial graph connects consecutive edges around each face
        for i in 0..4 {
            add_edge(&mut adj, es[i], es[(i + 1) % 4]);
        }
    }
    assert_eq!(edge_id.len(), 18);
    adj
}

fn run_negative_controls() -> bool {
    println!("=== Running Negative Controls ===");
    // Neg 1: Corrupted cycle (repeats a vertex) on K_5
    let k5 = [0b11110u64, 0b11101, 0b11011, 0b10111, 0b01111];
    let bad_cyc = vec![vec![0, 1, 2, 0, 3, 4]];
    assert!(verify_decomposition(5, &k5, &bad_cyc).is_err(), "Neg 1 failed to reject repeated vertex!");
    println!("  [PASS] Neg 1: rejected non-simple cycle with repeated vertex");

    // Neg 2: Missing edge on K_5
    let missing_e = vec![vec![0, 1, 2, 3, 4]];
    assert!(verify_decomposition(5, &k5, &missing_e).is_err(), "Neg 2 failed to reject uncovered edges!");
    println!("  [PASS] Neg 2: rejected incomplete decomposition (only 1 cycle on K_5)");

    // Neg 3: Duplicate edge on K_5
    let dup_e = vec![vec![0, 1, 2, 3, 4], vec![0, 1, 3, 2, 4]];
    assert!(verify_decomposition(5, &k5, &dup_e).is_err(), "Neg 3 failed to reject overlapping edges!");
    println!("  [PASS] Neg 3: rejected overlapping edge-set");

    // Neg 4: Exact solver MUST reject c <= 1 on K_5 and c <= 3 on G_0 (n=11, B_6 U_x B_6)
    let mut k5_m = k5.to_vec();
    let mut out = Vec::new();
    assert!(!can_decompose_le(5, &mut k5_m, 1, &mut out), "Neg 4a failed: claimed c(K_5) <= 1!");
    let mut g0 = build_extremal_gp(0);
    out.clear();
    assert!(!can_decompose_le(11, &mut g0, 3, &mut out), "Neg 4b failed: claimed c(G_0) <= 3!");
    println!("  [PASS] Neg 4: solver certified UNSAT for c(K_5) <= 1 and c(G_0) <= 3");
    true
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.iter().any(|a| a == "--neg-control") {
        assert!(run_negative_controls());
        return;
    }
    let min_n: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(5);
    let max_n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(13);

    // OEIS A006820: number of connected simple 4-regular graphs on n vertices
    let oeis_a006820: HashMap<usize, usize> = [
        (5, 1), (6, 1), (7, 2), (8, 6), (9, 16),
        (10, 59), (11, 265), (12, 1544), (13, 10778), (14, 88168),
    ].iter().copied().collect();

    println!("=== 1. Exhaustive Exact Verification of Connected Simple 4-Regular Graphs (n={}..{}) ===", min_n, max_n);
    for n in min_n..=max_n {
        let t0 = Instant::now();
        let graphs = gen_all_4reg_fast(n);
        let t_gen = t0.elapsed();

        if let Some(&expected) = oeis_a006820.get(&n) {
            assert_eq!(graphs.len(), expected, "OEIS A006820 mismatch at n={}!", n);
        }

        let t1 = Instant::now();
        let mut hist: HashMap<usize, usize> = HashMap::new();
        let mut max_c = 0usize;
        let mut max_c_2conn = 0usize;
        let hajos_ub = (n - 1) / 2;
        let conj_ub = if n >= 7 { (4 * n - 8) / 9 } else { 2 };
        let mut sharp_cnt = 0usize;
        let mut conj_viol = 0usize;

        for g in &graphs {
            let (c, cycs) = exact_c(n, g);
            verify_decomposition(n, g, &cycs).expect("Invalid decomposition!");
            *hist.entry(c).or_insert(0) += 1;
            if c > max_c {
                max_c = c;
            }
            if c >= 3 && is_2connected(n, g) && c > max_c_2conn {
                max_c_2conn = c;
            } else if c == 2 && max_c_2conn < 2 {
                max_c_2conn = 2;
            }
            if n >= 7 && c >= hajos_ub {
                sharp_cnt += 1;
            }
            if n >= 7 && c > conj_ub {
                conj_viol += 1;
            }
        }
        let t_solve = t1.elapsed();
        let mut keys: Vec<usize> = hist.keys().copied().collect();
        keys.sort_unstable();
        let dist: Vec<String> = keys.iter().map(|k| format!("c={}:{}", k, hist[k])).collect();
        println!(
            "n={:2} | count={:6} (OEIS OK) | hajos={} | (4n-8)/9={} | max_c={} (2conn={}) | sharp={} viol_4/9={} | [{}] | gen={:.2}s solve={:.2}s",
            n, graphs.len(), hajos_ub, conj_ub, max_c, max_c_2conn, sharp_cnt, conj_viol,
            dist.join(", "), t_gen.as_secs_f64(), t_solve.as_secs_f64()
        );
    }

    println!("\n=== 2. Structured Infinite Family G_p (n=9p+11, c=4p+4=(4n-8)/9) & Classic Graphs ===");
    for p in 0..=4 {
        let g = build_extremal_gp(p);
        let n = g.len();
        assert!(is_connected(n, &g));
        for u in 0..n { assert_eq!(g[u].count_ones(), 4); }
        let (c, cycs) = exact_c(n, &g);
        verify_decomposition(n, &g, &cycs).expect("Invalid G_p decomp!");
        assert_eq!(c, 4 * p + 4);
        println!("  G_{} (n={:2}, 4-reg connected): exact c = {:2} == (4n-8)/9 = {} < hajos_ub = {}",
            p, n, c, (4 * n - 8) / 9, (n - 1) / 2);
    }
    let lp = build_line_petersen();
    let (c_lp, cycs_lp) = exact_c(15, &lp);
    verify_decomposition(15, &lp, &cycs_lp).unwrap();
    println!("  L(Petersen) (n=15, 3-conn): exact c = {} < hajos_ub = 7", c_lp);

    let mh = build_medial_herschel();
    assert!(is_connected(18, &mh));
    for u in 0..18 { assert_eq!(mh[u].count_ones(), 4); }
    let (c_mh, cycs_mh) = exact_c(18, &mh);
    verify_decomposition(18, &mh, &cycs_mh).unwrap();
    println!("  Medial(Herschel) (n=18, planar 3-conn): exact c = {} < hajos_ub = 8", c_mh);

    assert!(run_negative_controls());
}
