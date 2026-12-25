// stage1_gen5reg.rs — Exact complete enumeration of all 7,849 5-regular simple graphs on 12 vertices
// (plus n=6, n=8, n=10 validation), exact |Aut(H)| via Schreier-Sims stabilizer chain,
// exact completeness verification against L(12, 5) = 2,977,635,137,862 (OEIS A338978),
// and exact double-counting computation of N_lab(r) for all r = 0..11!
//
// Zero external crates. Compile: rustc -O -C codegen-units=1 stage1_gen5reg.rs

use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

const MAXN: usize = 12;

#[derive(Clone, Copy, Eq, PartialEq, Hash, Debug)]
struct Graph {
    n: usize,
    adj: [u16; MAXN],
}

impl Graph {
    fn new(n: usize) -> Self {
        Self { n, adj: [0; MAXN] }
    }
    #[inline]
    fn add_edge(&mut self, u: usize, v: usize) {
        self.adj[u] |= 1u16 << v;
        self.adj[v] |= 1u16 << u;
    }
    fn complement(&self) -> Self {
        let mut g = Self::new(self.n);
        let full = ((1u16 << self.n) - 1) as u16;
        for u in 0..self.n {
            g.adj[u] = (full ^ self.adj[u]) & !(1u16 << u);
        }
        g
    }
    fn is_connected(&self) -> bool {
        let mut vis = 1u16;
        let mut frontier = 1u16;
        while frontier != 0 {
            let mut nxt = 0u16;
            let mut f = frontier;
            while f != 0 {
                let u = f.trailing_zeros() as usize;
                f &= f - 1;
                nxt |= self.adj[u] & !vis;
            }
            vis |= nxt;
            frontier = nxt;
        }
        vis.count_ones() as usize == self.n
    }
    #[inline]
    fn key_for_perm(&self, perm: &[u8; MAXN]) -> u128 {
        let mut key = 0u128;
        let mut bit = 0u32;
        for i in 0..self.n {
            let pi = perm[i] as usize;
            let row = self.adj[pi];
            for j in (i + 1)..self.n {
                let pj = perm[j] as usize;
                if (row >> pj) & 1 != 0 {
                    key |= 1u128 << bit;
                }
                bit += 1;
            }
        }
        key
    }
    fn is_aut(&self, sigma: &[u8; MAXN]) -> bool {
        for u in 0..self.n {
            let su = sigma[u] as usize;
            let mut mapped = 0u16;
            let mut r = self.adj[u];
            while r != 0 {
                let v = r.trailing_zeros() as usize;
                r &= r - 1;
                mapped |= 1u16 << sigma[v];
            }
            if mapped != self.adj[su] {
                return false;
            }
        }
        true
    }
}

/// Ordered partition of `0..n`: `order[cell_start..cell_end]` is each cell.
#[derive(Clone, Copy)]
struct Partition {
    n: usize,
    order: [u8; MAXN],
    // `cell_id[pos]` = starting index of the cell containing position `pos`
    // Even simpler: store `is_end: u16` bitmask where bit `pos` is 1 iff `pos` ends a cell.
    ends: u16,
}

impl Partition {
    fn unit(n: usize) -> Self {
        let mut order = [0u8; MAXN];
        for i in 0..n {
            order[i] = i as u8;
        }
        Self {
            n,
            order,
            ends: 1u16 << (n - 1),
        }
    }

    /// 1-WL equitable refinement (deterministic).
    fn refine(&mut self, g: &Graph) {
        let mut changed = true;
        while changed {
            changed = false;
            // Collect current cells as (start, end, mask)
            let mut cell_masks = [0u16; MAXN];
            let mut ncells = 0usize;
            let mut s = 0usize;
            while s < self.n {
                let mut e = s;
                let mut mask = 0u16;
                loop {
                    mask |= 1u16 << self.order[e];
                    if (self.ends >> e) & 1 != 0 {
                        break;
                    }
                    e += 1;
                }
                cell_masks[ncells] = mask;
                ncells += 1;
                s = e + 1;
            }
            if ncells == self.n {
                return;
            }
            // Split each non-singleton cell by degree signature into all cells
            let mut pos = 0usize;
            while pos < self.n {
                let mut e = pos;
                while (self.ends >> e) & 1 == 0 {
                    e += 1;
                }
                if e > pos {
                    // Compute signature for each vertex in pos..=e
                    let mut sigs = [(0u64, 0u8); MAXN];
                    let len = e - pos + 1;
                    for idx in 0..len {
                        let v = self.order[pos + idx];
                        let row = g.adj[v as usize];
                        let mut sig = 0u64;
                        for c in 0..ncells {
                            let d = (row & cell_masks[c]).count_ones() as u64;
                            sig = (sig << 4) | d;
                        }
                        sigs[idx] = (sig, v);
                    }
                    // Insertion sort by sig
                    for i in 1..len {
                        let key = sigs[i];
                        let mut j = i;
                        while j > 0 && sigs[j - 1].0 > key.0 {
                            sigs[j] = sigs[j - 1];
                            j -= 1;
                        }
                        sigs[j] = key;
                    }
                    if sigs[0].0 != sigs[len - 1].0 {
                        changed = true;
                        for idx in 0..len {
                            self.order[pos + idx] = sigs[idx].1;
                            if idx + 1 < len && sigs[idx].0 != sigs[idx + 1].0 {
                                self.ends |= 1u16 << (pos + idx);
                            }
                        }
                    }
                }
                pos = e + 1;
            }
        }
    }

    /// Individualize vertex at `target_pos` inside cell `[start..=end]`.
    fn individualize(&self, start: usize, target_pos: usize) -> Self {
        let mut p = *self;
        p.order.swap(start, target_pos);
        p.ends |= 1u16 << start;
        p
    }

    /// Find first non-singleton cell (smallest size > 1, ties by lowest start).
    fn first_nontrivial_cell(&self) -> Option<(usize, usize)> {
        let mut best: Option<(usize, usize, usize)> = None; // (size, start, end)
        let mut pos = 0usize;
        while pos < self.n {
            let mut e = pos;
            while (self.ends >> e) & 1 == 0 {
                e += 1;
            }
            let sz = e - pos + 1;
            if sz > 1 {
                match best {
                    None => best = Some((sz, pos, e)),
                    Some((bsz, _, _)) if sz < bsz => best = Some((sz, pos, e)),
                    _ => {}
                }
            }
            pos = e + 1;
        }
        best.map(|(_, s, e)| (s, e))
    }
}

/// Fast exact canonical key via equitable refinement + automorphism orbit pruning!
fn canon_key(g: &Graph) -> u128 {
    let mut part = Partition::unit(g.n);
    part.refine(g);
    let mut best_key: Option<u128> = None;
    let mut best_perm = [0u8; MAXN];
    let mut auts: Vec<[u8; MAXN]> = Vec::new();

    fn dfs(
        g: &Graph,
        part: Partition,
        best_key: &mut Option<u128>,
        best_perm: &mut [u8; MAXN],
        auts: &mut Vec<[u8; MAXN]>,
    ) {
        if let Some((s, e)) = part.first_nontrivial_cell() {
            // Collect fixed prefix vertices (all singleton cells!)
            let mut fixed_mask = 0u16;
            let mut pos = 0usize;
            while pos < g.n {
                let mut pe = pos;
                while (part.ends >> pe) & 1 == 0 {
                    pe += 1;
                }
                if pe == pos {
                    fixed_mask |= 1u16 << part.order[pos];
                }
                pos = pe + 1;
            }
            // Branch on vertices in cell [s..=e], skipping vertices in same stabilizer-orbit as explored ones
            let mut explored_mask = 0u16;
            for idx in s..=e {
                let v = part.order[idx];
                if (explored_mask >> v) & 1 != 0 {
                    continue;
                }
                let mut child = part.individualize(s, idx);
                child.refine(g);
                dfs(g, child, best_key, best_perm, auts);
                // Mark v and its orbit under current pointwise-stabilizing automorphisms
                let mut queue = 1u16 << v;
                explored_mask |= queue;
                while queue != 0 {
                    let u = queue.trailing_zeros() as usize;
                    queue &= queue - 1;
                    for aut in auts.iter() {
                        // Check aut fixes fixed_mask pointwise
                        let mut ok = true;
                        let mut fm = fixed_mask;
                        while fm != 0 {
                            let fv = fm.trailing_zeros() as usize;
                            fm &= fm - 1;
                            if aut[fv] as usize != fv {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            let img = aut[u];
                            if (explored_mask >> img) & 1 == 0 {
                                explored_mask |= 1u16 << img;
                                queue |= 1u16 << img;
                            }
                        }
                    }
                }
            }
        } else {
            let key = g.key_for_perm(&part.order);
            match *best_key {
                None => {
                    *best_key = Some(key);
                    *best_perm = part.order;
                }
                Some(bk) => {
                    if key > bk {
                        *best_key = Some(key);
                        *best_perm = part.order;
                        auts.clear();
                    } else if key == bk {
                        // Automorphism sigma mapping best_perm[i] -> part.order[i]
                        let mut sigma = [0u8; MAXN];
                        for i in 0..g.n {
                            sigma[best_perm[i] as usize] = part.order[i];
                        }
                        if g.is_aut(&sigma) && auts.len() < 256 {
                            auts.push(sigma);
                        }
                    }
                }
            }
        }
    }

    dfs(g, part, &mut best_key, &mut best_perm, &mut auts);
    best_key.unwrap()
}

/// Find ONE automorphism `sigma` of `g` satisfying `sigma[i] == fixed[i]` for `i < k`, and `sigma[k] == target`.
fn find_aut_extending(g: &Graph, k: usize, target: usize) -> Option<[u8; MAXN]> {
    let mut sigma = [0u8; MAXN];
    let mut used = 0u16;
    for i in 0..k {
        sigma[i] = i as u8;
        used |= 1u16 << i;
    }
    if (used >> target) & 1 != 0 {
        return None;
    }
    // Check edges from k to 0..k match target to 0..k
    let k_prev = g.adj[k] & ((1u16 << k) - 1);
    let t_prev = g.adj[target] & ((1u16 << k) - 1);
    if k_prev != t_prev {
        return None;
    }
    sigma[k] = target as u8;
    used |= 1u16 << target;

    // Precompute candidate masks by degree and 1-WL color? Backtrack with exact adjacency check!
    // Even better: at step `u`, `sigma[u]` must match exact adjacencies to all `0..u`!
    fn bt(g: &Graph, u: usize, sigma: &mut [u8; MAXN], used: u16) -> bool {
        if u == g.n {
            return true;
        }
        // Compute required adjacency mask in already-placed images `sigma[0..u]`
        let mut req_adj = 0u16;
        let mut req_nonadj = 0u16;
        let ru = g.adj[u];
        for i in 0..u {
            let bit = 1u16 << sigma[i];
            if (ru >> i) & 1 != 0 {
                req_adj |= bit;
            } else {
                req_nonadj |= bit;
            }
        }
        let mut avail = ((1u16 << g.n) - 1) & !used;
        while avail != 0 {
            let w = avail.trailing_zeros() as usize;
            avail &= avail - 1;
            let rw = g.adj[w];
            if (rw & req_adj) == req_adj && (rw & req_nonadj) == 0 {
                // Also degree must match (automatic for regular graphs, good for general!)
                if rw.count_ones() == ru.count_ones() {
                    sigma[u] = w as u8;
                    if bt(g, u + 1, sigma, used | (1u16 << w)) {
                        return true;
                    }
                }
            }
        }
        false
    }

    if bt(g, k + 1, &mut sigma, used) {
        debug_assert!(g.is_aut(&sigma));
        Some(sigma)
    } else {
        None
    }
}

/// Exact |Aut(g)| and strong transversal sets `T_0, ..., T_{n-1}` via exact stabilizer chain!
fn aut_order_and_transversals(g: &Graph) -> (u64, Vec<Vec<[u8; MAXN]>>) {
    let mut order = 1u64;
    let mut transversals = Vec::with_capacity(g.n);
    for k in 0..g.n {
        let mut id = [0u8; MAXN];
        for i in 0..g.n {
            id[i] = i as u8;
        }
        let mut trans = vec![id];
        let mut in_orbit = 1u16 << k;
        for w in (k + 1)..g.n {
            if (in_orbit >> w) & 1 != 0 {
                continue;
            }
            if let Some(sig) = find_aut_extending(g, k, w) {
                trans.push(sig);
                in_orbit |= 1u16 << w;
                // Close orbit under found elements? We can also just check each remaining w
                // (there are at most 11 values of w — closing saves calls, and we only push
                // one transversal rep per distinct orbit element!).
                let mut changed = true;
                while changed {
                    changed = false;
                    let cur_len = trans.len();
                    for a_idx in 0..cur_len {
                        for b_idx in 0..cur_len {
                            let img = trans[a_idx][trans[b_idx][k] as usize];
                            if (in_orbit >> img) & 1 == 0 {
                                // Compose a ∘ b
                                let mut comp = [0u8; MAXN];
                                for i in 0..g.n {
                                    comp[i] = trans[a_idx][trans[b_idx][i] as usize];
                                }
                                debug_assert!(g.is_aut(&comp));
                                in_orbit |= 1u16 << img;
                                trans.push(comp);
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        order *= trans.len() as u64;
        transversals.push(trans);
    }
    (order, transversals)
}

/// Generate all non-isomorphic simple graphs on `m` vertices (m <= 6).
fn all_graphs_small(m: usize) -> Vec<Graph> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    let mut edges = Vec::new();
    for i in 0..m {
        for j in (i + 1)..m {
            edges.push((i, j));
        }
    }
    let total = 1usize << edges.len();
    for mask in 0..total {
        let mut g = Graph::new(m);
        for (idx, &(u, v)) in edges.iter().enumerate() {
            if (mask >> idx) & 1 != 0 {
                g.add_edge(u, v);
            }
        }
        let k = canon_key(&g);
        if seen.insert(k) {
            out.push(g);
        }
    }
    out
}

/// Generate ALL non-isomorphic `deg`-regular simple graphs on `n` vertices (n = 1 + deg + m, m = n - 1 - deg <= 6)
/// using exact (A on N(0), B on M(0), bipartite matrix) decomposition!
fn generate_regular_graphs(n: usize, deg: usize) -> Vec<(Graph, u128, u64)> {
    let m = n - 1 - deg;
    assert!(deg <= 6 && m <= 6);
    let graphs_a = all_graphs_small(deg);
    let graphs_b = all_graphs_small(m);
    println!(
        "  Base subgraphs: |G({})|={}, |G({})|={}",
        deg,
        graphs_a.len(),
        m,
        graphs_b.len()
    );

    // Precompute masks of length `m` grouped by popcount
    let mut masks_by_pop: Vec<Vec<u8>> = vec![Vec::new(); m + 1];
    for mask in 0..(1u16 << m) {
        masks_by_pop[mask.count_ones() as usize].push(mask as u8);
    }

    let mut seen: HashSet<u128> = HashSet::new();
    let mut results: Vec<(Graph, u128, u64)> = Vec::new();

    // Precompute needs for A and B
    let mut a_info: Vec<(Graph, [usize; 6], usize)> = Vec::new();
    for ga in &graphs_a {
        let mut need = [0usize; 6];
        let mut sum = 0usize;
        let mut ok = true;
        for i in 0..deg {
            let d = ga.adj[i].count_ones() as usize;
            if d + 1 > deg {
                ok = false;
                break;
            }
            need[i] = deg - 1 - d;
            sum += need[i];
        }
        if ok {
            a_info.push((*ga, need, sum));
        }
    }

    let mut b_info: Vec<(Graph, [usize; 6], usize)> = Vec::new();
    for gb in &graphs_b {
        let mut need = [0usize; 6];
        let mut sum = 0usize;
        let mut ok = true;
        for j in 0..m {
            let d = gb.adj[j].count_ones() as usize;
            if d > deg || deg - d > deg {
                ok = false;
                break;
            }
            need[j] = deg - d;
            sum += need[j];
        }
        if ok {
            b_info.push((*gb, need, sum));
        }
    }

    // Group B by sum
    let mut b_by_sum: HashMap<usize, Vec<usize>> = HashMap::new();
    for (idx, (_, _, s)) in b_info.iter().enumerate() {
        b_by_sum.entry(*s).or_default().push(idx);
    }

    // Also compute canonical neighborhood invariant of vertex 0 = A's key, to filter early:
    // ONLY accept G if A's canon key is the MINIMUM among all n vertices' N(v) induced subgraph keys!
    // Wait: every graph G has at least one vertex v minimizing key(G[N(v)]), so filtering by
    // "key(G[N(0)]) == min_v key(G[N(v)])" is 100% LOSSLESS and cuts redundant canon_key calls by ~10x!
    let mut a_keys: Vec<u128> = Vec::new();
    for (ga, _, _) in &a_info {
        a_keys.push(canon_key(ga));
    }

    // Precompute twin-symmetry flags in A: if vertices i and i+1 have identical adjacency in A
    // (ignoring edge (i,i+1) which they either both have or don't), swapping i and i+1 is an
    // automorphism of A, so we may enforce row_mask[i] <= row_mask[i+1] — 100% lossless!
    let mut a_twins: Vec<[bool; 6]> = Vec::new();
    for (ga, _, _) in &a_info {
        let mut tw = [false; 6];
        for i in 0..deg.saturating_sub(1) {
            let mask_other = !((1u16 << i) | (1u16 << (i + 1)));
            if (ga.adj[i] & mask_other) == (ga.adj[i + 1] & mask_other) {
                tw[i] = true;
            }
        }
        a_twins.push(tw);
    }

    let mut tested_candidates = 0u64;
    let mut passed_nbhd_filter = 0u64;

    for (ai, (ga, need_a, sum_a)) in a_info.iter().enumerate() {
        let key_a0 = a_keys[ai];
        let twins = a_twins[ai];
        let Some(b_list) = b_by_sum.get(sum_a) else {
            continue;
        };
        for &bi in b_list {
            let (gb, need_b, _) = &b_info[bi];
            // Quick feasibility check
            let mut feas = true;
            for j in 0..m {
                if need_b[j] > deg {
                    feas = false;
                    break;
                }
            }
            if !feas {
                continue;
            }
            let mut rem_b = *need_b;
            let mut rows = [0u8; 6];

            fn bt_bip(
                row_idx: usize,
                deg: usize,
                m: usize,
                n: usize,
                ga: &Graph,
                gb: &Graph,
                need_a: &[usize; 6],
                twins: &[bool; 6],
                rem_b: &mut [usize; 6],
                rows: &mut [u8; 6],
                masks_by_pop: &[Vec<u8>],
                key_a0: u128,
                seen: &mut HashSet<u128>,
                results: &mut Vec<(Graph, u128, u64)>,
                tested: &mut u64,
                passed: &mut u64,
            ) {
                if row_idx == deg {
                    *tested += 1;
                    // Build full graph on n vertices: 0 = root, 1..=deg = A, deg+1..n = B
                    let mut g = Graph::new(n);
                    for i in 0..deg {
                        g.add_edge(0, 1 + i);
                    }
                    for i in 0..deg {
                        let mut r = ga.adj[i];
                        while r != 0 {
                            let j = r.trailing_zeros() as usize;
                            r &= r - 1;
                            if i < j {
                                g.add_edge(1 + i, 1 + j);
                            }
                        }
                    }
                    for i in 0..m {
                        let mut r = gb.adj[i];
                        while r != 0 {
                            let j = r.trailing_zeros() as usize;
                            r &= r - 1;
                            if i < j {
                                g.add_edge(1 + deg + i, 1 + deg + j);
                            }
                        }
                    }
                    for i in 0..deg {
                        let rm = rows[i];
                        for j in 0..m {
                            if (rm >> j) & 1 != 0 {
                                g.add_edge(1 + i, 1 + deg + j);
                            }
                        }
                    }
                    // Fast lossless neighborhood-edge-count filter:
                    // Vertex 0's neighborhood has `e0 = edges(A)`. If any other vertex v has
                    // strictly FEWER edges in its neighborhood N(v) than e0, reject!
                    // (Because every graph has some vertex achieving the minimum triangle count!)
                    let e0 = (0..deg)
                        .map(|i| ga.adj[i].count_ones())
                        .sum::<u32>();
                    for v in 1..n {
                        let nv = g.adj[v];
                        let mut ev = 0u32;
                        let mut tmp = nv;
                        while tmp != 0 {
                            let u = tmp.trailing_zeros() as usize;
                            tmp &= tmp - 1;
                            ev += (g.adj[u] & nv).count_ones();
                        }
                        if ev < e0 {
                            return;
                        }
                    }
                    // Also check key(G[N(v)]) >= key_a0 when ev == e0? Even simpler, ev < e0 already
                    // cuts heavily, and now check exact canon_key!
                    *passed += 1;
                    let ck = canon_key(&g);
                    if seen.insert(ck) {
                        let (aut_ord, _) = aut_order_and_transversals(&g);
                        results.push((g, ck, aut_ord));
                    }
                    return;
                }
                let rows_left_after = deg - 1 - row_idx;
                let mut must_pick = 0u8;
                let mut can_pick = 0u8;
                for j in 0..m {
                    if rem_b[j] > rows_left_after {
                        if rem_b[j] > rows_left_after + 1 {
                            return;
                        }
                        must_pick |= 1u8 << j;
                    }
                    if rem_b[j] > 0 {
                        can_pick |= 1u8 << j;
                    }
                }
                let min_mask = if row_idx > 0 && twins[row_idx - 1] {
                    rows[row_idx - 1]
                } else {
                    0
                };
                for &mask in &masks_by_pop[need_a[row_idx]] {
                    if mask < min_mask {
                        continue;
                    }
                    if (mask & must_pick) != must_pick || (mask & can_pick) != mask {
                        continue;
                    }
                    rows[row_idx] = mask;
                    for j in 0..m {
                        if (mask >> j) & 1 != 0 {
                            rem_b[j] -= 1;
                        }
                    }
                    bt_bip(
                        row_idx + 1,
                        deg,
                        m,
                        n,
                        ga,
                        gb,
                        need_a,
                        twins,
                        rem_b,
                        rows,
                        masks_by_pop,
                        key_a0,
                        seen,
                        results,
                        tested,
                        passed,
                    );
                    for j in 0..m {
                        if (mask >> j) & 1 != 0 {
                            rem_b[j] += 1;
                        }
                    }
                }
            }

            bt_bip(
                0,
                deg,
                m,
                n,
                ga,
                gb,
                need_a,
                &twins,
                &mut rem_b,
                &mut rows,
                &masks_by_pop,
                key_a0,
                &mut seen,
                &mut results,
                &mut tested_candidates,
                &mut passed_nbhd_filter,
            );
        }
    }

    println!(
        "  Generated {} non-iso {}-regular graphs on {} verts (tested={}, passed_filter={})",
        results.len(),
        deg,
        n,
        tested_candidates,
        passed_nbhd_filter
    );
    results
}

/// Enumerate all perfect matchings of graph `g` as local edge-index bitmasks (0..E-1, E <= 64).
fn perfect_matchings_local(g: &Graph) -> (Vec<u64>, Vec<(usize, usize)>) {
    let mut edges = Vec::new();
    let mut eid = [[255usize; MAXN]; MAXN];
    for u in 0..g.n {
        for v in (u + 1)..g.n {
            if (g.adj[u] >> v) & 1 != 0 {
                let id = edges.len();
                eid[u][v] = id;
                eid[v][u] = id;
                edges.push((u, v));
            }
        }
    }
    let mut matchings = Vec::new();
    let full_v = (1u16 << g.n) - 1;
    fn dfs(
        g: &Graph,
        eid: &[[usize; MAXN]; MAXN],
        full_v: u16,
        used: u16,
        emask: u64,
        out: &mut Vec<u64>,
    ) {
        if used == full_v {
            out.push(emask);
            return;
        }
        let u = (!used & full_v).trailing_zeros() as usize;
        let used1 = used | (1u16 << u);
        let mut nbrs = g.adj[u] & !used1;
        while nbrs != 0 {
            let v = nbrs.trailing_zeros() as usize;
            nbrs &= nbrs - 1;
            dfs(g, eid, full_v, used1 | (1u16 << v), emask | (1u64 << eid[u][v]), out);
        }
    }
    dfs(g, &eid, full_v, 0, 0, &mut matchings);
    (matchings, edges)
}

/// Exact counts `OF_0(g), ..., OF_{min(deg, max_r)}(g)` (plus `OF_{deg-1}, OF_deg` when `max_r >= deg`).
fn count_of_upto(g: &Graph, deg: usize, max_r: usize) -> Vec<u64> {
    let lim = deg.min(max_r);
    let (matchings, edges) = perfect_matchings_local(g);
    let m = matchings.len();
    let mut counts = vec![0u64; lim + 1];
    counts[0] = 1;
    if lim == 0 {
        return counts;
    }
    counts[1] = m as u64;
    if m == 0 || lim == 1 {
        return counts;
    }

    // Build upper-triangular disjointness bitset (`i < j` and `matchings[i] & matchings[j] == 0`)
    let words = (m + 63) / 64;
    let mut adj_gt = vec![0u64; m * words];
    let mut pair_cnt = 0u64;
    for i in 0..m {
        let mi = matchings[i];
        let base = i * words;
        for j in (i + 1)..m {
            if (mi & matchings[j]) == 0 {
                adj_gt[base + (j >> 6)] |= 1u64 << (j & 63);
                pair_cnt += 1;
            }
        }
    }
    counts[2] = pair_cnt;
    if lim == 2 {
        return counts;
    }

    // Exact OF_3 (triangles in disjointness graph)
    let mut tri_cnt = 0u64;
    for i in 0..m {
        let bi = i * words;
        for w in (i >> 6)..words {
            let mut bits = adj_gt[bi + w];
            while bits != 0 {
                let tz = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let j = (w << 6) + tz;
                let bj = j * words;
                let mut c = 0u64;
                for w2 in (j >> 6)..words {
                    c += (adj_gt[bi + w2] & adj_gt[bj + w2]).count_ones() as u64;
                }
                tri_cnt += c;
            }
        }
    }
    counts[3] = tri_cnt;
    if lim == 3 {
        return counts;
    }

    // Exact full 1-factorization `OF_deg(g)` via vertex-0 bucket partitioning!
    // Every edge incident to vertex 0 is used by exactly one 1-factor in a full `deg`-OF!
    let mut v0_edges = Vec::new();
    for (id, &(u, _)) in edges.iter().enumerate() {
        if u == 0 {
            v0_edges.push(id);
        }
    }
    assert_eq!(v0_edges.len(), deg);
    let mut buckets: Vec<Vec<u64>> = vec![Vec::new(); deg];
    let mut bucket_last_set: HashSet<u64> = HashSet::new();
    for &mm in &matchings {
        for (bi, &eid) in v0_edges.iter().enumerate() {
            if (mm >> eid) & 1 != 0 {
                buckets[bi].push(mm);
                if bi == deg - 1 {
                    bucket_last_set.insert(mm);
                }
                break;
            }
        }
    }
    let full_edges = if edges.len() == 64 {
        u64::MAX
    } else {
        (1u64 << edges.len()) - 1
    };
    let mut full_of = 0u64;
    fn dfs_full(
        bi: usize,
        deg: usize,
        used: u64,
        full_edges: u64,
        buckets: &[Vec<u64>],
        last_set: &HashSet<u64>,
        out: &mut u64,
    ) {
        if bi == deg - 1 {
            let rem = full_edges ^ used;
            if last_set.contains(&rem) {
                *out += 1;
            }
            return;
        }
        for &mm in &buckets[bi] {
            if (used & mm) == 0 {
                dfs_full(bi + 1, deg, used | mm, full_edges, buckets, last_set, out);
            }
        }
    }
    dfs_full(0, deg, 0, full_edges, &buckets, &bucket_last_set, &mut full_of);
    counts[deg] = full_of;
    // Exact theorem: in ANY `deg`-regular simple graph, `deg - 1` edge-disjoint 1-factors
    // leave a unique complementary 1-factor, so `OF_{deg - 1}(g) = deg * OF_deg(g)`!
    counts[deg - 1] = (deg as u64) * full_of;

    // If `deg == 6`, we also need `OF_4(g)` (4-cliques in disjointness graph)!
    if deg == 6 {
        let mut k4_cnt = 0u64;
        let mut inter2 = vec![0u64; words];
        for i in 0..m {
            let bi = i * words;
            for w in (i >> 6)..words {
                let mut bits_j = adj_gt[bi + w];
                while bits_j != 0 {
                    let tz_j = bits_j.trailing_zeros() as usize;
                    bits_j &= bits_j - 1;
                    let j = (w << 6) + tz_j;
                    let bj = j * words;
                    let w_start = j >> 6;
                    let mut any2 = false;
                    for w2 in w_start..words {
                        let v = adj_gt[bi + w2] & adj_gt[bj + w2];
                        inter2[w2] = v;
                        if v != 0 {
                            any2 = true;
                        }
                    }
                    if !any2 {
                        continue;
                    }
                    for w2 in w_start..words {
                        let mut bits_k = inter2[w2];
                        while bits_k != 0 {
                            let tz_k = bits_k.trailing_zeros() as usize;
                            bits_k &= bits_k - 1;
                            let k = (w2 << 6) + tz_k;
                            let bk = k * words;
                            let mut c = 0u64;
                            for w3 in (k >> 6)..words {
                                c += (inter2[w3] & adj_gt[bk + w3]).count_ones() as u64;
                            }
                            k4_cnt += c;
                        }
                    }
                }
            }
        }
        counts[4] = k4_cnt;
    } else if deg == 5 {
        // Sanity check: for deg=5 we already know OF_4 = 5 * OF_5, nothing extra needed!
    }

    counts
}

fn count_of_all(g: &Graph, deg: usize) -> Vec<u64> {
    count_of_upto(g, deg, deg)
}

/// Generate ALL non-isomorphic `k`-regular simple graphs on `n` vertices via 2-switch BFS
/// starting from the circulant `k`-regular graph (completeness proved afterwards by exact
/// Orbit-Stabilizer sum `sum(n!/|Aut(G)|) == L(n, k)`!).
fn generate_regular_graphs_2switch(n: usize, k: usize) -> Vec<(Graph, u128, u64)> {
    assert!(n % 2 == 0 && k < n);
    // Build initial circulant k-regular graph
    let mut g0 = Graph::new(n);
    for step in 1..=(k / 2) {
        for u in 0..n {
            g0.add_edge(u, (u + step) % n);
        }
    }
    if k % 2 == 1 {
        for u in 0..(n / 2) {
            g0.add_edge(u, u + n / 2);
        }
    }
    for u in 0..n {
        assert_eq!(g0.adj[u].count_ones() as usize, k);
    }

    let ck0 = canon_key(&g0);
    let aut0 = aut_order_and_transversals(&g0).0;
    let mut seen: HashSet<u128> = HashSet::new();
    seen.insert(ck0);
    let mut results: Vec<(Graph, u128, u64)> = vec![(g0, ck0, aut0)];
    let mut q_idx = 0usize;

    while q_idx < results.len() {
        let g = results[q_idx].0;
        q_idx += 1;
        // Collect edges
        let mut edges = Vec::with_capacity(n * k / 2);
        for u in 0..n {
            let mut m = g.adj[u] >> (u + 1);
            let mut v = u + 1;
            while m != 0 {
                let tz = m.trailing_zeros() as usize;
                v += tz;
                edges.push((u, v));
                m >>= tz + 1;
                v += 1;
            }
        }
        let ne = edges.len();
        for i in 0..ne {
            let (a, b) = edges[i];
            for j in (i + 1)..ne {
                let (c, d) = edges[j];
                if a == c || a == d || b == c || b == d {
                    continue;
                }
                // Try switch 1: (a,b),(c,d) -> (a,c),(b,d)
                if ((g.adj[a] >> c) & 1) == 0 && ((g.adj[b] >> d) & 1) == 0 {
                    let mut g2 = g;
                    g2.adj[a] ^= (1u16 << b) | (1u16 << c);
                    g2.adj[b] ^= (1u16 << a) | (1u16 << d);
                    g2.adj[c] ^= (1u16 << d) | (1u16 << a);
                    g2.adj[d] ^= (1u16 << c) | (1u16 << b);
                    let ck = canon_key(&g2);
                    if seen.insert(ck) {
                        let aut = aut_order_and_transversals(&g2).0;
                        results.push((g2, ck, aut));
                    }
                }
                // Try switch 2: (a,b),(c,d) -> (a,d),(b,c)
                if ((g.adj[a] >> d) & 1) == 0 && ((g.adj[b] >> c) & 1) == 0 {
                    let mut g2 = g;
                    g2.adj[a] ^= (1u16 << b) | (1u16 << d);
                    g2.adj[b] ^= (1u16 << a) | (1u16 << c);
                    g2.adj[c] ^= (1u16 << d) | (1u16 << b);
                    g2.adj[d] ^= (1u16 << c) | (1u16 << a);
                    let ck = canon_key(&g2);
                    if seen.insert(ck) {
                        let aut = aut_order_and_transversals(&g2).0;
                        results.push((g2, ck, aut));
                    }
                }
            }
        }
    }
    results
}

/// Independent low-degree catalog run (`k <= 4`) computing `N_lab(k..=k+max_rem)`
/// using `OF_k(g)` and `OF_{0..=max_rem}(g^c)` — completely independent of the 5-regular catalog!
fn run_order_low_k(n: usize, k: usize, expected_labeled: u128, max_rem: usize) -> Vec<(usize, u128)> {
    let t0 = Instant::now();
    println!("============================================================");
    println!("Running low-k independent 2-switch catalog n={}, k={}, max_rem={}", n, k, max_rem);
    let graphs = generate_regular_graphs_2switch(n, k);
    let nfact = factorial(n);
    let mut sum_labeled = 0u128;
    let mut conn_cnt = 0usize;
    for (g, _, aut) in &graphs {
        assert_eq!(nfact % (*aut as u128), 0);
        sum_labeled += nfact / (*aut as u128);
        if g.is_connected() {
            conn_cnt += 1;
        }
    }
    println!(
        "  Catalog: total={}, connected={}, disconnected={}, sum_labeled={} (expected {})",
        graphs.len(),
        conn_cnt,
        graphs.len() - conn_cnt,
        sum_labeled,
        expected_labeled
    );
    assert_eq!(sum_labeled, expected_labeled, "LOW-K LABELED COMPLETENESS MISMATCH!");
    println!("  LOW-K COMPLETENESS PROVED 100%! ({:.2}s)", t0.elapsed().as_secs_f64());

    let k_comp = n - 1 - k;
    let mut sum_k = vec![0u128; n];
    let t1 = Instant::now();
    for (g, _, aut) in &graphs {
        let of_k = count_of_all(g, k);
        if of_k[k] == 0 {
            continue;
        }
        let g_comp = g.complement();
        let of_kc = count_of_upto(&g_comp, k_comp, max_rem);
        let mult = nfact / (*aut as u128);
        for rem in 0..=max_rem {
            let r = k + rem;
            if r < n {
                sum_k[r] += mult * (of_k[k] as u128) * (of_kc[rem] as u128);
            }
        }
    }
    println!("  Low-k OF counting done in {:.2}s!", t1.elapsed().as_secs_f64());
    let mut out = Vec::new();
    for rem in 0..=max_rem {
        let r = k + rem;
        if r < n {
            let c1 = comb(r, k);
            assert_eq!(sum_k[r] % c1, 0, "Low-k divisibility fail r={} k={}", r, k);
            let nlab = sum_k[r] / c1;
            println!("  [via k={}] r={:2}: N_lab(r) = {:22}", k, r, nlab);
            out.push((r, nlab));
        }
    }
    out
}

fn factorial(n: usize) -> u128 {
    (1..=n as u128).product()
}

fn comb(n: usize, k: usize) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut num = 1u128;
    let mut den = 1u128;
    for i in 0..k {
        num *= (n - i) as u128;
        den *= (i + 1) as u128;
    }
    num / den
}

fn run_order(n: usize, k: usize, expected_iso: Option<usize>, expected_labeled: u128, expected_nlab_full: Option<u128>, dump_path: Option<&str>) {
    let t0 = Instant::now();
    println!("============================================================");
    println!("Running n={}, k={} (complement k'={})", n, k, n - 1 - k);
    let graphs = generate_regular_graphs(n, k);
    let nfact = factorial(n);
    let mut sum_labeled = 0u128;
    let mut conn_cnt = 0usize;
    let mut max_aut = 0u64;
    let mut aut_gt1 = 0usize;
    let mut big_auts = Vec::new();
    for (idx, (g, _, aut)) in graphs.iter().enumerate() {
        assert_eq!(nfact % (*aut as u128), 0);
        sum_labeled += nfact / (*aut as u128);
        if g.is_connected() {
            conn_cnt += 1;
        }
        if *aut > 1 {
            aut_gt1 += 1;
        }
        if *aut > max_aut {
            max_aut = *aut;
        }
        if *aut >= 1000 {
            big_auts.push((idx, *aut, g.is_connected()));
        }
    }
    println!(
        "  Catalog check: total={}, connected={}, disconnected={}, |Aut|>1: {}, max|Aut|={}, big_auts={:?}",
        graphs.len(),
        conn_cnt,
        graphs.len() - conn_cnt,
        aut_gt1,
        max_aut,
        big_auts
    );
    println!("  Orbit-stabilizer labeled sum = {} (expected {})", sum_labeled, expected_labeled);
    if let Some(exp) = expected_iso {
        assert_eq!(graphs.len(), exp, "ISO COUNT MISMATCH!");
    }
    assert_eq!(sum_labeled, expected_labeled, "LABELED COUNT MISMATCH — CATALOG INCOMPLETE!");
    println!("  COMPLETENESS PROVED 100%! ({:.2}s)", t0.elapsed().as_secs_f64());

    let k_comp = n - 1 - k;
    let mut sum_k = vec![0u128; n];       // S_{k, r-k} = C(r, k) * N_lab(r)
    let mut sum_kcomp = vec![0u128; n];   // S_{k', r-k'} = C(r, k') * N_lab(r)

    let t1 = Instant::now();
    let mut writer = dump_path.map(|p| BufWriter::new(File::create(p).unwrap()));

    for (idx, (g, ck, aut)) in graphs.iter().enumerate() {
        let g_comp = g.complement();
        let of_k = count_of_all(g, k);
        let of_kc = count_of_all(&g_comp, k_comp);
        let mult = nfact / (*aut as u128);

        for r in k..n {
            let rem = r - k;
            if rem <= k_comp {
                sum_k[r] += mult * (of_k[k] as u128) * (of_kc[rem] as u128);
            }
        }
        for r in k_comp..n {
            let rem = r - k_comp;
            if rem <= k {
                sum_kcomp[r] += mult * (of_kc[k_comp] as u128) * (of_k[rem] as u128);
            }
        }

        if let Some(ref mut w) = writer {
            // Save canonical graph, aut, of_k, of_kc for full reproducibility & Burnside stage!
            writeln!(
                w,
                "{} {} {} {:?} {:?}",
                idx, ck, aut, of_k, of_kc
            )
            .unwrap();
        }
    }
    println!("  OF counting done in {:.2}s!", t1.elapsed().as_secs_f64());

    for r in k..n {
        let c1 = comb(r, k);
        assert_eq!(sum_k[r] % c1, 0, "Divisibility fail r={} via k={}", r, k);
        let nlab1 = sum_k[r] / c1;
        if r >= k_comp {
            let c2 = comb(r, k_comp);
            assert_eq!(sum_kcomp[r] % c2, 0, "Divisibility fail r={} via k'={}", r, k_comp);
            let nlab2 = sum_kcomp[r] / c2;
            assert_eq!(
                nlab1, nlab2,
                "DOUBLE-COUNT CROSS-CHECK MISMATCH AT r={}: via k={} got {}, via k'={} got {}!",
                r, k, nlab1, k_comp, nlab2
            );
            println!(
                "  r={:2}: N_lab(r) = {:22}  [CROSS-CHECKED via k={} AND k'={} EXACT MATCH!]",
                r, nlab1, k, k_comp
            );
        } else {
            println!("  r={:2}: N_lab(r) = {:22}  [via k={}]", r, nlab1, k);
        }
        if r == n - 1 {
            if let Some(exp_full) = expected_nlab_full {
                assert_eq!(nlab1, exp_full, "GROUND TRUTH N_lab(K_n) MISMATCH!");
                println!("  >>> GROUND TRUTH N_lab(K_{}) = {} VERIFIED EXACTLY! <<<", n, exp_full);
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("test");
    if mode == "test" {
        // Fast local sanity tests: n=6, n=8, n=10!
        run_order(6, 2, Some(2), 70, Some(6), None);
        run_order(8, 3, Some(6), 19_355, Some(6_240), None);
        run_order(10, 4, None, 66_462_606, Some(1_225_566_720), None);
    } else if mode == "n12" {
        let dump = args.get(2).map(|s| s.as_str());
        run_order(
            12,
            5,
            Some(7849),
            2_977_635_137_862,
            Some(252_282_619_805_368_320),
            dump,
        );
    } else if mode == "n12_low" {
        // Independent k=3 and k=4 catalogs for r=3..7 (proving N_lab(3,4) and 3rd independent check of N_lab(5,6,7)!)
        let r_k3 = run_order_low_k(12, 3, 11_555_272_575, 3);
        let r_k4 = run_order_low_k(12, 4, 480_413_921_130, 3);
        // Cross-check k=3 vs k=4 on r=4, 5, 6!
        assert_eq!(r_k3[1], r_k4[0], "N_lab(4) k=3 vs k=4 MISMATCH!");
        assert_eq!(r_k3[2], r_k4[1], "N_lab(5) k=3 vs k=4 MISMATCH!");
        assert_eq!(r_k3[3], r_k4[2], "N_lab(6) k=3 vs k=4 MISMATCH!");
        // Cross-check against k=5 & k=6 values from n12 5-regular catalog!
        assert_eq!(r_k4[1].1, 2_440_861_376_184_000, "N_lab(5) k=4 vs k=5 MISMATCH!");
        assert_eq!(r_k4[2].1, 142_742_071_394_334_720, "N_lab(6) k=4 vs k=5/6 MISMATCH!");
        assert_eq!(r_k4[3].1, 2_686_340_359_838_361_600, "N_lab(7) k=4 vs k=5/6 MISMATCH!");
        println!(">>> TRIPLE INDEPENDENT CROSS-CHECK PASSED: k=3, k=4, k=5, k=6 ALL AGREE EXACTLY! <<<");
        println!("  N_lab(12, 3) = {}", r_k3[0].1);
        println!("  N_lab(12, 4) = {}", r_k4[0].1);
    }
}
