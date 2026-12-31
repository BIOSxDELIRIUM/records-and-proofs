// Exact solver for existence of a C_6-free graph on N vertices with min degree >= dmin.
// Decomposition: fix minimum degree d0 = deg(0) >= dmin, N(0) = {1..d0}, R = {d0+1..N-1}.
// Phase 1: Enumerate all non-isomorphic P_5-free graphs H = G[N(0)] and Aut(H).
// Phase 2: Enumerate canonical C_6-free bipartite graphs B between N(0) and R (up to Aut(H) x S_R)
//          satisfying deg_B(u) >= d0 - 1 - deg_H(u) and the exact pair-neighborhood bound c*(d0-2) <= r.
// Phase 3: Exact bitmask DPLL with unit propagation (degree slack + P_5 closure blocking) on G[R].
// Usage: sms_c6 <N> <d0> [--count] [--max-b <k>] [--verbose]
// Note: Tests existence of a C_6-free graph on N vertices with min_v deg(v) == d0.

use std::env;
use std::time::Instant;

fn has_p5(adj: &[u32], k: usize) -> bool {
    for a in 0..k {
        let mut m1 = adj[a];
        while m1 != 0 {
            let b = m1.trailing_zeros() as usize;
            m1 &= m1 - 1;
            let f1 = !((1u32 << a) | (1u32 << b));
            let mut m2 = adj[b] & f1;
            while m2 != 0 {
                let c = m2.trailing_zeros() as usize;
                m2 &= m2 - 1;
                let f2 = f1 & !(1u32 << c);
                let mut m3 = adj[c] & f2;
                while m3 != 0 {
                    let d = m3.trailing_zeros() as usize;
                    m3 &= m3 - 1;
                    if (adj[d] & f2 & !(1u32 << d)) != 0 {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn all_perms(k: usize) -> Vec<Vec<usize>> {
    let mut res = Vec::new();
    let mut p: Vec<usize> = (0..k).collect();
    fn gen(idx: usize, p: &mut Vec<usize>, res: &mut Vec<Vec<usize>>) {
        if idx == p.len() {
            res.push(p.clone());
            return;
        }
        for i in idx..p.len() {
            p.swap(idx, i);
            gen(idx + 1, p, res);
            p.swap(idx, i);
        }
    }
    gen(0, &mut p, &mut res);
    res
}

fn edge_mask_code(adj: &[u32], k: usize) -> u64 {
    let mut code = 0u64;
    let mut bit = 0;
    for i in 0..k {
        for j in (i + 1)..k {
            if (adj[i] & (1u32 << j)) != 0 {
                code |= 1u64 << bit;
            }
            bit += 1;
        }
    }
    code
}

fn permute_graph(adj: &[u32], p: &[usize]) -> Vec<u32> {
    let k = adj.len();
    let mut out = vec![0u32; k];
    for i in 0..k {
        let pi = p[i];
        let mut m = adj[i];
        while m != 0 {
            let j = m.trailing_zeros() as usize;
            m &= m - 1;
            out[pi] |= 1u32 << p[j];
        }
    }
    out
}

fn canonical_p5_free_graphs(k: usize) -> Vec<(Vec<u32>, Vec<Vec<usize>>)> {
    assert!(k <= 6, "enumerate H via orderly gen for k <= 6");
    let perms = all_perms(k);
    let m_edges = k * (k - 1) / 2;
    let pairs: Vec<(usize, usize)> = (0..k).flat_map(|i| ((i + 1)..k).map(move |j| (i, j))).collect();
    let mut seen = std::collections::HashSet::new();
    let mut res = Vec::new();
    // Orderly backtrack avoiding P_5
    let mut adj = vec![0u32; k];
    fn dfs(
        idx: usize,
        pairs: &[(usize, usize)],
        adj: &mut [u32],
        k: usize,
        perms: &[Vec<usize>],
        seen: &mut std::collections::HashSet<u64>,
        res: &mut Vec<(Vec<u32>, Vec<Vec<usize>>)>,
    ) {
        if idx == pairs.len() {
            let mut min_c = u64::MAX;
            let mut aut = Vec::new();
            let my_c = edge_mask_code(adj, k);
            for p in perms {
                let pa = permute_graph(adj, p);
                let c = edge_mask_code(&pa, k);
                if c < min_c {
                    min_c = c;
                }
                if c == my_c {
                    aut.push(p.clone());
                }
            }
            if my_c == min_c && seen.insert(min_c) {
                res.push((adj.to_vec(), aut));
            }
            return;
        }
        let (u, v) = pairs[idx];
        // Branch 0: no edge
        dfs(idx + 1, pairs, adj, k, perms, seen, res);
        // Branch 1: add edge if no P_5 created
        adj[u] |= 1u32 << v;
        adj[v] |= 1u32 << u;
        if !has_p5(adj, k) {
            dfs(idx + 1, pairs, adj, k, perms, seen, res);
        }
        adj[u] &= !(1u32 << v);
        adj[v] &= !(1u32 << u);
    }
    let _ = m_edges;
    dfs(0, &pairs, &mut adj, k, &perms, &mut seen, &mut res);
    res
}

// Check if there is a simple path of exact length 5 edges between u and v in adj[0..n].
#[inline]
fn has_path5(adj: &[u32], u: usize, v: usize) -> bool {
    let forbid_uv = !((1u32 << u) | (1u32 << v));
    let mut m1 = adj[u] & forbid_uv;
    while m1 != 0 {
        let a = m1.trailing_zeros() as usize;
        m1 &= m1 - 1;
        let f1 = forbid_uv & !(1u32 << a);
        let mut m2 = adj[a] & f1;
        while m2 != 0 {
            let b = m2.trailing_zeros() as usize;
            m2 &= m2 - 1;
            let f2 = f1 & !(1u32 << b);
            let mut m3 = adj[b] & f2;
            while m3 != 0 {
                let c = m3.trailing_zeros() as usize;
                m3 &= m3 - 1;
                if (adj[c] & adj[v] & f2 & !(1u32 << c)) != 0 {
                    return true;
                }
            }
        }
    }
    false
}

#[inline]
#[allow(dead_code)]
fn creates_c6_with_edge(adj: &[u32], u: usize, v: usize) -> bool {
    has_path5(adj, u, v)
}

fn find_any_c6(adj: &[u32], n: usize) -> Option<[usize; 6]> {
    for a in 0..n {
        let mut mb = adj[a] & !((1u32 << (a + 1)) - 1);
        while mb != 0 {
            let b = mb.trailing_zeros() as usize;
            mb &= mb - 1;
            let f1 = !((1u32 << a) | (1u32 << b));
            let mut mc = adj[b] & f1 & !((1u32 << (a + 1)) - 1);
            while mc != 0 {
                let c = mc.trailing_zeros() as usize;
                mc &= mc - 1;
                let f2 = f1 & !(1u32 << c) & !((1u32 << (a + 1)) - 1);
                let mut md = adj[c] & f2;
                while md != 0 {
                    let d = md.trailing_zeros() as usize;
                    md &= md - 1;
                    let f3 = f2 & !(1u32 << d);
                    let mut me = adj[d] & f3;
                    while me != 0 {
                        let e = me.trailing_zeros() as usize;
                        me &= me - 1;
                        let mf = adj[e] & adj[a] & f3 & !(1u32 << e);
                        if mf != 0 {
                            let f = mf.trailing_zeros() as usize;
                            return Some([a, b, c, d, e, f]);
                        }
                    }
                }
            }
        }
    }
    None
}

#[inline]
fn permute_mask(m: u32, p: &[usize]) -> u32 {
    let mut out = 0u32;
    let mut mm = m;
    while mm != 0 {
        let i = mm.trailing_zeros() as usize;
        mm &= mm - 1;
        out |= 1u32 << p[i];
    }
    out
}

fn is_canonical_masks(masks: &[u32], aut: &[Vec<usize>]) -> bool {
    let mut tmp = vec![0u32; masks.len()];
    for p in aut {
        for (i, &m) in masks.iter().enumerate() {
            tmp[i] = permute_mask(m, p);
        }
        tmp.sort_unstable_by(|a, b| b.cmp(a));
        if tmp.as_slice() > masks {
            return false;
        }
    }
    true
}

// Check C6-freeness of {0} + H + {single vertex w with mask m}
fn mask_allowed(h_adj: &[u32], d0: usize, m: u32) -> bool {
    let n = 1 + d0 + 1;
    let mut adj = vec![0u32; n];
    for u in 0..d0 {
        adj[0] |= 1u32 << (u + 1);
        adj[u + 1] |= 1u32 << 0;
        adj[u + 1] |= h_adj[u] << 1;
    }
    let w = 1 + d0;
    adj[w] = m << 1;
    for u in 0..d0 {
        if (m & (1u32 << u)) != 0 {
            adj[u + 1] |= 1u32 << w;
        }
    }
    !creates_c6_through_vertex(&adj, w)
}

fn creates_c6_through_vertex(adj: &[u32], v: usize) -> bool {
    // Check if v lies on a C_6: simple path of length 5 between two distinct neighbors of v
    let mut mu = adj[v];
    while mu != 0 {
        let u = mu.trailing_zeros() as usize;
        mu &= mu - 1;
        let f0 = !((1u32 << v) | (1u32 << u));
        let mut mw1 = adj[u] & f0;
        while mw1 != 0 {
            let w1 = mw1.trailing_zeros() as usize;
            mw1 &= mw1 - 1;
            let f1 = f0 & !(1u32 << w1);
            let mut mw2 = adj[w1] & f1;
            while mw2 != 0 {
                let w2 = mw2.trailing_zeros() as usize;
                mw2 &= mw2 - 1;
                let f2 = f1 & !(1u32 << w2);
                let mut mw3 = adj[w2] & f2;
                while mw3 != 0 {
                    let w3 = mw3.trailing_zeros() as usize;
                    mw3 &= mw3 - 1;
                    if (adj[w3] & adj[v] & f2 & !(1u32 << w3)) != 0 {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn pair_compatible(h_adj: &[u32], d0: usize, m1: u32, m2: u32) -> bool {
    let n = 1 + d0 + 2;
    let mut adj = vec![0u32; n];
    for u in 0..d0 {
        adj[0] |= 1u32 << (u + 1);
        adj[u + 1] |= 1u32 << 0;
        adj[u + 1] |= h_adj[u] << 1;
    }
    let w1 = 1 + d0;
    let w2 = 2 + d0;
    adj[w1] = m1 << 1;
    adj[w2] = m2 << 1;
    for u in 0..d0 {
        if (m1 & (1u32 << u)) != 0 { adj[u + 1] |= 1u32 << w1; }
        if (m2 & (1u32 << u)) != 0 { adj[u + 1] |= 1u32 << w2; }
    }
    // Since m1 and m2 are individually allowed, any C6 must use both w1 and w2.
    // Check if there is a C6 containing w2 (which must also contain w1, guaranteed by C6-freeness of m2 alone).
    !creates_c6_through_vertex(&adj, w2)
}

// Fast check: given a partial graph (adj_t = confirmed edges, adj_p = possible edges = adj_t | unk)
// with trail-based undo, solve G[R] for C_6-free completion with deg >= d0.
struct Solver {
    n: usize,
    d0: usize,
    r_start: usize,
    adj_t: Vec<u32>,
    adj_p: Vec<u32>,
    deg_t: Vec<u32>,
    deg_p: Vec<u32>,
    // Trail of changes: (u, v, is_true)
    trail: Vec<(usize, usize, bool)>,
    nodes: u64,
    witness: Option<Vec<(usize, usize)>>,
    _verbose: bool,
    // For twin vertices in R (same mask in B)
    _b_masks: Vec<u32>,
}

impl Solver {
    fn new(n: usize, d0: usize, h_adj: &[u32], b_masks: &[u32], verbose: bool) -> Self {
        let r_start = 1 + d0;
        let mut adj_t = vec![0u32; n];
        let mut adj_p = vec![0u32; n];
        // Edges of {0} + H
        for u in 0..d0 {
            adj_t[0] |= 1u32 << (u + 1);
            adj_t[u + 1] |= 1u32 << 0;
            adj_t[u + 1] |= h_adj[u] << 1;
        }
        // Edges of B
        for (i, &m) in b_masks.iter().enumerate() {
            let w = r_start + i;
            adj_t[w] = m << 1;
            for u in 0..d0 {
                if (m & (1u32 << u)) != 0 {
                    adj_t[u + 1] |= 1u32 << w;
                }
            }
        }
        adj_p.copy_from_slice(&adj_t);
        // Possible edges in R
        for i in r_start..n {
            for j in (i + 1)..n {
                adj_p[i] |= 1u32 << j;
                adj_p[j] |= 1u32 << i;
            }
        }
        let deg_t: Vec<u32> = adj_t.iter().map(|m| m.count_ones()).collect();
        let deg_p: Vec<u32> = adj_p.iter().map(|m| m.count_ones()).collect();
        Solver {
            n, d0, r_start, adj_t, adj_p, deg_t, deg_p,
            trail: Vec::with_capacity(n * n),
            nodes: 0,
            witness: None,
            _verbose: verbose,
            _b_masks: b_masks.to_vec(),
        }
    }

    fn undo_to(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let (u, v, is_true) = self.trail.pop().unwrap();
            if is_true {
                self.adj_t[u] &= !(1u32 << v);
                self.adj_t[v] &= !(1u32 << u);
                self.deg_t[u] -= 1;
                self.deg_t[v] -= 1;
            } else {
                self.adj_p[u] |= 1u32 << v;
                self.adj_p[v] |= 1u32 << u;
                self.deg_p[u] += 1;
                self.deg_p[v] += 1;
            }
        }
    }

    // Queue of unit propagations: (u, v, val)
    fn assign_and_propagate(&mut self, init_u: usize, init_v: usize, init_val: bool, q: &mut Vec<(usize, usize, bool)>) -> bool {
        q.clear();
        q.push((init_u, init_v, init_val));
        while let Some((u, v, val)) = q.pop() {
            let bit_v = 1u32 << v;
            let bit_u = 1u32 << u;
            let is_t = (self.adj_t[u] & bit_v) != 0;
            let is_p = (self.adj_p[u] & bit_v) != 0;
            if val {
                if !is_p { return false; }
                if is_t { continue; }
                // Set edge TRUE
                self.adj_t[u] |= bit_v;
                self.adj_t[v] |= bit_u;
                self.deg_t[u] += 1;
                self.deg_t[v] += 1;
                self.trail.push((u, v, true));
                // Check if (u, v) completes a C_6
                if has_path5(&self.adj_t, u, v) {
                    return false;
                }
                // Propagate all P_5 closures containing edge (u, v)!
                // A P_5 (a-b-c-d-e-f) containing (u, v) has (u, v) at position:
                // (a,b) [pos 0], (b,c) [pos 1], (c,d) [pos 2] (symmetrically the other 2 via swap u,v)
                if !self.propagate_p5_closures(u, v, q) { return false; }
                if !self.propagate_p5_closures(v, u, q) { return false; }
            } else {
                if is_t { return false; }
                if !is_p { continue; }
                // Set edge FALSE
                self.adj_p[u] &= !bit_v;
                self.adj_p[v] &= !bit_u;
                self.deg_p[u] -= 1;
                self.deg_p[v] -= 1;
                self.trail.push((u, v, false));
                // Degree checks for u and v
                let d0 = self.d0 as u32;
                if self.deg_p[u] < d0 || self.deg_p[v] < d0 {
                    return false;
                }
                if self.deg_p[u] == d0 && self.deg_t[u] < d0 {
                    let mut unk = self.adj_p[u] & !self.adj_t[u];
                    while unk != 0 {
                        let x = unk.trailing_zeros() as usize;
                        unk &= unk - 1;
                        q.push((u, x, true));
                    }
                }
                if self.deg_p[v] == d0 && self.deg_t[v] < d0 {
                    let mut unk = self.adj_p[v] & !self.adj_t[v];
                    while unk != 0 {
                        let x = unk.trailing_zeros() as usize;
                        unk &= unk - 1;
                        q.push((v, x, true));
                    }
                }
            }
        }
        true
    }

    // Check P_5 paths where oriented edge (u -> v) is at position 0, 1, or 2:
    // Pos 0: u - v - w1 - w2 - w3 - w4  => forbid (u, w4)
    // Pos 1: x - u - v - w1 - w2 - w3   => forbid (x, w3)
    // Pos 2: x2 - x1 - u - v - w1 - w2  => forbid (x2, w2)
    fn propagate_p5_closures(&self, u: usize, v: usize, q: &mut Vec<(usize, usize, bool)>) -> bool {
        let buv = (1u32 << u) | (1u32 << v);
        let f0 = !buv;

        // Pos 0: u - v - w1 - w2 - w3 - w4
        let mut mw1 = self.adj_t[v] & f0;
        while mw1 != 0 {
            let w1 = mw1.trailing_zeros() as usize;
            mw1 &= mw1 - 1;
            let f1 = f0 & !(1u32 << w1);
            let mut mw2 = self.adj_t[w1] & f1;
            while mw2 != 0 {
                let w2 = mw2.trailing_zeros() as usize;
                mw2 &= mw2 - 1;
                let f2 = f1 & !(1u32 << w2);
                let mut mw3 = self.adj_t[w2] & f2;
                while mw3 != 0 {
                    let w3 = mw3.trailing_zeros() as usize;
                    mw3 &= mw3 - 1;
                    let f3 = f2 & !(1u32 << w3);
                    let mut c = self.adj_t[w3] & f3 & self.adj_t[u];
                    if c != 0 { return false; }
                    c = self.adj_t[w3] & f3 & self.adj_p[u];
                    while c != 0 {
                        let w4 = c.trailing_zeros() as usize;
                        c &= c - 1;
                        q.push((u, w4, false));
                    }
                }
            }
        }

        // Pos 1: x - u - v - w1 - w2 - w3
        let mut mx = self.adj_t[u] & f0;
        while mx != 0 {
            let x = mx.trailing_zeros() as usize;
            mx &= mx - 1;
            let fx = f0 & !(1u32 << x);
            let mut mw1 = self.adj_t[v] & fx;
            while mw1 != 0 {
                let w1 = mw1.trailing_zeros() as usize;
                mw1 &= mw1 - 1;
                let f1 = fx & !(1u32 << w1);
                let mut mw2 = self.adj_t[w1] & f1;
                while mw2 != 0 {
                    let w2 = mw2.trailing_zeros() as usize;
                    mw2 &= mw2 - 1;
                    let f2 = f1 & !(1u32 << w2);
                    if (self.adj_t[w2] & f2 & self.adj_t[x]) != 0 { return false; }
                    let mut c = self.adj_t[w2] & f2 & self.adj_p[x];
                    while c != 0 {
                        let w3 = c.trailing_zeros() as usize;
                        c &= c - 1;
                        q.push((x, w3, false));
                    }
                }
            }
        }

        // Pos 2: x2 - x1 - u - v - w1 - w2
        let mut mx1 = self.adj_t[u] & f0;
        while mx1 != 0 {
            let x1 = mx1.trailing_zeros() as usize;
            mx1 &= mx1 - 1;
            let fx1 = f0 & !(1u32 << x1);
            let mut mx2 = self.adj_t[x1] & fx1;
            while mx2 != 0 {
                let x2 = mx2.trailing_zeros() as usize;
                mx2 &= mx2 - 1;
                let fx2 = fx1 & !(1u32 << x2);
                let mut mw1 = self.adj_t[v] & fx2;
                while mw1 != 0 {
                    let w1 = mw1.trailing_zeros() as usize;
                    mw1 &= mw1 - 1;
                    let f1 = fx2 & !(1u32 << w1);
                    if (self.adj_t[w1] & f1 & self.adj_t[x2]) != 0 { return false; }
                    let mut c = self.adj_t[w1] & f1 & self.adj_p[x2];
                    while c != 0 {
                        let w2 = c.trailing_zeros() as usize;
                        c &= c - 1;
                        q.push((x2, w2, false));
                    }
                }
            }
        }
        true
    }

    fn initial_prune(&mut self) -> bool {
        let mut q = Vec::new();
        let r_start = self.r_start;
        let n = self.n;
        // Propagate all existing P_5 closures in {0}+H+B!
        for u in 0..n {
            let mut m = self.adj_t[u] & !((1u32 << (u + 1)) - 1);
            while m != 0 {
                let v = m.trailing_zeros() as usize;
                m &= m - 1;
                if !self.propagate_p5_closures(u, v, &mut q) { return false; }
                if !self.propagate_p5_closures(v, u, &mut q) { return false; }
            }
        }
        // Apply queued forbidden edges (and degree propagations)
        let mut q2 = Vec::new();
        while let Some((u, v, val)) = q.pop() {
            if !self.assign_and_propagate(u, v, val, &mut q2) {
                return false;
            }
        }
        // Also check initial forced-TRUE if deg_p == d0
        let d0 = self.d0 as u32;
        for u in r_start..n {
            if self.deg_p[u] < d0 { return false; }
            if self.deg_p[u] == d0 && self.deg_t[u] < d0 {
                let mut unk = self.adj_p[u] & !self.adj_t[u];
                while unk != 0 {
                    let v = unk.trailing_zeros() as usize;
                    unk &= unk - 1;
                    if !self.assign_and_propagate(u, v, true, &mut q2) {
                        return false;
                    }
                }
            }
        }
        true
    }

    // Stronger check: for each pair of distinct vertices u, v with (u, v) in unk,
    // wait: initial_prune already caught all length-5 paths in adj_t!
    // Also check if two vertices w1, w2 in R have identical b_mask and identical initial R-neighbors
    // We can do simple exact search with MRV branching.
    fn search(&mut self) -> bool {
        self.nodes += 1;
        let r_start = self.r_start;
        let n = self.n;
        let d0 = self.d0 as u32;

        // Check quick degree-sum bound: sum_{u in R, deg_t < d0} (d0 - deg_t) <= sum_{u in R} unk_deg?
        // Actually pick vertex u in R with deg_t[u] < d0 and minimum slack (deg_p[u] - d0).
        let mut best_u = usize::MAX;
        let mut best_slack = u32::MAX;
        let mut best_unk = 0u32;
        for u in r_start..n {
            if self.deg_p[u] < d0 {
                return false;
            }
            if self.deg_t[u] < d0 {
                let slack = self.deg_p[u] - d0;
                let unk = self.adj_p[u] & !self.adj_t[u];
                if slack < best_slack || (slack == best_slack && (self.deg_t[u] > self.deg_t[best_u])) {
                    best_slack = slack;
                    best_u = u;
                    best_unk = unk;
                }
            }
        }
        if best_u == usize::MAX {
            // Every vertex has deg_t >= d0! Verify C_6-free!
            if find_any_c6(&self.adj_t, n).is_none() {
                let mut edges = Vec::new();
                for i in 0..n {
                    for j in (i + 1)..n {
                        if (self.adj_t[i] & (1u32 << j)) != 0 {
                            edges.push((i, j));
                        }
                    }
                }
                self.witness = Some(edges);
                return true;
            }
            return false;
        }
        // Pick neighbor v in best_unk with smallest slack (deg_p[v] - d0) (preferring deficit vertices first)
        let mut best_v = usize::MAX;
        let mut best_score = (2u32, u32::MAX, 0u32);
        let mut mu = best_unk;
        while mu != 0 {
            let v = mu.trailing_zeros() as usize;
            mu &= mu - 1;
            let need_v = if self.deg_t[v] < d0 { 0 } else { 1 };
            let slack_v = self.deg_p[v].saturating_sub(d0);
            let score = (need_v, slack_v, u32::MAX - self.deg_t[v]);
            if score < best_score {
                best_score = score;
                best_v = v;
            }
        }
        // Try TRUE then FALSE (or FALSE first when slack is 0 — already propagated)
        let mark = self.trail.len();
        let mut q = Vec::new();
        // Branch 1: TRUE
        if self.assign_and_propagate(best_u, best_v, true, &mut q) {
            if self.search() {
                return true;
            }
        }
        self.undo_to(mark);

        // Branch 2: FALSE
        if self.assign_and_propagate(best_u, best_v, false, &mut q) {
            if self.search() {
                return true;
            }
        }
        self.undo_to(mark);
        false
    }
}

fn solve_case(n: usize, d0: usize, verbose: bool) -> (Option<Vec<(usize, usize)>>, u64, u64, u64) {
    let r = n - 1 - d0;
    let h_list = canonical_p5_free_graphs(d0);
    if verbose {
        eprintln!("N={} d0={} r={}: {} canonical P5-free H graphs", n, d0, r, h_list.len());
    }
    let mut total_b = 0u64;
    let mut total_nodes = 0u64;
    let mut h_idx = 0u64;
    for (h_adj, aut) in &h_list {
        h_idx += 1;
        let need: Vec<usize> = (0..d0)
            .map(|u| d0.saturating_sub(1 + h_adj[u].count_ones() as usize))
            .collect();
        // Allowed masks m in 0..(1<<d0)
        let mut allowed = Vec::new();
        for m in 0u32..(1u32 << d0) {
            if mask_allowed(h_adj, d0, m) {
                allowed.push(m);
            }
        }
        // Sort descending so masks are placed in non-increasing order
        allowed.sort_unstable_by(|a, b| b.cmp(a));
        let na = allowed.len();
        let mut compat = vec![vec![false; na]; na];
        for i in 0..na {
            for j in i..na {
                let c = pair_compatible(h_adj, d0, allowed[i], allowed[j]);
                compat[i][j] = c;
                compat[j][i] = c;
            }
        }
        // Precompute suffix max degree contributions? Even simpler: track deg_b[0..d0] and remaining slots.
        // Also enforce exact pair-neighborhood bound: for each mask m with popcount >= 2,
        // if m appears c >= 2 times, then c * (d0 - 2) <= r!
        let max_pair_cnt = if d0 >= 3 { (r / (d0 - 2)).max(1) } else { r };
        // Also for |m| >= 3, at most 1 copy!
        let mut max_cnt = vec![r; na];
        for i in 0..na {
            let pc = allowed[i].count_ones();
            if pc >= 3 {
                max_cnt[i] = 1;
            } else if pc == 2 {
                max_cnt[i] = max_pair_cnt;
            }
        }
        // Wait: also if any vertex w has mask m with popcount == 0, it needs d0 neighbors in R.
        // Actually track current max_addable[u] from allowed[start_idx..].
        let mut avail_by_u = vec![vec![0u32; d0]; na + 1];
        for i in (0..na).rev() {
            for u in 0..d0 {
                avail_by_u[i][u] = avail_by_u[i + 1][u] | (if (allowed[i] & (1u32 << u)) != 0 { 1 } else { 0 });
            }
        }
        // Upper bound on popcount of allowed[i..na]
        let mut max_pop_from = vec![0usize; na + 1];
        for i in (0..na).rev() {
            max_pop_from[i] = max_pop_from[i + 1].max(allowed[i].count_ones() as usize);
        }

        let mut chosen = Vec::with_capacity(r);
        let mut chosen_idx = Vec::with_capacity(r);
        let mut deg_b = vec![0usize; d0];
        let mut cnt = vec![0usize; na];
        let mut h_b = 0u64;
        let mut h_nodes = 0u64;
        let mut found: Option<Vec<(usize, usize)>> = None;

        #[allow(clippy::too_many_arguments)]
        fn gen_b(
            pos: usize,
            start_i: usize,
            r: usize,
            d0: usize,
            n: usize,
            h_adj: &[u32],
            aut: &[Vec<usize>],
            need: &[usize],
            allowed: &[u32],
            compat: &[Vec<bool>],
            max_cnt: &[usize],
            avail_by_u: &[Vec<u32>],
            max_pop_from: &[usize],
            chosen: &mut Vec<u32>,
            chosen_idx: &mut Vec<usize>,
            deg_b: &mut [usize],
            cnt: &mut [usize],
            total_b: &mut u64,
            total_nodes: &mut u64,
            found: &mut Option<Vec<(usize, usize)>>,
            verbose: bool,
        ) {
            if found.is_some() { return; }
            let rem = r - pos;
            if rem == 0 {
                for u in 0..d0 {
                    if deg_b[u] < need[u] { return; }
                }
                if !is_canonical_masks(chosen, aut) {
                    return;
                }
                // Check full C6-freeness of {0} + H + B (handles 3-vertex B-cycles w1-u1-w2-u2-w3-u3-w1!)
                let mut solver = Solver::new(n, d0, h_adj, chosen, verbose);
                if find_any_c6(&solver.adj_t, n).is_some() {
                    return;
                }
                *total_b += 1;
                if solver.initial_prune() {
                    if solver.search() {
                        *total_nodes += solver.nodes;
                        *found = solver.witness;
                        return;
                    }
                }
                *total_nodes += solver.nodes;
                return;
            }
            // Pruning 1: each vertex u must still be able to reach need[u]
            let mut sum_def = 0usize;
            for u in 0..d0 {
                if deg_b[u] < need[u] {
                    let def = need[u] - deg_b[u];
                    if def > rem { return; }
                    sum_def += def;
                }
            }
            if start_i >= allowed.len() { return; }
            // Pruning 2: total deficit <= rem * max_possible_mask_size?
            // Stronger: since any vertex with |m| >= 3 kills >=3 vertices from further pairs,
            // wait: simple sound bound: each remaining slot adds at most min(d0, max_pop_from[start_i]) edges!
            let max_step = max_pop_from[start_i];
            if sum_def > rem * max_step { return; }
            for u in 0..d0 {
                if deg_b[u] < need[u] && avail_by_u[start_i][u] == 0 {
                    return;
                }
            }
            // Note: we can also skip masks i that have count >= max_cnt[i] or are incompatible with chosen_idx
            // AND strong bound: if we restrict to masks of size <= 2 from here, every remaining pair uses
            // at most 2 edges, wait already covered by max_pop_from[start_i] if sorted by popcount!
            // Wait: `allowed` is sorted by integer value, not popcount — still sound!
            // Also check: can remaining need[u] be filled using only compatible masks?
            // Compute per-u compatible remaining capacity!
            let mut cap_u = [0usize; 8];
            let mut cap_total = 0usize;
            let mut max_c_pop = 0usize;
            for i in start_i..allowed.len() {
                if cnt[i] >= max_cnt[i] { continue; }
                let mut ok = true;
                for &ci in chosen_idx.iter() {
                    if !compat[ci][i] { ok = false; break; }
                }
                if !ok { continue; }
                let m = allowed[i];
                let pc = m.count_ones() as usize;
                if pc > max_c_pop { max_c_pop = pc; }
                let c_avail = (max_cnt[i] - cnt[i]).min(rem);
                cap_total += c_avail;
                let mut mm = m;
                while mm != 0 {
                    let u = mm.trailing_zeros() as usize;
                    mm &= mm - 1;
                    cap_u[u] += c_avail;
                }
            }
            let _ = cap_total;
            for u in 0..d0 {
                if deg_b[u] + cap_u[u] < need[u] { return; }
            }
            if sum_def > rem * max_c_pop { return; }

            // Branch on next mask i >= start_i
            for i in start_i..allowed.len() {
                if cnt[i] >= max_cnt[i] { continue; }
                let mut ok = true;
                for &ci in chosen_idx.iter() {
                    if !compat[ci][i] { ok = false; break; }
                }
                if !ok { continue; }
                let m = allowed[i];
                // Quick check: if rem == 1, adding m must finish all deficits
                if rem == 1 {
                    let mut all_ok = true;
                    for u in 0..d0 {
                        if deg_b[u] + (((m >> u) & 1) as usize) < need[u] {
                            all_ok = false; break;
                        }
                    }
                    if !all_ok { continue; }
                }
                chosen.push(m);
                chosen_idx.push(i);
                cnt[i] += 1;
                let mut mm = m;
                while mm != 0 {
                    let u = mm.trailing_zeros() as usize;
                    mm &= mm - 1;
                    deg_b[u] += 1;
                }
                gen_b(
                    pos + 1, i, r, d0, n, h_adj, aut, need, allowed, compat, max_cnt,
                    avail_by_u, max_pop_from, chosen, chosen_idx, deg_b, cnt,
                    total_b, total_nodes, found, verbose,
                );
                let mut mm = m;
                while mm != 0 {
                    let u = mm.trailing_zeros() as usize;
                    mm &= mm - 1;
                    deg_b[u] -= 1;
                }
                cnt[i] -= 1;
                chosen_idx.pop();
                chosen.pop();
                if found.is_some() { return; }
            }
        }

        gen_b(
            0, 0, r, d0, n, h_adj, aut, &need, &allowed, &compat, &max_cnt,
            &avail_by_u, &max_pop_from, &mut chosen, &mut chosen_idx, &mut deg_b, &mut cnt,
            &mut h_b, &mut h_nodes, &mut found, verbose,
        );
        total_b += h_b;
        total_nodes += h_nodes;
        if verbose {
            eprintln!("  H#{}/{} |E(H)|={} |Aut|={} -> B_cases={} nodes={} found={}",
                h_idx, h_list.len(),
                h_adj.iter().map(|x| x.count_ones()).sum::<u32>() / 2,
                aut.len(), h_b, h_nodes, found.is_some());
        }
        if let Some(w) = found {
            return (Some(w), h_list.len() as u64, total_b, total_nodes);
        }
    }
    (None, h_list.len() as u64, total_b, total_nodes)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: {} <N> <d0> [--verbose]", args[0]);
        std::process::exit(1);
    }
    let n: usize = args[1].parse().unwrap();
    let d0: usize = args[2].parse().unwrap();
    let verbose = args.iter().any(|a| a == "--verbose");
    let t0 = Instant::now();
    let (wit, nh, nb, nodes) = solve_case(n, d0, verbose);
    let dt = t0.elapsed().as_secs_f64();
    match wit {
        Some(edges) => {
            println!("SAT N={} d0={} |E|={} H={} B={} nodes={} time={:.4}s", n, d0, edges.len(), nh, nb, nodes, dt);
            println!("EDGES {:?}", edges);
        }
        None => {
            println!("UNSAT N={} d0={} H={} B={} nodes={} time={:.4}s", n, d0, nh, nb, nodes, dt);
        }
    }
}
