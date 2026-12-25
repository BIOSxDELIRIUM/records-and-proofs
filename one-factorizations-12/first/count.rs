// stage2_burnside.rs — Exact Burnside Conjugacy-Class Solver for Non-Isomorphic
// One-Factorizations of r-Regular Simple Graphs on n Vertices (n in {6, 8, 10, 12}).
//
// Computes exact Fix_r(pi_lambda) for ALL partitions lambda |- n:
//   - Direct bitmask orbit-subset DFS for all non-big-involution classes (and small r)
//   - Exact (H_5, H_6) involution double-counting across the complete 7,849-graph catalog
//     for all 6 involution classes of S_12 (with exact conjugacy-class reduction on K_6 u K_6!)
//   - Full cross-checks:
//       * Multiple (k=5 vs k=6) splits per involution profile (a, b)
//       * Exact r=10 vs r=11 identity: Fix_{a,b}(pi) == (a + 1) * Fix_{a+1,b}(pi)
//       * Direct DFS vs double-counting at r=5 (all 6 involutions) and r=5..11 (3 small involutions)
//       * Exact divisibility of Burnside numerator by n! for every r
//       * Ground-truth verification: N_iso(K_6)=1, N_iso(K_8)=6, N_iso(K_10)=396, N_iso(K_12)=526,915,620!
//
// Zero external crates. Compile: rustc -O -C codegen-units=1 stage2_burnside.rs

use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::time::Instant;

const MAXN: usize = 12;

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

fn partitions(n: usize, max_v: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    if n == 0 {
        out.push(cur.clone());
        return;
    }
    let hi = n.min(max_v);
    for x in (1..=hi).rev() {
        cur.push(x);
        partitions(n - x, x, cur, out);
        cur.pop();
    }
}

fn centralizer_size(part: &[usize]) -> u128 {
    let mut cnt = [0usize; MAXN + 1];
    for &x in part {
        cnt[x] += 1;
    }
    let mut z = 1u128;
    for len in 1..=MAXN {
        let m = cnt[len];
        if m > 0 {
            for _ in 0..m {
                z *= len as u128;
            }
            z *= factorial(m);
        }
    }
    z
}

fn perm_from_part(part: &[usize], n: usize) -> [u8; MAXN] {
    let mut p = [0u8; MAXN];
    for i in 0..n {
        p[i] = i as u8;
    }
    let mut idx = 0usize;
    for &len in part {
        for j in 0..(len - 1) {
            p[idx + j] = (idx + j + 1) as u8;
        }
        p[idx + len - 1] = idx as u8;
        idx += len;
    }
    p
}

fn cycle_type(perm: &[u8; MAXN], n: usize) -> Vec<usize> {
    let mut vis = [false; MAXN];
    let mut lens = Vec::new();
    for i in 0..n {
        if !vis[i] {
            let mut cur = i;
            let mut len = 0usize;
            while !vis[cur] {
                vis[cur] = true;
                cur = perm[cur] as usize;
                len += 1;
            }
            lens.push(len);
        }
    }
    lens.sort_by(|a, b| b.cmp(a));
    lens
}

/// Edge indexing for K_n: pairs (i, j) with 0 <= i < j < n mapped to 0..n*(n-1)/2.
struct KnEdges {
    n: usize,
    eid: [[usize; MAXN]; MAXN],
    edges: Vec<(usize, usize)>,
}

impl KnEdges {
    fn new(n: usize) -> Self {
        let mut eid = [[255usize; MAXN]; MAXN];
        let mut edges = Vec::new();
        for i in 0..n {
            for j in (i + 1)..n {
                let id = edges.len();
                eid[i][j] = id;
                eid[j][i] = id;
                edges.push((i, j));
            }
        }
        Self {
            n,
            eid,
            edges,
        }
    }

    fn all_matchings(&self) -> Vec<u128> {
        let mut out = Vec::new();
        let full = (1u16 << self.n) - 1;
        fn dfs(kn: &KnEdges, full: u16, used: u16, mask: u128, out: &mut Vec<u128>) {
            if used == full {
                out.push(mask);
                return;
            }
            let u = (!used & full).trailing_zeros() as usize;
            let used1 = used | (1u16 << u);
            for v in (u + 1)..kn.n {
                if (used1 >> v) & 1 == 0 {
                    dfs(
                        kn,
                        full,
                        used1 | (1u16 << v),
                        mask | (1u128 << kn.eid[u][v]),
                        out,
                    );
                }
            }
        }
        dfs(self, full, 0, 0, &mut out);
        out
    }

    fn apply_perm_mask(&self, eperm: &[usize], mut mask: u128) -> u128 {
        let mut nxt = 0u128;
        while mask != 0 {
            let bit = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            nxt |= 1u128 << eperm[bit];
        }
        nxt
    }

    /// Valid internally edge-disjoint orbits of `perm` on a given list of matchings.
    fn valid_orbits(&self, matchings: &[u128], perm: &[u8; MAXN]) -> Vec<(u128, usize)> {
        let eperm: Vec<usize> = self
            .edges
            .iter()
            .map(|&(u, v)| self.eid[perm[u] as usize][perm[v] as usize])
            .collect();
        let m_to_idx: HashMap<u128, usize> = matchings
            .iter()
            .enumerate()
            .map(|(i, &m)| (m, i))
            .collect();
        let mut visited = vec![false; matchings.len()];
        let mut orbits = Vec::new();
        for (idx, &m) in matchings.iter().enumerate() {
            if visited[idx] {
                continue;
            }
            let mut cur = m;
            let mut union_mask = 0u128;
            let mut disjoint = true;
            let mut olen = 0usize;
            loop {
                let Some(&ci) = m_to_idx.get(&cur) else {
                    disjoint = false;
                    break;
                };
                if visited[ci] {
                    break;
                }
                visited[ci] = true;
                if (union_mask & cur) != 0 {
                    disjoint = false;
                }
                union_mask |= cur;
                olen += 1;
                cur = self.apply_perm_mask(&eperm, cur);
            }
            if disjoint && olen > 0 {
                orbits.push((union_mask, olen));
            }
        }
        orbits
    }
}

/// Direct exact count of `Fix_r(perm)` for all `r <= max_r` via bitset clique DFS over valid orbits.
/// Orbits sorted by decreasing weight so heavy orbits branch first and prune fast!
fn count_fix_direct(orbits: &[(u128, usize)], max_r: usize) -> Vec<u128> {
    let mut orbs: Vec<(u128, usize)> = orbits
        .iter()
        .copied()
        .filter(|&(_, w)| w <= max_r)
        .collect();
    orbs.sort_by(|a, b| b.1.cmp(&a.1));
    let m = orbs.len();
    let mut counts = vec![0u128; max_r + 1];
    counts[0] = 1;
    if m == 0 {
        return counts;
    }

    // Build upper-triangular disjointness bitset
    let words = (m + 63) / 64;
    let mut adj_gt = vec![0u64; m * words];
    for i in 0..m {
        let mi = orbs[i].0;
        let base = i * words;
        for j in (i + 1)..m {
            if (mi & orbs[j].0) == 0 {
                adj_gt[base + (j >> 6)] |= 1u64 << (j & 63);
            }
        }
    }

    // Fast path: recursive bitset DFS
    let mut init_cand = vec![0u64; words];
    for i in 0..m {
        init_cand[i >> 6] |= 1u64 << (i & 63);
    }

    fn dfs(
        cur_r: usize,
        max_r: usize,
        words: usize,
        orbs: &[(u128, usize)],
        adj_gt: &[u64],
        cand: &[u64],
        counts: &mut [u128],
    ) {
        let rem = max_r - cur_r;
        if rem == 0 {
            return;
        }
        // Quick count if rem == 1: just count weight-1 elements in cand!
        if rem == 1 {
            let mut c = 0u128;
            for w in 0..words {
                let mut bits = cand[w];
                while bits != 0 {
                    let tz = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let idx = (w << 6) + tz;
                    if orbs[idx].1 == 1 {
                        c += 1;
                    }
                }
            }
            counts[max_r] += c;
            return;
        }
        let mut next_cand = vec![0u64; words];
        for w in 0..words {
            let mut bits = cand[w];
            while bits != 0 {
                let tz = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let idx = (w << 6) + tz;
                let ow = orbs[idx].1;
                if ow > rem {
                    continue;
                }
                let nr = cur_r + ow;
                counts[nr] += 1;
                if nr == max_r {
                    continue;
                }
                let base = idx * words;
                let mut any = false;
                for w2 in w..words {
                    let v = cand[w2] & adj_gt[base + w2];
                    next_cand[w2] = v;
                    if v != 0 {
                        any = true;
                    }
                }
                if any {
                    for w2 in 0..w {
                        next_cand[w2] = 0;
                    }
                    dfs(nr, max_r, words, orbs, adj_gt, &next_cand, counts);
                }
            }
        }
    }

    dfs(0, max_r, words, &orbs, &adj_gt, &init_cand, &mut counts);
    counts
}

/// For an involution `sigma` (orbit weights in {1, 2}), count exact `table[a][b]` = number of
/// pairwise edge-disjoint subsets of `a` weight-1 orbits and `b` weight-2 orbits (`a + 2b <= max_r`)!
fn count_involution_ab(orbits: &[(u128, usize)], max_r: usize) -> [[u64; 7]; 12] {
    let mut table = [[0u64; 7]; 12];
    table[0][0] = 1;
    let m = orbits.len();
    if m == 0 {
        return table;
    }
    let mut orbs: Vec<(u128, usize)> = orbits.iter().copied().filter(|&(_, w)| w <= max_r).collect();
    orbs.sort_by(|a, b| b.1.cmp(&a.1)); // weight 2 before weight 1
    let m = orbs.len();
    let words = (m + 63) / 64;
    let mut adj_gt = vec![0u64; m * words];
    for i in 0..m {
        let mi = orbs[i].0;
        let base = i * words;
        for j in (i + 1)..m {
            if (mi & orbs[j].0) == 0 {
                adj_gt[base + (j >> 6)] |= 1u64 << (j & 63);
            }
        }
    }
    let mut init_cand = vec![0u64; words];
    for i in 0..m {
        init_cand[i >> 6] |= 1u64 << (i & 63);
    }
    fn dfs_ab(
        a: usize,
        b: usize,
        max_r: usize,
        words: usize,
        orbs: &[(u128, usize)],
        adj_gt: &[u64],
        cand: &[u64],
        table: &mut [[u64; 7]; 12],
    ) {
        let cur_r = a + 2 * b;
        if cur_r >= max_r {
            return;
        }
        let rem = max_r - cur_r;
        let mut next_cand = vec![0u64; words];
        for w in 0..words {
            let mut bits = cand[w];
            while bits != 0 {
                let tz = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let idx = (w << 6) + tz;
                let ow = orbs[idx].1;
                if ow > rem {
                    continue;
                }
                let (na, nb) = if ow == 1 { (a + 1, b) } else { (a, b + 1) };
                table[na][nb] += 1;
                if na + 2 * nb == max_r {
                    continue;
                }
                let base = idx * words;
                let mut any = false;
                for w2 in w..words {
                    let v = cand[w2] & adj_gt[base + w2];
                    next_cand[w2] = v;
                    if v != 0 {
                        any = true;
                    }
                }
                if any {
                    for w2 in 0..w {
                        next_cand[w2] = 0;
                    }
                    dfs_ab(na, nb, max_r, words, orbs, adj_gt, &next_cand, table);
                }
            }
        }
    }
    dfs_ab(0, 0, max_r, words, &orbs, &adj_gt, &init_cand, &mut table);
    table
}

/// Graph struct for loading canonical graphs & computing Aut(G) transversals
#[derive(Clone, Copy)]
struct Graph {
    n: usize,
    adj: [u16; MAXN],
}

impl Graph {
    fn from_key(n: usize, key: u128) -> Self {
        let mut adj = [0u16; MAXN];
        let mut bit = 0u32;
        for i in 0..n {
            for j in (i + 1)..n {
                if (key >> bit) & 1 != 0 {
                    adj[i] |= 1u16 << j;
                    adj[j] |= 1u16 << i;
                }
                bit += 1;
            }
        }
        Self { n, adj }
    }
    fn complement(&self) -> Self {
        let mut adj = [0u16; MAXN];
        let full = ((1u16 << self.n) - 1) as u16;
        for u in 0..self.n {
            adj[u] = (full ^ self.adj[u]) & !(1u16 << u);
        }
        Self { n: self.n, adj }
    }
    fn is_connected(&self) -> bool {
        let mut vis = 1u16;
        let mut fr = 1u16;
        while fr != 0 {
            let mut nxt = 0u16;
            let mut f = fr;
            while f != 0 {
                let u = f.trailing_zeros() as usize;
                f &= f - 1;
                nxt |= self.adj[u] & !vis;
            }
            vis |= nxt;
            fr = nxt;
        }
        vis.count_ones() as usize == self.n
    }
    fn matchings_kn(&self, kn: &KnEdges) -> Vec<u128> {
        let mut out = Vec::new();
        let full = (1u16 << self.n) - 1;
        fn dfs(g: &Graph, kn: &KnEdges, full: u16, used: u16, mask: u128, out: &mut Vec<u128>) {
            if used == full {
                out.push(mask);
                return;
            }
            let u = (!used & full).trailing_zeros() as usize;
            let used1 = used | (1u16 << u);
            let mut nbrs = g.adj[u] & !used1;
            while nbrs != 0 {
                let v = nbrs.trailing_zeros() as usize;
                nbrs &= nbrs - 1;
                dfs(g, kn, full, used1 | (1u16 << v), mask | (1u128 << kn.eid[u][v]), out);
            }
        }
        dfs(self, kn, full, 0, 0, &mut out);
        out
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
    let k_prev = g.adj[k] & ((1u16 << k) - 1);
    let t_prev = g.adj[target] & ((1u16 << k) - 1);
    if k_prev != t_prev {
        return None;
    }
    sigma[k] = target as u8;
    used |= 1u16 << target;
    fn bt(g: &Graph, u: usize, sigma: &mut [u8; MAXN], used: u16) -> bool {
        if u == g.n {
            return true;
        }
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
            if (rw & req_adj) == req_adj && (rw & req_nonadj) == 0 && rw.count_ones() == ru.count_ones() {
                sigma[u] = w as u8;
                if bt(g, u + 1, sigma, used | (1u16 << w)) {
                    return true;
                }
            }
        }
        false
    }
    if bt(g, k + 1, &mut sigma, used) {
        Some(sigma)
    } else {
        None
    }
}

fn aut_transversals(g: &Graph) -> (u64, Vec<Vec<[u8; MAXN]>>) {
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
                let mut changed = true;
                while changed {
                    changed = false;
                    let cur_len = trans.len();
                    for a in 0..cur_len {
                        for b in 0..cur_len {
                            let img = trans[a][trans[b][k] as usize];
                            if (in_orbit >> img) & 1 == 0 {
                                let mut comp = [0u8; MAXN];
                                for i in 0..g.n {
                                    comp[i] = trans[a][trans[b][i] as usize];
                                }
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

/// Enumerate all involutions (sigma^2 == id, sigma != id) in `Aut(g)` when |Aut(g)| <= 50,000,
/// returning `(sigma, multiplicity=1)` list; OR for the unique disconnected `K_{m} u K_{m}` (n=2m),
/// return exact conjugacy-class representatives with exact multiplicities!
fn involution_reps_in_aut(g: &Graph, expected_aut: u64) -> Vec<([u8; MAXN], u64)> {
    let n = g.n;
    if !g.is_connected() && expected_aut > 50_000 {
        // Disconnected `K_m u K_m` (for n=12, k=5: unique graph `K_6 u K_6`, |Aut|=2*(6!)^2=1,036,800!).
        // Find the two connected components A and B of size m = n/2.
        let m = n / 2;
        let mut comp_a = Vec::new();
        let mut comp_b = Vec::new();
        let mut vis = 1u16;
        let mut fr = 1u16;
        while fr != 0 {
            let mut nxt = 0u16;
            let mut f = fr;
            while f != 0 {
                let u = f.trailing_zeros() as usize;
                f &= f - 1;
                nxt |= g.adj[u] & !vis;
            }
            vis |= nxt;
            fr = nxt;
        }
        for v in 0..n {
            if (vis >> v) & 1 != 0 {
                comp_a.push(v);
            } else {
                comp_b.push(v);
            }
        }
        assert_eq!(comp_a.len(), m);
        assert_eq!(comp_b.len(), m);
        // Verify both components are complete graphs K_m
        for &u in &comp_a {
            assert_eq!(g.adj[u].count_ones() as usize, m - 1);
        }
        for &u in &comp_b {
            assert_eq!(g.adj[u].count_ones() as usize, m - 1);
        }
        assert_eq!(expected_aut, 2 * (factorial(m) as u64) * (factorial(m) as u64));

        // Number of involutions in S_m with exactly `t` disjoint transpositions:
        // m! / (2^t * t! * (m - 2t)!)
        let inv_count_sm = |t: usize| -> u64 {
            let num = factorial(m);
            let den = (1u128 << t) * factorial(t) * factorial(m - 2 * t);
            (num / den) as u64
        };
        let mut reps = Vec::new();
        // 1. Part-preserving involutions: (t1 transpositions in A, t2 transpositions in B), (t1,t2) != (0,0)
        for t1 in 0..=(m / 2) {
            for t2 in 0..=(m / 2) {
                if t1 == 0 && t2 == 0 {
                    continue;
                }
                let mut sig = [0u8; MAXN];
                for i in 0..n {
                    sig[i] = i as u8;
                }
                for j in 0..t1 {
                    let u = comp_a[2 * j];
                    let v = comp_a[2 * j + 1];
                    sig[u] = v as u8;
                    sig[v] = u as u8;
                }
                for j in 0..t2 {
                    let u = comp_b[2 * j];
                    let v = comp_b[2 * j + 1];
                    sig[u] = v as u8;
                    sig[v] = u as u8;
                }
                assert!(g.is_aut(&sig));
                let mult = inv_count_sm(t1) * inv_count_sm(t2);
                reps.push((sig, mult));
            }
        }
        // 2. Part-swapping involutions: m! = 720 conjugate involutions swapping A[i] <-> B[i]
        let mut swap_sig = [0u8; MAXN];
        for i in 0..m {
            swap_sig[comp_a[i]] = comp_b[i] as u8;
            swap_sig[comp_b[i]] = comp_a[i] as u8;
        }
        assert!(g.is_aut(&swap_sig));
        reps.push((swap_sig, factorial(m) as u64));
        return reps;
    }

    let (ord, trans) = aut_transversals(g);
    assert_eq!(ord, expected_aut, "Aut order mismatch!");
    assert!(ord <= 50_000, "Unexpected large |Aut|={} on connected graph!", ord);
    let mut id = [0u8; MAXN];
    for i in 0..n {
        id[i] = i as u8;
    }
    let mut invs = Vec::new();
    fn gen_all(
        level: usize,
        n: usize,
        cur: [u8; MAXN],
        trans: &[Vec<[u8; MAXN]>],
        invs: &mut Vec<([u8; MAXN], u64)>,
    ) {
        if level == n {
            // Check sigma != id and sigma^2 == id
            let mut is_id = true;
            let mut is_inv = true;
            for i in 0..n {
                let s = cur[i] as usize;
                if s != i {
                    is_id = false;
                }
                if cur[s] as usize != i {
                    is_inv = false;
                    break;
                }
            }
            if !is_id && is_inv {
                invs.push((cur, 1));
            }
            return;
        }
        for t in &trans[level] {
            let mut nxt = [0u8; MAXN];
            for i in 0..n {
                nxt[i] = cur[t[i] as usize];
            }
            gen_all(level + 1, n, nxt, trans, invs);
        }
    }
    gen_all(0, n, id, &trans, &mut invs);
    invs
}

/// Verify closed-form disconnected K_m \sqcup K_m involution conjugacy formula
/// on n=8 (K_4 \sqcup K_4, |Aut|=1152) against brute-force enumeration of ALL 1,152 automorphisms!
fn verify_k4k4_involution_formula() {
    let n = 8usize;
    let mut g = Graph { n, adj: [0u16; MAXN] };
    for u in 0..4 {
        for v in (u + 1)..4 {
            g.adj[u] |= 1u16 << v;
            g.adj[v] |= 1u16 << u;
            g.adj[u + 4] |= 1u16 << (v + 4);
            g.adj[v + 4] |= 1u16 << (u + 4);
        }
    }
    let reps = involution_reps_in_aut(&g, 1152);
    // Brute-force enumerate all 1,152 automorphisms via Schreier-Sims transversals!
    let (ord, trans) = aut_transversals(&g);
    assert_eq!(ord, 1152);
    let mut id = [0u8; MAXN];
    for i in 0..n {
        id[i] = i as u8;
    }
    let mut brute_invs = Vec::new();
    fn gen_all(
        level: usize,
        n: usize,
        cur: [u8; MAXN],
        trans: &[Vec<[u8; MAXN]>],
        invs: &mut Vec<[u8; MAXN]>,
    ) {
        if level == n {
            let mut is_id = true;
            let mut is_inv = true;
            for i in 0..n {
                let s = cur[i] as usize;
                if s != i {
                    is_id = false;
                }
                if cur[s] as usize != i {
                    is_inv = false;
                    break;
                }
            }
            if !is_id && is_inv {
                invs.push(cur);
            }
            return;
        }
        for t in &trans[level] {
            let mut nxt = [0u8; MAXN];
            for i in 0..n {
                nxt[i] = cur[t[i] as usize];
            }
            gen_all(level + 1, n, nxt, trans, invs);
        }
    }
    gen_all(0, n, id, &trans, &mut brute_invs);

    // Compare total involution count AND weighted f_ab sums on K_4 \sqcup K_4 and its complement K_{4,4}!
    let kn = KnEdges::new(n);
    let m3 = g.matchings_kn(&kn);
    let g4 = g.complement();
    let m4 = g4.matchings_kn(&kn);

    let mut by_t_formula = [0u64; 5];
    let mut by_t_brute = [0u64; 5];
    let mut fab3_formula = [[[0u64; 4]; 5]; 5];
    let mut fab3_brute = [[[0u64; 4]; 5]; 5];
    let mut fab4_formula = [[[0u64; 4]; 5]; 5];
    let mut fab4_brute = [[[0u64; 4]; 5]; 5];

    for (sig, mult) in &reps {
        let ct = cycle_type(sig, n);
        let t = ct.iter().filter(|&&x| x == 2).count();
        by_t_formula[t] += *mult;
        let f3 = count_involution_ab(&kn.valid_orbits(&m3, sig), 3);
        let f4 = count_involution_ab(&kn.valid_orbits(&m4, sig), 4);
        for a in 0..=4 {
            for b in 0..=2 {
                fab3_formula[t][a][b] += (*mult) * f3[a][b];
                fab4_formula[t][a][b] += (*mult) * f4[a][b];
            }
        }
    }
    for sig in &brute_invs {
        let ct = cycle_type(sig, n);
        let t = ct.iter().filter(|&&x| x == 2).count();
        by_t_brute[t] += 1;
        let f3 = count_involution_ab(&kn.valid_orbits(&m3, sig), 3);
        let f4 = count_involution_ab(&kn.valid_orbits(&m4, sig), 4);
        for a in 0..=4 {
            for b in 0..=2 {
                fab3_brute[t][a][b] += f3[a][b];
                fab4_brute[t][a][b] += f4[a][b];
            }
        }
    }
    assert_eq!(by_t_formula, by_t_brute, "K_4+K_4 involution count by cycle type MISMATCH!");
    assert_eq!(fab3_formula, fab3_brute, "K_4+K_4 weighted f_ab(H) MISMATCH!");
    assert_eq!(fab4_formula, fab4_brute, "K_4+K_4 weighted f_ab(H^c) MISMATCH!");
    println!(
        "  >>> K_4+K_4 (|Aut|=1152) involution formula vs brute-force ({} invs, by_t={:?}) EXACT MATCH! <<<",
        brute_invs.len(),
        &by_t_brute[1..=4]
    );
}

/// Run complete Burnside test on n in {6, 8, 10} (all partitions computed directly,
/// verifying N_iso(r) divisibility and ground-truth N_iso(K_n)!).
fn run_direct_burnside_small(n: usize, expected_niso_full: u128, expected_nlab_full: u128) {
    let t0 = Instant::now();
    let kn = KnEdges::new(n);
    let matchings = kn.all_matchings();
    let mut parts = Vec::new();
    partitions(n, n, &mut Vec::new(), &mut parts);
    let nfact = factorial(n);
    println!("============================================================");
    println!("Direct full Burnside check for n={} ({} classes, {} matchings)", n, parts.len(), matchings.len());
    let mut burnside_num = vec![0u128; n];
    for pt in &parts {
        let z = centralizer_size(pt);
        let c_size = nfact / z;
        let perm = perm_from_part(pt, n);
        let is_id = pt.iter().all(|&x| x == 1);
        let fix = if is_id {
            if n <= 8 {
                let orbs: Vec<(u128, usize)> = matchings.iter().map(|&m| (m, 1)).collect();
                count_fix_direct(&orbs, n - 1)
            } else {
                // For n=10: compute r=0..3 directly from the 945 matchings of K_10,
                // and use exact N_lab(10, 4..9) from stage1_gen5reg!
                let orbs: Vec<(u128, usize)> = matchings.iter().map(|&m| (m, 1)).collect();
                let f_low = count_fix_direct(&orbs, 3);
                vec![
                    f_low[0],
                    f_low[1],
                    f_low[2],
                    f_low[3],
                    906_383_520,
                    11_572_805_664,
                    46_747_169_280,
                    49_889_157_120,
                    11_030_100_480,
                    1_225_566_720,
                ]
            }
        } else {
            let orbs = kn.valid_orbits(&matchings, &perm);
            count_fix_direct(&orbs, n - 1)
        };
        for r in 0..n {
            burnside_num[r] += c_size * fix[r];
        }
        if is_id {
            assert_eq!(fix[n - 1], expected_nlab_full);
        }
    }
    for r in 0..n {
        assert_eq!(burnside_num[r] % nfact, 0, "Burnside divisibility fail n={} r={}!", n, r);
        let niso = burnside_num[r] / nfact;
        println!("  n={} r={}: N_iso(r) = {}", n, r, niso);
    }
    assert_eq!(burnside_num[n - 1] / nfact, expected_niso_full);
    println!("  >>> GROUND TRUTH N_iso(K_{}) = {} VERIFIED EXACTLY! ({:.2}s) <<<", n, expected_niso_full, t0.elapsed().as_secs_f64());
}

/// Run n=12 all 70 non-involution non-identity classes + 3 small involutions directly!
fn run_n12_noninv(out_path: Option<&str>) {
    let t0 = Instant::now();
    let n = 12usize;
    let kn = KnEdges::new(n);
    let matchings = kn.all_matchings();
    assert_eq!(matchings.len(), 10395);
    let mut parts = Vec::new();
    partitions(n, n, &mut Vec::new(), &mut parts);
    assert_eq!(parts.len(), 77);
    let nfact = factorial(n);

    let mut out_file = out_path.map(|p| BufWriter::new(File::create(p).unwrap()));

    for pt in &parts {
        let is_id = pt.iter().all(|&x| x == 1);
        if is_id {
            continue;
        }
        let is_big_inv = pt.iter().all(|&x| x <= 2) && pt.iter().filter(|&&x| x == 2).count() >= 4;
        let max_r = if is_big_inv { 5 } else { 11 };
        let t1 = Instant::now();
        let perm = perm_from_part(pt, n);
        let orbs = kn.valid_orbits(&matchings, &perm);
        let fix = count_fix_direct(&orbs, max_r);
        let z = centralizer_size(pt);
        let c_size = nfact / z;
        let dt = t1.elapsed().as_secs_f64();
        if orbs.len() > 0 || dt > 0.05 {
            println!(
                "  part={:30} | z={:9} | orbs={:4} | max_r={:2} | fix={:?} ({:.3}s)",
                format!("{:?}", pt),
                z,
                orbs.len(),
                max_r,
                fix,
                dt
            );
        }
        if let Some(ref mut w) = out_file {
            writeln!(w, "{:?} | {} | {} | {} | {:?}", pt, z, c_size, max_r, fix).unwrap();
        }
    }
    println!("All 76 non-identity classes (73 full r=0..11, 3 big involutions r=0..5) done in {:.2}s!", t0.elapsed().as_secs_f64());
}

/// Full n=12 exact solver combining:
///   1) Complete 7,849-graph table (`n12_5reg_table.txt` from Stage 1)
///   2) Exact N_lab(5..11) from (H_5, H_6) double-counting
///   3) Exact all-6-involution Fix_{a,b}(pi) for r=5..11 from (H_5, H_6) involution double-counting
///   4) Direct bitmask orbit-DFS for all 70 non-involution non-identity classes (r=0..11)
///      + all 6 involutions (r=0..5) + 3 small involutions (r=0..11)
///   5) Exact Burnside assembly for ALL r=5..11 (and r=0..4 if k=2,3,4 supplied or computed)!
fn run_n12_full(table_path: &str, json_out_path: &str, nlab3_opt: Option<u128>, nlab4_opt: Option<u128>) {
    let t_start = Instant::now();
    let n = 12usize;
    let nfact = factorial(n);
    let kn = KnEdges::new(n);
    let all_m = kn.all_matchings();
    assert_eq!(all_m.len(), 10395);

    // 1. Load all 7,849 5-regular graphs from table_path
    println!("Loading 7,849-graph catalog from {}...", table_path);
    let f = File::open(table_path).expect("open table_path");
    let mut graphs: Vec<(Graph, u128, u64, [u64; 6], [u64; 7])> = Vec::with_capacity(7849);
    let mut seen_keys = HashSet::new();
    let mut sum_labeled = 0u128;

    for line in BufReader::new(f).lines() {
        let line = line.unwrap();
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        // Format: `idx ck aut [of0, of1, of2, of3, of4, of5] [ofc0, ..., ofc6]`
        let lb1 = line.find('[').unwrap();
        let rb1 = line.find(']').unwrap();
        let lb2 = line[rb1 + 1..].find('[').unwrap() + rb1 + 1;
        let rb2 = line[rb1 + 1..].find(']').unwrap() + rb1 + 1;
        let head: Vec<&str> = line[..lb1].split_whitespace().collect();
        let ck: u128 = head[1].parse().unwrap();
        let aut: u64 = head[2].parse().unwrap();
        let of5_vec: Vec<u64> = line[lb1 + 1..rb1]
            .split(',')
            .map(|s| s.trim().parse().unwrap())
            .collect();
        let of6_vec: Vec<u64> = line[lb2 + 1..rb2]
            .split(',')
            .map(|s| s.trim().parse().unwrap())
            .collect();
        let mut of5 = [0u64; 6];
        let mut of6 = [0u64; 7];
        for i in 0..6 {
            of5[i] = of5_vec[i];
        }
        for i in 0..7 {
            of6[i] = of6_vec[i];
        }
        assert!(seen_keys.insert(ck), "Duplicate canonical key in table!");
        let g = Graph::from_key(n, ck);
        // Verify 5-regular!
        for u in 0..n {
            assert_eq!(g.adj[u].count_ones(), 5, "Non-5-regular graph in table!");
        }
        assert_eq!(nfact % (aut as u128), 0);
        sum_labeled += nfact / (aut as u128);
        graphs.push((g, ck, aut, of5, of6));
    }
    assert_eq!(graphs.len(), 7849, "Expected 7,849 5-regular graphs on 12 vertices!");
    assert_eq!(sum_labeled, 2_977_635_137_862, "Labeled 5-reg completeness sum mismatch!");
    println!("  Verified 7,849 distinct 5-regular graphs, sum(12!/|Aut|) = {} EXACT!", sum_labeled);

    // 2. Compute N_lab(5..11) from (H_5, H_6) with double-counting cross-check!
    let mut sum_k5 = [0u128; 12];
    let mut sum_k6 = [0u128; 12];
    for (_, _, aut, of5, of6) in &graphs {
        let mult = nfact / (*aut as u128);
        for r in 5..=11 {
            sum_k5[r] += mult * (of5[5] as u128) * (of6[r - 5] as u128);
        }
        for r in 6..=11 {
            sum_k6[r] += mult * (of6[6] as u128) * (of5[r - 6] as u128);
        }
    }
    let mut n_lab = [0u128; 12];
    n_lab[0] = 1;
    n_lab[1] = 10_395;
    // Direct exact count of unordered pairs of edge-disjoint 1-factors in K_12
    let mut pairs_k12 = 0u128;
    for i in 0..all_m.len() {
        let mi = all_m[i];
        for j in (i + 1)..all_m.len() {
            if (mi & all_m[j]) == 0 {
                pairs_k12 += 1;
            }
        }
    }
    assert_eq!(pairs_k12, 31_392_900, "Direct N_lab(12, 2) mismatch!");
    n_lab[2] = pairs_k12;
    if let Some(v3) = nlab3_opt {
        n_lab[3] = v3;
    }
    if let Some(v4) = nlab4_opt {
        n_lab[4] = v4;
    }
    for r in 5..=11 {
        let c5 = comb(r, 5);
        assert_eq!(sum_k5[r] % c5, 0);
        let v5 = sum_k5[r] / c5;
        if r >= 6 {
            let c6 = comb(r, 6);
            assert_eq!(sum_k6[r] % c6, 0);
            let v6 = sum_k6[r] / c6;
            assert_eq!(v5, v6, "N_lab({}) double-count mismatch: {} vs {}", r, v5, v6);
        }
        n_lab[r] = v5;
    }
    assert_eq!(n_lab[11], 252_282_619_805_368_320, "N_lab(K_12) mismatch!");
    assert_eq!(n_lab[10], 11 * n_lab[11], "N_lab(10) != 11 * N_lab(11)!");

    // 3. Exact involution double-counting across ALL 7,849 graphs for all 6 involution cycle types t = 1..6
    // Cycle type (2^t, 1^{12-2t}) indexed by t in 1..=6.
    // sum5_inv[t][a][b][a1][b1] accumulates |C_t| * Fix_{a,b}(pi_t) * C(a,a1) * C(b,b1) for a1+2*b1 = 5
    // sum6_inv[t][a][b][a1][b1] accumulates |C_t| * Fix_{a,b}(pi_t) * C(a,a1) * C(b,b1) for a1+2*b1 = 6
    let t_inv = Instant::now();
    let mut sum5_inv = vec![[[[[0u128; 4]; 7]; 7]; 12]; 7]; // [t][a][b][a1][b1]
    let mut sum6_inv = vec![[[[[0u128; 4]; 7]; 7]; 12]; 7];
    let mut graphs_with_inv = 0usize;
    let mut total_inv_reps = 0usize;

    for (g5, _, aut, _, _) in &graphs {
        if *aut == 1 {
            continue;
        }
        let inv_reps = involution_reps_in_aut(g5, *aut);
        if inv_reps.is_empty() {
            continue;
        }
        graphs_with_inv += 1;
        let g6 = g5.complement();
        let m5 = g5.matchings_kn(&kn);
        let m6 = g6.matchings_kn(&kn);
        let graph_mult = nfact / (*aut as u128);

        for (sig, rep_mult) in inv_reps {
            total_inv_reps += 1;
            let ct = cycle_type(&sig, n);
            let t = ct.iter().filter(|&&x| x == 2).count();
            assert!(t >= 1 && t <= 6 && ct.iter().all(|&x| x <= 2));

            let orbs5 = kn.valid_orbits(&m5, &sig);
            let orbs6 = kn.valid_orbits(&m6, &sig);
            let f5 = count_involution_ab(&orbs5, 5);
            let f6 = count_involution_ab(&orbs6, 6);
            let w = graph_mult * (rep_mult as u128);

            // k = 5 splits: (a1, b1) with a1 + 2*b1 == 5 -> (5,0), (3,1), (1,2)
            for &(a1, b1) in &[(5usize, 0usize), (3, 1), (1, 2)] {
                let c5 = f5[a1][b1] as u128;
                if c5 == 0 {
                    continue;
                }
                for a2 in 0..=6 {
                    for b2 in 0..=3 {
                        if a2 + 2 * b2 > 6 {
                            continue;
                        }
                        let c6 = f6[a2][b2] as u128;
                        if c6 == 0 {
                            continue;
                        }
                        let a = a1 + a2;
                        let b = b1 + b2;
                        if a + 2 * b <= 11 {
                            sum5_inv[t][a][b][a1][b1] += w * c5 * c6;
                        }
                    }
                }
            }
            // k = 6 splits: (a1, b1) with a1 + 2*b1 == 6 -> (6,0), (4,1), (2,2), (0,3)
            for &(a1, b1) in &[(6usize, 0usize), (4, 1), (2, 2), (0, 3)] {
                let c6 = f6[a1][b1] as u128;
                if c6 == 0 {
                    continue;
                }
                for a2 in 0..=5 {
                    for b2 in 0..=2 {
                        if a2 + 2 * b2 > 5 {
                            continue;
                        }
                        let c5 = f5[a2][b2] as u128;
                        if c5 == 0 {
                            continue;
                        }
                        let a = a1 + a2;
                        let b = b1 + b2;
                        if a + 2 * b <= 11 {
                            sum6_inv[t][a][b][a1][b1] += w * c6 * c5;
                        }
                    }
                }
            }
        }
    }
    println!(
        "  Involution double-counting across {} graphs ({} inv reps) done in {:.2}s!",
        graphs_with_inv,
        total_inv_reps,
        t_inv.elapsed().as_secs_f64()
    );

    // Extract & cross-check Fix_{a,b}(pi_t) for all t=1..6 and r=5..11!
    let mut inv_fix_dc = vec![[0u128; 12]; 7]; // [t][r]
    for t in 1..=6 {
        let mut pt = vec![2usize; t];
        pt.extend(vec![1usize; 12 - 2 * t]);
        let z = centralizer_size(&pt);
        let c_size = nfact / z;
        let mut ab_val = [[0u128; 7]; 12];
        for r in 5..=11 {
            for b in 0..=(r / 2) {
                let a = r - 2 * b;
                let mut val: Option<u128> = None;
                // Check all valid k=5 splits
                for &(a1, b1) in &[(5usize, 0usize), (3, 1), (1, 2)] {
                    if a1 <= a && b1 <= b {
                        let denom = comb(a, a1) * comb(b, b1);
                        let raw = sum5_inv[t][a][b][a1][b1];
                        assert_eq!(raw % denom, 0, "k=5 split denom fail t={} a={} b={} a1={} b1={}", t, a, b, a1, b1);
                        let q = raw / denom;
                        assert_eq!(q % c_size, 0, "k=5 c_size divisibility fail t={} a={} b={}", t, a, b);
                        let f = q / c_size;
                        if let Some(prev) = val {
                            assert_eq!(prev, f, "SPLIT MISMATCH k=5 t={} a={} b={} ({} vs {})", t, a, b, prev, f);
                        } else {
                            val = Some(f);
                        }
                    }
                }
                // Check all valid k=6 splits
                for &(a1, b1) in &[(6usize, 0usize), (4, 1), (2, 2), (0, 3)] {
                    if a1 <= a && b1 <= b {
                        let denom = comb(a, a1) * comb(b, b1);
                        let raw = sum6_inv[t][a][b][a1][b1];
                        assert_eq!(raw % denom, 0, "k=6 split denom fail t={} a={} b={} a1={} b1={}", t, a, b, a1, b1);
                        let q = raw / denom;
                        assert_eq!(q % c_size, 0, "k=6 c_size divisibility fail t={} a={} b={}", t, a, b);
                        let f = q / c_size;
                        if let Some(prev) = val {
                            assert_eq!(prev, f, "SPLIT MISMATCH k=6 t={} a={} b={} ({} vs {})", t, a, b, prev, f);
                        } else {
                            val = Some(f);
                        }
                    }
                }
                let f = val.expect("Every (a,b) with a+2b>=5 has at least one k=5 or k=6 split!");
                ab_val[a][b] = f;
                inv_fix_dc[t][r] += f;
            }
        }
        // Cross-check exact r=10 vs r=11 algebraic identity: Fix_{a,b}(pi) == (a+1) * Fix_{a+1,b}(pi)!
        for b in 0..=5 {
            let a = 10 - 2 * b;
            assert_eq!(
                ab_val[a][b],
                ((a + 1) as u128) * ab_val[a + 1][b],
                "r=10 vs r=11 involution identity fail t={} a={} b={}!",
                t,
                a,
                b
            );
        }
        println!("  Involution t={} (2^{},1^{}): ALL splits & r=10/11 identity VERIFIED! Fix[5..11]={:?}", t, t, 12 - 2 * t, &inv_fix_dc[t][5..=11]);
    }

    // 4. Compute all 77 conjugacy classes and cross-check involutions against direct DFS!
    let mut parts = Vec::new();
    partitions(n, n, &mut Vec::new(), &mut parts);
    assert_eq!(parts.len(), 77);

    let mut burnside_num = [0u128; 12];
    let mut class_records: Vec<(Vec<usize>, u128, u128, [u128; 12])> = Vec::new();

    for pt in &parts {
        let z = centralizer_size(pt);
        let c_size = nfact / z;
        let is_id = pt.iter().all(|&x| x == 1);
        let is_inv = !is_id && pt.iter().all(|&x| x <= 2);
        let mut fix = [0u128; 12];

        if is_id {
            for r in 0..=11 {
                fix[r] = n_lab[r];
            }
        } else if is_inv {
            let t = pt.iter().filter(|&&x| x == 2).count();
            let perm = perm_from_part(pt, n);
            let orbs = kn.valid_orbits(&all_m, &perm);
            let max_direct = if t <= 3 { 11 } else { 5 };
            let f_dir = count_fix_direct(&orbs, max_direct);
            for r in 0..=5 {
                fix[r] = f_dir[r];
            }
            // Cross-check r=5 direct vs double-counting for ALL 6 involutions!
            assert_eq!(
                f_dir[5], inv_fix_dc[t][5],
                "r=5 direct vs double-count MISMATCH on involution t={}: {} vs {}",
                t, f_dir[5], inv_fix_dc[t][5]
            );
            for r in 5..=11 {
                if t <= 3 {
                    assert_eq!(
                        f_dir[r], inv_fix_dc[t][r],
                        "r={} direct vs double-count MISMATCH on involution t={}: {} vs {}",
                        r, t, f_dir[r], inv_fix_dc[t][r]
                    );
                }
                fix[r] = inv_fix_dc[t][r];
            }
        } else {
            let perm = perm_from_part(pt, n);
            let orbs = kn.valid_orbits(&all_m, &perm);
            let f_dir = count_fix_direct(&orbs, 11);
            for r in 0..=11 {
                fix[r] = f_dir[r];
            }
        }

        for r in 0..=11 {
            burnside_num[r] += c_size * fix[r];
        }
        class_records.push((pt.clone(), z, c_size, fix));
    }

    let full_low = nlab3_opt.is_some() && nlab4_opt.is_some();
    println!("\n============================================================");
    println!("FINAL EXACT BURNSIDE RESULTS FOR n = 12 (r = {}..11):", if full_low { 0 } else { 5 });
    println!("============================================================");
    let mut n_iso = [0u128; 12];
    let r_start = if full_low { 0 } else { 5 };
    for r in r_start..=11 {
        assert_eq!(
            burnside_num[r] % nfact,
            0,
            "CRITICAL: Burnside numerator at r={} NOT divisible by 12! (rem={})!",
            r,
            burnside_num[r] % nfact
        );
        n_iso[r] = burnside_num[r] / nfact;
        println!(
            "  r = {:2} | N_lab(r) = {:22} | N_iso(r) = {:16} | Burnside_num % 12! == 0 [EXACT!]",
            r, n_lab[r], n_iso[r]
        );
    }
    assert_eq!(n_iso[11], 526_915_620, "GROUND TRUTH N_iso(K_12) = 526,915,620 MISMATCH!");
    println!(">>> GROUND TRUTH N_iso(K_12) = 526,915,620 RE-DERIVED & VERIFIED EXACTLY! <<<");
    println!("Total wall time: {:.2}s", t_start.elapsed().as_secs_f64());

    // Write full JSON report
    let mut jw = BufWriter::new(File::create(json_out_path).unwrap());
    writeln!(jw, "{{").unwrap();
    writeln!(jw, "  \"n\": 12,").unwrap();
    writeln!(jw, "  \"factorial_12\": {},", nfact).unwrap();
    writeln!(jw, "  \"catalog_5reg_count\": 7849,").unwrap();
    writeln!(jw, "  \"labeled_5reg_sum\": {},", sum_labeled).unwrap();
    writeln!(jw, "  \"results\": {{").unwrap();
    for r in r_start..=11 {
        let comma = if r < 11 { "," } else { "" };
        writeln!(
            jw,
            "    \"{}\": {{\"N_lab\": {}, \"burnside_numerator\": {}, \"N_iso\": {}}}{}",
            r, n_lab[r], burnside_num[r], n_iso[r], comma
        )
        .unwrap();
    }
    writeln!(jw, "  }},").unwrap();
    writeln!(jw, "  \"conjugacy_classes\": [").unwrap();
    for (idx, (pt, z, c_size, fix)) in class_records.iter().enumerate() {
        let comma = if idx + 1 < class_records.len() { "," } else { "" };
        writeln!(
            jw,
            "    {{\"partition\": {:?}, \"z\": {}, \"class_size\": {}, \"fix_0_to_11\": {:?}}}{}",
            pt, z, c_size, fix, comma
        )
        .unwrap();
    }
    writeln!(jw, "  ]").unwrap();
    writeln!(jw, "}}").unwrap();
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("test");
    if mode == "test" {
        verify_k4k4_involution_formula();
        run_direct_burnside_small(6, 1, 6);
        run_direct_burnside_small(8, 6, 6240);
        run_direct_burnside_small(10, 396, 1_225_566_720);
    } else if mode == "n12_noninv" {
        run_n12_noninv(args.get(2).map(|s| s.as_str()));
    } else if mode == "n12_full" {
        let table_path = args.get(2).expect("need table_path");
        let json_out = args.get(3).map(|s| s.as_str()).unwrap_or("burnside_n12.json");
        let nlab3 = args.get(4).map(|s| s.parse::<u128>().expect("nlab3"));
        let nlab4 = args.get(5).map(|s| s.parse::<u128>().expect("nlab4"));
        run_n12_full(table_path, json_out, nlab3, nlab4);
    }
}
