// Exact 3-connected planar graph generator (Tutte planar splits + face chords)
// with Whitney O(m^2) canonicalization and exact metric dimension solver for G and G'
// across all facial cycles (arbitrary outer face, longest face, unique longest face).
//
// Usage:
//   ./solver census <max_n>
//   ./solver families
//
// Single-process, zero external dependencies, deterministic.

use std::collections::{HashSet, VecDeque};
use std::env;
use std::time::Instant;

#[derive(Clone, Debug)]
struct PlanarGraph {
    n: usize,
    // For each vertex v, adj[v] holds neighbors in CCW cyclic order.
    adj: Vec<Vec<usize>>,
}

impl PlanarGraph {
    fn k4() -> Self {
        // Check orientation: every face must be a triangle (4 faces, 6 edges, 4 verts).
        // 0: [1, 2, 3], 1: [0, 3, 2], 2: [0, 1, 3], 3: [0, 2, 1]
        // Face trace (u -> v, next is prev neighbor of u in v's list, i.e. pos(u)-1 mod deg(v)):
        // 0->1 -> 2 -> 0 (len 3)
        // 1->0 -> 3 -> 1 (len 3)
        // 0->2 -> 3 -> 0 (len 3)
        // 1->3 -> 2 -> 1 (len 3)
        PlanarGraph {
            n: 4,
            adj: vec![
                vec![1, 2, 3],
                vec![0, 3, 2],
                vec![0, 1, 3],
                vec![0, 2, 1],
            ],
        }
    }

    fn num_edges(&self) -> usize {
        self.adj.iter().map(|a| a.len()).sum::<usize>() / 2
    }

    fn has_edge(&self, u: usize, v: usize) -> bool {
        self.adj[u].contains(&v)
    }

    fn pos(&self, v: usize, u: usize) -> usize {
        self.adj[v].iter().position(|&x| x == u).expect("edge missing")
    }

    /// Return all facial cycles in CCW order (using next(u->v) = v -> adj[v][pos(v,u)-1]).
    fn faces(&self) -> Vec<Vec<usize>> {
        let mut seen: HashSet<(usize, usize)> = HashSet::new();
        let mut faces = Vec::new();
        for u in 0..self.n {
            for &v in &self.adj[u] {
                if seen.contains(&(u, v)) {
                    continue;
                }
                let mut face = Vec::new();
                let (mut cu, mut cv) = (u, v);
                loop {
                    seen.insert((cu, cv));
                    face.push(cu);
                    let p = self.pos(cv, cu);
                    let d = self.adj[cv].len();
                    let nw = self.adj[cv][(p + d - 1) % d];
                    cu = cv;
                    cv = nw;
                    if cu == u && cv == v {
                        break;
                    }
                }
                faces.push(face);
            }
        }
        faces
    }

    fn is_planar_euler(&self) -> bool {
        let e = self.num_edges();
        let f = self.faces().len();
        self.n + f == e + 2
    }

    fn is_connected_without(&self, ban1: usize, ban2: usize) -> bool {
        let mut start = 0;
        while start == ban1 || start == ban2 {
            start += 1;
        }
        let mut vis = vec![false; self.n];
        let mut q = VecDeque::new();
        vis[start] = true;
        q.push_back(start);
        let mut cnt = 1;
        while let Some(u) = q.pop_front() {
            for &v in &self.adj[u] {
                if v != ban1 && v != ban2 && !vis[v] {
                    vis[v] = true;
                    cnt += 1;
                    q.push_back(v);
                }
            }
        }
        let target = if ban1 == ban2 { self.n - 1 } else { self.n - 2 };
        cnt == target
    }

    fn is_3_connected(&self) -> bool {
        if self.n < 4 {
            return false;
        }
        for a in &self.adj {
            if a.len() < 3 {
                return false;
            }
        }
        for u in 0..self.n {
            for v in (u + 1)..self.n {
                if !self.is_connected_without(u, v) {
                    return false;
                }
            }
        }
        true
    }

    /// Whitney canonical code: lexicographically smallest BFS encoding over all 4m oriented darts.
    fn canonical(&self) -> Vec<u16> {
        let mut best: Option<Vec<u16>> = None;
        let mut label = vec![u16::MAX; self.n];
        let mut order = Vec::with_capacity(self.n);
        let mut code = Vec::with_capacity(self.n + 2 * self.num_edges() + 2);
        for rev in [false, true] {
            for u0 in 0..self.n {
                let d0 = self.adj[u0].len();
                for i0 in 0..d0 {
                    label.fill(u16::MAX);
                    order.clear();
                    code.clear();
                    let v0 = self.adj[u0][i0];
                    label[u0] = 0;
                    order.push((u0, v0));
                    let mut head = 0;
                    while head < order.len() {
                        let (u, start_nb) = order[head];
                        head += 1;
                        let du = self.adj[u].len();
                        let sp = self.pos(u, start_nb);
                        code.push(du as u16);
                        for k in 0..du {
                            let idx = if !rev {
                                (sp + k) % du
                            } else {
                                (sp + du - k) % du
                            };
                            let w = self.adj[u][idx];
                            if label[w] == u16::MAX {
                                label[w] = order.len() as u16;
                                order.push((w, u));
                            }
                            code.push(label[w]);
                        }
                    }
                    if let Some(ref b) = best {
                        if code < *b {
                            best = Some(code.clone());
                        }
                    } else {
                        best = Some(code.clone());
                    }
                }
            }
        }
        best.unwrap()
    }

    /// Generate all 3-connected planar children obtained by adding a face chord (same n, m+1).
    fn children_add_edge(&self) -> Vec<PlanarGraph> {
        let mut out = Vec::new();
        let faces = self.faces();
        for f in &faces {
            let fl = f.len();
            if fl < 4 {
                continue;
            }
            for i in 0..fl {
                for j in (i + 2)..fl {
                    if i == 0 && j == fl - 1 {
                        continue;
                    }
                    let u = f[i];
                    let v = f[j];
                    if u == v || self.has_edge(u, v) {
                        continue;
                    }
                    // Insert v in u's adj right after f[(i+1)%fl]? Let's be exact about face orientation.
                    // In face f = [f0, f1, ..., f_{fl-1}], directed edge f[i-1] -> f[i] goes to f[i+1].
                    // That means in adj[f[i]], prev neighbor of f[i-1] is f[i+1], i.e. order is ..., f[i+1], f[i-1], ...
                    // So the interior of face f at vertex f[i] lies BETWEEN f[i+1] and f[i-1] (CCW from f[i+1] to f[i-1]).
                    // Inserting v right after f[i+1] (i.e. at pos(f[i], f[i-1])) places edge (u, v) strictly inside f!
                    let mut g = self.clone();
                    let pu = g.pos(u, f[(i + fl - 1) % fl]);
                    let pv = g.pos(v, f[(j + fl - 1) % fl]);
                    g.adj[u].insert(pu, v);
                    g.adj[v].insert(pv, u);
                    // Wait: verify Euler formula (quick sanity check)
                    debug_assert!(g.is_planar_euler());
                    out.push(g);
                }
            }
        }
        out
    }

    /// Generate all 3-connected planar children obtained by Tutte planar vertex split (n+1).
    /// Partition cyclic neighbors of z (deg d >= 3) into two contiguous arcs A (for z) and B (for w = n),
    /// allowing 0 or 1 shared seam vertex at each of the two seams, with |A| >= 2 and |B| >= 2.
    fn children_split_vertex(&self) -> Vec<PlanarGraph> {
        let mut out = Vec::new();
        let w = self.n;
        for z in 0..self.n {
            let d = self.adj[z].len();
            let nb = &self.adj[z];
            // Arc B (assigned to new vertex w) starts at cyclic index s and has length len_b in 2..=d.
            // Seam vertices nb[s] and nb[(s+len_b-1)%d] may optionally be shared with A (kept on z too).
            // Arc A consists of the remaining vertices plus whichever seam vertices are shared.
            // To avoid duplicates, also canonicalize at caller.
            for s in 0..d {
                for len_b in 2..=d {
                    let rem = d - len_b;
                    for share_start in [false, true] {
                        for share_end in [false, true] {
                            // If len_b == d, sharing only makes sense if both share_start and share_end?
                            // Actually if rem == 0, A consists solely of the shared seam vertices:
                            // need share_start && share_end (which gives |A| = 2: stacking in a triangle!).
                            if rem == 0 && !(share_start && share_end) {
                                continue;
                            }
                            let len_a = rem + (share_start as usize) + (share_end as usize);
                            if len_a < 2 {
                                continue;
                            }
                            // Wait: check if len_b == 2 && share_start && share_end && rem >= 1 (stacking w in triangle).
                            // Avoid double-counting symmetric choices when rem == 0 (any adjacent pair works).
                            // Construct cyclic lists of z and w!
                            // CCW around z: ... , nb[s-1], [nb[s]], [nb[s+1], ..., nb[s+len_b-2]], [nb[s+len_b-1]], nb[s+len_b], ...
                            // Replace the middle (arc B) with w.
                            // So around z (CCW): nb[s+len_b-1 if share_end], nb[s+len_b], ..., nb[s-1], nb[s if share_start], w
                            // And around w (CCW): z, nb[s], nb[s+1], ..., nb[s+len_b-1]
                            // Wait: check the orientation of shared seam vertices!
                            // At seam vertex t_start = nb[s]:
                            // Originally around t_start: ..., prev, z, next, ...
                            // With z on the side of nb[s-1] and w on the side of nb[s+1]:
                            // Trace face: t_start -> z goes to prev neighbor of t_start in z = nb[s-1].
                            // Trace face: z -> w goes to prev neighbor of z in w = nb[s+len_b-1].
                            // Trace face: w -> z goes to prev neighbor of w in z = nb[s] (if share_start) or nb[s-1].
                            // Let's trace the triangle (z, w, t_start) when share_start = true:
                            // z -> w: in w, prev of z is nb[s+len_b-1] (that's the END seam!).
                            // w -> z: in z, prev of w is t_start = nb[s]!
                            // z -> t_start: in t_start, we want prev of z to be w! So in t_start, order is ..., w, z, ...
                            // t_start -> w: in w, prev of t_start is z! (since w = [z, t_start, nb[s+1], ...])
                            // YES! That closes triangle z -> w -> t_start -> z!
                            // Now trace the triangle (z, w, t_end) when share_end = true (t_end = nb[s+len_b-1]):
                            // z -> w: in w, prev of z is t_end!
                            // w -> t_end: in t_end, we want prev of w to be z! So in t_end, order is ..., z, w, ...
                            // t_end -> z: in z, prev of t_end is w! (in z = [w, t_start?, ..., t_end], prev of t_end is ... wait!
                            // z = [..., t_end, nb[s+len_b], ..., nb[s-1], t_start?, w], so next of t_end is nb[s+len_b], prev of w is t_start?,
                            // and prev of t_end is w!
                            // Wait: check z = [w, t_start, nb[s+len_b], ..., nb[s-1], t_end] vs [w, t_end, nb[s+len_b], ..., nb[s-1], t_start]!
                            // We want:
                            //   prev_z(w) = t_start  => z has [..., t_start, w, ...]
                            //   next_z(w) = t_end    => z has [..., w, t_end, ...]
                            // So z CCW = [w, t_end (if share_end), nb[s+len_b], ..., nb[s-1], t_start (if share_start)]!
                            // Verify: w -> z -> prev_z(w) = last elem = t_start!
                            // Verify: t_end -> z -> prev_z(t_end) = w!
                            // Verify: z -> w -> prev_w(z) = last elem of w = t_end!
                            // Verify: t_start -> w -> prev_w(t_start) = z!
                            // Verify around t_start: ..., w, z, ... (insert w BEFORE z in adj[t_start]).
                            // Verify around t_end: ..., z, w, ... (insert w AFTER z in adj[t_end]).
                            // Verify strict interior nb[s+k] for 1..len_b-1: replace z with w.
                            let mut g = self.clone();
                            g.n += 1;
                            g.adj.push(Vec::with_capacity(len_b + 1));

                            let mut w_adj = Vec::with_capacity(len_b + 1);
                            w_adj.push(z);
                            for k in 0..len_b {
                                w_adj.push(nb[(s + k) % d]);
                            }
                            g.adj[w] = w_adj;

                            let mut z_adj = Vec::with_capacity(len_a + 1);
                            z_adj.push(w);
                            if share_end {
                                z_adj.push(nb[(s + len_b - 1) % d]);
                            }
                            for k in 0..rem {
                                z_adj.push(nb[(s + len_b + k) % d]);
                            }
                            if share_start {
                                z_adj.push(nb[s]);
                            }
                            g.adj[z] = z_adj;

                            // Update neighbors in B
                            for k in 0..len_b {
                                let u = nb[(s + k) % d];
                                let pu = g.pos(u, z);
                                if k == 0 && share_start {
                                    g.adj[u].insert(pu, w);
                                } else if k == len_b - 1 && share_end {
                                    g.adj[u].insert(pu + 1, w);
                                } else {
                                    g.adj[u][pu] = w;
                                }
                            }
                            debug_assert!(g.is_planar_euler());
                            if g.is_3_connected() {
                                out.push(g);
                            }
                        }
                    }
                }
            }
        }
        out
    }

    fn all_pairs_dist(&self) -> Vec<Vec<u8>> {
        let n = self.n;
        let mut d = vec![vec![u8::MAX; n]; n];
        let mut q = VecDeque::with_capacity(n);
        for s in 0..n {
            d[s][s] = 0;
            q.clear();
            q.push_back(s);
            while let Some(u) = q.pop_front() {
                let du = d[s][u];
                for &v in &self.adj[u] {
                    if d[s][v] == u8::MAX {
                        d[s][v] = du + 1;
                        q.push_back(v);
                    }
                }
            }
        }
        d
    }

    /// Build G' by attaching one pendant edge to each vertex of face `face`.
    fn with_pendants(&self, face: &[usize]) -> (Vec<Vec<usize>>, Vec<Vec<u8>>) {
        let n = self.n;
        let k = face.len();
        let mut adj = vec![Vec::new(); n + k];
        for u in 0..n {
            adj[u] = self.adj[u].clone();
        }
        for (i, &u) in face.iter().enumerate() {
            let p = n + i;
            adj[u].push(p);
            adj[p].push(u);
        }
        let m = n + k;
        let mut d = vec![vec![u8::MAX; m]; m];
        let mut q = VecDeque::with_capacity(m);
        for s in 0..m {
            d[s][s] = 0;
            q.clear();
            q.push_back(s);
            while let Some(u) = q.pop_front() {
                let du = d[s][u];
                for &v in &adj[u] {
                    if d[s][v] == u8::MAX {
                        d[s][v] = du + 1;
                        q.push_back(v);
                    }
                }
            }
        }
        (adj, d)
    }
}

/// Fast exact metric dimension via bitmask pair-cover with iterative deepening and
/// exact pendant-dominance optimization (for G' we only need to check subsets W_0 <= V(G)
/// resolving V(G) AND avoiding d_W(v) = d_W(u) + 1 for all u in S \ W, v in V(G)).
/// Here we provide BOTH the general exact solver (for any distance matrix) and verify they agree.
fn exact_metric_dim_general(dist: &[Vec<u8>]) -> (usize, Vec<usize>) {
    let n = dist.len();
    assert!(n <= 64);
    let mut pairs = Vec::with_capacity(n * (n - 1) / 2);
    for a in 0..n {
        for b in (a + 1)..n {
            pairs.push((a, b));
        }
    }
    let np = pairs.len();
    let words = (np + 63) / 64;
    let mut cov = vec![vec![0u64; words]; n];
    for (pi, &(a, b)) in pairs.iter().enumerate() {
        let w = pi / 64;
        let bit = 1u64 << (pi % 64);
        for v in 0..n {
            if dist[v][a] != dist[v][b] {
                cov[v][w] |= bit;
            }
        }
    }
    let full_mask_last = if np % 64 == 0 {
        u64::MAX
    } else {
        (1u64 << (np % 64)) - 1
    };
    let mut uncovered = vec![u64::MAX; words];
    uncovered[words - 1] = full_mask_last;

    let mut chosen = Vec::new();
    let init_avail: u64 = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };

    fn dfs(
        k_left: usize,
        mut avail: u64,
        n: usize,
        cov: &[Vec<u64>],
        unc: &[u64],
        chosen: &mut Vec<usize>,
    ) -> bool {
        if unc.iter().all(|&x| x == 0) {
            return true;
        }
        if k_left == 0 || (avail.count_ones() as usize) < k_left {
            return false;
        }
        if k_left == 1 {
            let mut m = avail;
            while m != 0 {
                let v = m.trailing_zeros() as usize;
                m &= m - 1;
                if unc.iter().zip(&cov[v]).all(|(&u, &c)| (u & !c) == 0) {
                    chosen.push(v);
                    return true;
                }
            }
            return false;
        }
        let mut best_wb = (0, 0);
        let mut best_cnt = usize::MAX;
        for w in 0..unc.len() {
            let mut um = unc[w];
            while um != 0 {
                let b = um.trailing_zeros() as usize;
                um &= um - 1;
                let mut cnt = 0;
                let mut am = avail;
                while am != 0 {
                    let v = am.trailing_zeros() as usize;
                    am &= am - 1;
                    cnt += ((cov[v][w] >> b) & 1) as usize;
                }
                if cnt == 0 {
                    return false;
                }
                if cnt < best_cnt {
                    best_cnt = cnt;
                    best_wb = (w, b);
                    if cnt == 1 {
                        break;
                    }
                }
            }
            if best_cnt == 1 {
                break;
            }
        }
        let (bw, bb) = best_wb;
        let mut next_unc = vec![0u64; unc.len()];
        let mut cands = 0u64;
        let mut am = avail;
        while am != 0 {
            let v = am.trailing_zeros() as usize;
            am &= am - 1;
            if ((cov[v][bw] >> bb) & 1) != 0 {
                cands |= 1u64 << v;
            }
        }
        let _ = n;
        while cands != 0 {
            let v = cands.trailing_zeros() as usize;
            cands &= cands - 1;
            avail &= !(1u64 << v);
            for w in 0..unc.len() {
                next_unc[w] = unc[w] & !cov[v][w];
            }
            chosen.push(v);
            if dfs(k_left - 1, avail, n, cov, &next_unc, chosen) {
                return true;
            }
            chosen.pop();
        }
        false
    }

    for k in 1..=n {
        chosen.clear();
        if dfs(k, init_avail, n, &cov, &uncovered, &mut chosen) {
            return (k, chosen);
        }
    }
    unreachable!()
}

/// Fast exact solver for dim(G') using the Pendant Dominance Lemma:
/// W_0 subset V(G) achieves resolving set for G' iff W_0 resolves G AND
/// for all u in face \ W_0 and all v in V(G), exists w in W_0 with dist[w][v] != dist[w][u] + 1.
fn exact_metric_dim_pendant_fast(dist_g: &[Vec<u8>], face: &[usize]) -> (usize, Vec<usize>) {
    let n = dist_g.len();
    assert!(n <= 64);
    let mut constr_cov: Vec<Vec<u64>> = vec![Vec::new(); n];
    let mut num_c = 0usize;
    let mut add_constraint = |fn_ok: &dyn Fn(usize) -> bool| {
        let w = num_c / 64;
        let b = num_c % 64;
        if b == 0 {
            for v in 0..n {
                constr_cov[v].push(0);
            }
        }
        let bit = 1u64 << b;
        for v in 0..n {
            if fn_ok(v) {
                constr_cov[v][w] |= bit;
            }
        }
        num_c += 1;
    };

    for a in 0..n {
        for b in (a + 1)..n {
            add_constraint(&|w| dist_g[w][a] != dist_g[w][b]);
        }
    }
    for &u in face {
        for v in 0..n {
            if v == u {
                continue;
            }
            add_constraint(&|w| w == u || dist_g[w][v] != dist_g[w][u] + 1);
        }
    }

    let words = (num_c + 63) / 64;
    let full_mask_last = if num_c % 64 == 0 {
        u64::MAX
    } else {
        (1u64 << (num_c % 64)) - 1
    };
    let mut unc = vec![u64::MAX; words];
    unc[words - 1] = full_mask_last;
    let init_avail: u64 = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };

    fn dfs(
        k_left: usize,
        mut avail: u64,
        cov: &[Vec<u64>],
        unc: &[u64],
        chosen: &mut Vec<usize>,
    ) -> bool {
        if unc.iter().all(|&x| x == 0) {
            return true;
        }
        if k_left == 0 || (avail.count_ones() as usize) < k_left {
            return false;
        }
        if k_left == 1 {
            let mut m = avail;
            while m != 0 {
                let v = m.trailing_zeros() as usize;
                m &= m - 1;
                if unc.iter().zip(&cov[v]).all(|(&u, &c)| (u & !c) == 0) {
                    chosen.push(v);
                    return true;
                }
            }
            return false;
        }
        let mut best_wb = (0, 0);
        let mut best_cnt = usize::MAX;
        for w in 0..unc.len() {
            let mut um = unc[w];
            while um != 0 {
                let b = um.trailing_zeros() as usize;
                um &= um - 1;
                let mut cnt = 0;
                let mut am = avail;
                while am != 0 {
                    let v = am.trailing_zeros() as usize;
                    am &= am - 1;
                    cnt += ((cov[v][w] >> b) & 1) as usize;
                }
                if cnt == 0 {
                    return false;
                }
                if cnt < best_cnt {
                    best_cnt = cnt;
                    best_wb = (w, b);
                    if cnt == 1 {
                        break;
                    }
                }
            }
            if best_cnt == 1 {
                break;
            }
        }
        let (bw, bb) = best_wb;
        let mut next_unc = vec![0u64; unc.len()];
        let mut cands = 0u64;
        let mut am = avail;
        while am != 0 {
            let v = am.trailing_zeros() as usize;
            am &= am - 1;
            if ((cov[v][bw] >> bb) & 1) != 0 {
                cands |= 1u64 << v;
            }
        }
        while cands != 0 {
            let v = cands.trailing_zeros() as usize;
            cands &= cands - 1;
            avail &= !(1u64 << v);
            for w in 0..unc.len() {
                next_unc[w] = unc[w] & !cov[v][w];
            }
            chosen.push(v);
            if dfs(k_left - 1, avail, cov, &next_unc, chosen) {
                return true;
            }
            chosen.pop();
        }
        false
    }

    let mut chosen = Vec::new();
    for k in 2..=n {
        chosen.clear();
        if dfs(k, init_avail, &constr_cov, &unc, &mut chosen) {
            return (k, chosen);
        }
    }
    unreachable!()
}

fn generate_all(max_n: usize) -> Vec<Vec<PlanarGraph>> {
    // Store by n, deduplicated via Whitney canonical code
    let mut by_n: Vec<Vec<PlanarGraph>> = vec![Vec::new(); max_n + 1];
    let mut seen_by_n: Vec<HashSet<Vec<u16>>> = vec![HashSet::new(); max_n + 1];

    let k4 = PlanarGraph::k4();
    seen_by_n[4].insert(k4.canonical());
    by_n[4].push(k4);

    // Process by increasing n; within each n, BFS over add_edge (increasing m).
    for n in 4..=max_n {
        let mut idx = 0;
        while idx < by_n[n].len() {
            let g = by_n[n][idx].clone();
            idx += 1;
            // Same-n children (add chord)
            for c in g.children_add_edge() {
                let code = c.canonical();
                if seen_by_n[n].insert(code) {
                    by_n[n].push(c);
                }
            }
            // (n+1) children (split vertex)
            if n < max_n {
                for c in g.children_split_vertex() {
                    let code = c.canonical();
                    if seen_by_n[n + 1].insert(code) {
                        by_n[n + 1].push(c);
                    }
                }
            }
        }
    }
    by_n
}

fn wheel(k: usize) -> PlanarGraph {
    // Hub 0, rim 1..=k
    let mut adj = vec![Vec::new(); k + 1];
    for i in 1..=k {
        adj[0].push(i);
        let next = if i == k { 1 } else { i + 1 };
        let prev = if i == 1 { k } else { i - 1 };
        adj[i] = vec![0, prev, next];
    }
    let g = PlanarGraph { n: k + 1, adj };
    assert!(g.is_planar_euler());
    g
}

fn prism(k: usize) -> PlanarGraph {
    // Inner 0..k, outer k..2k
    let mut adj = vec![Vec::new(); 2 * k];
    for i in 0..k {
        let next = (i + 1) % k;
        let prev = (i + k - 1) % k;
        adj[i] = vec![prev, next, k + i];
        adj[k + i] = vec![i, k + next, k + prev];
    }
    let g = PlanarGraph { n: 2 * k, adj };
    assert!(g.is_planar_euler());
    g
}

fn antiprism(k: usize) -> PlanarGraph {
    // Inner 0..k, outer k..2k; outer i connects to inner i and (i+1)%k
    // Check face trace next(u->v) = prev_in(adj[v], u):
    // inner i: neighbors CCW [prev, next, k+i, k+prev]
    // outer k+i: neighbors CCW [k+next, k+prev, i, (i+1)%k]
    // Trace inner i -> (i+1): prev in (i+1) of i is k+i -> wait: we want inner cycle 0->1->2...
    // Check adj[i] = [k+i, next, prev, k+prev]?:
    // Let's list faces:
    //   inner: 0 -> 1 -> 2 -> ... -> k-1 -> 0  => prev(1, 0) = 2 (next of 1)
    //   tri A_i: i -> k+i -> i+1 -> i  => prev(i+1, k+i) = i, prev(k+i, i) = i+1, prev(i, i+1) = k+i
    //   tri B_i: k+i -> k+i+1 -> i+1 -> k+i => prev(k+i+1, k+i) = i+1, prev(i+1, k+i+1) = k+i, prev(k+i, i+1) = k+i+1
    //   outer: k+i -> k+i-1 -> ... -> k+i => prev(k+i, k+i+1) = k+i-1
    // Combining around i: prev(k+i) = i+1, prev(i+1) = k+i+1? No:
    //   from inner: prev(i-1) = i+1
    //   from A_i: prev(i+1) = k+i
    //   from B_{i-1}: prev(k+i) = k+i-1
    //   from A_{i-1}: prev(k+i-1) = i-1
    // So CCW order around i is [i-1, k+i-1, k+i, i+1]! (check prev going left: prev(i+1)=k+i, prev(k+i)=k+i-1, prev(k+i-1)=i-1, prev(i-1)=i+1!)
    // Combining around k+i:
    //   from A_i: prev(i) = i+1
    //   from B_i: prev(i+1) = k+i+1
    //   from outer: prev(k+i+1) = k+i-1
    //   from B_{i-1}: prev(k+i-1) = i
    // So CCW order around k+i is [i, k+i-1, k+i+1, i+1]!
    // Check edge (k+i, i+1): outer has k+i+1 -> k+i -> i+1 -> k+i+1 (no, A_i has i -> k+i -> i+1 -> i).
    let mut adj = vec![Vec::new(); 2 * k];
    for i in 0..k {
        let next = (i + 1) % k;
        let prev = (i + k - 1) % k;
        adj[i] = vec![prev, k + prev, k + i, next];
        adj[k + i] = vec![i, k + prev, k + next, next];
    }
    let g = PlanarGraph { n: 2 * k, adj };
    assert!(g.is_planar_euler());
    g
}

fn dual_graph(g: &PlanarGraph) -> PlanarGraph {
    let faces = g.faces();
    let f = faces.len();
    // Map directed edge (u, v) to face index on its left (the face containing directed edge u->v).
    use std::collections::HashMap;
    let mut edge_face: HashMap<(usize, usize), usize> = HashMap::new();
    for (fi, face) in faces.iter().enumerate() {
        let fl = face.len();
        for i in 0..fl {
            edge_face.insert((face[i], face[(i + 1) % fl]), fi);
        }
    }
    let mut adj = vec![Vec::new(); f];
    for (fi, face) in faces.iter().enumerate() {
        let fl = face.len();
        for i in 0..fl {
            let u = face[i];
            let v = face[(i + 1) % fl];
            let fj = edge_face[&(v, u)];
            adj[fi].push(fj);
        }
    }
    let dg = PlanarGraph { n: f, adj };
    assert!(dg.is_planar_euler());
    dg
}

/// Stacked polygon with a "long unique outer face" gadget:
/// Start with a cycle C_L as outer face, and inside put a path/fan/ladder structure.
fn print_graph_info(label: &str, g: &PlanarGraph, face: &[usize], dg: usize, wg: &[usize], dgp: usize, wgp: &[usize]) {
    println!(
        "{}: n={} m={} face_len={} face={:?} dim(G)={} W={:?} dim(G')={} W0={:?} gap={}",
        label,
        g.n,
        g.num_edges(),
        face.len(),
        face,
        dg,
        wg,
        dgp,
        wgp,
        (dgp as isize) - (dg as isize)
    );
    print!("  edges:");
    for u in 0..g.n {
        for &v in &g.adj[u] {
            if u < v {
                print!(" ({},{})", u, v);
            }
        }
    }
    println!();
    println!("  adj={:?}", g.adj);
}

fn check_graph(g: &PlanarGraph) -> (usize, Vec<usize>, isize, isize, isize, Option<(Vec<usize>, usize, Vec<usize>)>, Option<(Vec<usize>, usize, Vec<usize>)>, Option<(Vec<usize>, usize, Vec<usize>)>) {
    let dist_g = g.all_pairs_dist();
    let (dg, wg) = exact_metric_dim_general(&dist_g);
    let faces = g.faces();
    let max_flen = faces.iter().map(|f| f.len()).max().unwrap();
    let num_max = faces.iter().filter(|f| f.len() == max_flen).count();
    let is_unique_max = num_max == 1;

    let mut max_gap_any = isize::MIN;
    let mut max_gap_longest = isize::MIN;
    let mut max_gap_unique = isize::MIN;
    let mut best_any = None;
    let mut best_longest = None;
    let mut best_unique = None;

    for f in &faces {
        let (dgp, wgp) = exact_metric_dim_pendant_fast(&dist_g, f);
        let gap = (dgp as isize) - (dg as isize);
        if gap > max_gap_any {
            max_gap_any = gap;
            best_any = Some((f.clone(), dgp, wgp.clone()));
        }
        if f.len() == max_flen && gap > max_gap_longest {
            max_gap_longest = gap;
            best_longest = Some((f.clone(), dgp, wgp.clone()));
        }
        if is_unique_max && f.len() == max_flen && gap > max_gap_unique {
            max_gap_unique = gap;
            best_unique = Some((f.clone(), dgp, wgp.clone()));
        }
    }
    (dg, wg, max_gap_any, max_gap_longest, max_gap_unique, best_any, best_longest, best_unique)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("census");
    if mode == "census" {
        let max_n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10);
        let t0 = Instant::now();
        let by_n = generate_all(max_n);
        let t_gen = t0.elapsed();
        println!("Generated 3-connected planar graphs up to n={} in {:.2?}", max_n, t_gen);
        let oeis = [0, 0, 0, 0, 1, 2, 7, 34, 257, 2606, 32300];
        for n in 4..=max_n {
            let cnt = by_n[n].len();
            let expected = if n < oeis.len() { oeis[n] } else { 0 };
            println!(
                "  n={}: {} graphs (OEIS A000944 = {}) {}",
                n,
                cnt,
                expected,
                if expected == 0 || cnt == expected { "OK" } else { "MISMATCH!" }
            );
        }

        // Cross-check fast pendant solver vs general solver on all n <= 7
        let mut xcheck = 0usize;
        for n in 4..=max_n.min(7) {
            for g in &by_n[n] {
                for f in g.faces() {
                    let dist_g = g.all_pairs_dist();
                    let (d1, _) = exact_metric_dim_pendant_fast(&dist_g, &f);
                    let (_, dist_gp) = g.with_pendants(&f);
                    let (d2, _) = exact_metric_dim_general(&dist_gp);
                    assert_eq!(d1, d2, "Solver mismatch at n={} face={:?}", n, f);
                    xcheck += 1;
                }
            }
        }
        println!("Cross-checked fast pendant solver vs general solver on {} (G, face) pairs: ALL EQUAL", xcheck);

        // Full census
        let mut global_max_any = isize::MIN;
        let mut global_max_longest = isize::MIN;
        let mut global_max_unique = isize::MIN;
        let mut first_longest_ce = false;
        let mut first_unique_ce = false;

        for n in 4..=max_n {
            let mut ce_any_graphs = 0usize;
            let mut ce_any_pairs = 0usize;
            let mut ce_longest_graphs = 0usize;
            let mut ce_unique_graphs = 0usize;
            let mut gap_hist = [0usize; 6];
            let mut n_max_any = 0isize;
            let mut n_max_longest = 0isize;
            let mut n_max_unique = 0isize;
            let mut uniq_count = 0usize;
            let mut total_faces = 0usize;
            let mut printed_n6 = 0usize;
            let mut printed_uniq8 = 0usize;

            let tn = Instant::now();
            for g in &by_n[n] {
                let dist_g = g.all_pairs_dist();
                let (dg, wg) = exact_metric_dim_general(&dist_g);
                let faces = g.faces();
                total_faces += faces.len();
                let max_flen = faces.iter().map(|f| f.len()).max().unwrap();
                let num_max = faces.iter().filter(|f| f.len() == max_flen).count();
                let is_unique_max = num_max == 1;
                if is_unique_max {
                    uniq_count += 1;
                }

                let mut g_any = false;
                let mut g_long = false;
                let mut g_uniq = false;
                for f in &faces {
                    let (dgp, wgp) = exact_metric_dim_pendant_fast(&dist_g, f);
                    let gap = (dgp as isize) - (dg as isize);
                    assert!(gap >= 0, "Universal lower bound violated!");
                    if (gap as usize) < gap_hist.len() {
                        gap_hist[gap as usize] += 1;
                    }
                    if gap > 0 {
                        ce_any_pairs += 1;
                        g_any = true;
                        if n == 6 && printed_n6 < 3 && !g_any {
                            printed_n6 += 1;
                        }
                        if gap > n_max_any {
                            n_max_any = gap;
                        }
                        if gap > global_max_any {
                            global_max_any = gap;
                            print_graph_info("NEW MAX GAP (ANY FACE)", g, f, dg, &wg, dgp, &wgp);
                        }
                        if f.len() == max_flen {
                            g_long = true;
                            if gap > n_max_longest {
                                n_max_longest = gap;
                            }
                            if gap > global_max_longest || !first_longest_ce {
                                first_longest_ce = true;
                                global_max_longest = gap;
                                print_graph_info("NEW MAX GAP (LONGEST FACE)", g, f, dg, &wg, dgp, &wgp);
                            }
                            if is_unique_max {
                                g_uniq = true;
                                if n == 8 && printed_uniq8 < 4 {
                                    printed_uniq8 += 1;
                                    print_graph_info("UNIQUE LONGEST n=8", g, f, dg, &wg, dgp, &wgp);
                                }
                                if gap > n_max_unique {
                                    n_max_unique = gap;
                                }
                                if gap > global_max_unique || !first_unique_ce {
                                    first_unique_ce = true;
                                    global_max_unique = gap;
                                    print_graph_info("NEW MAX GAP (UNIQUE LONGEST FACE)", g, f, dg, &wg, dgp, &wgp);
                                }
                            }
                        }
                    }
                }
                if g_any && n == 6 {
                    printed_n6 += 1;
                    let degs: Vec<usize> = {
                        let mut d: Vec<usize> = g.adj.iter().map(|a| a.len()).collect();
                        d.sort();
                        d
                    };
                    let f_lens: Vec<usize> = {
                        let mut fl: Vec<usize> = faces.iter().map(|x| x.len()).collect();
                        fl.sort();
                        fl
                    };
                    println!("  n=6 CE #{}: degs={:?} face_lens={:?} dim(G)={}", printed_n6, degs, f_lens, dg);
                }
                if g_any {
                    ce_any_graphs += 1;
                }
                if g_long {
                    ce_longest_graphs += 1;
                }
                if g_uniq {
                    ce_unique_graphs += 1;
                }
            }
            println!(
                "CENSUS n={:2}: graphs={:4} uniq_max_graphs={:4} faces={:5} | ce_any={:4} ({:5} pairs, max_gap={}) | ce_longest={:4} (max_gap={}) | ce_unique={:4} (max_gap={}) | gap_hist={:?} | {:.2?}",
                n,
                by_n[n].len(),
                uniq_count,
                total_faces,
                ce_any_graphs,
                ce_any_pairs,
                n_max_any,
                ce_longest_graphs,
                n_max_longest,
                ce_unique_graphs,
                n_max_unique,
                gap_hist,
                tn.elapsed()
            );
            use std::io::Write;
            let _ = std::io::stdout().flush();
        }
    } else if mode == "families" {
        println!("=== Targeted Polytope Families ===");
        for k in 3..=12 {
            let g = wheel(k);
            let (dg, wg, ga, gl, gu, ba, bl, bu) = check_graph(&g);
            println!(
                "W_{:2} (n={:2}): dim={} W={:?} max_gap_any={} max_gap_long={} max_gap_uniq={}",
                k, g.n, dg, wg, ga, gl, gu
            );
            if ga > 0 {
                let (f, dgp, wgp) = ba.unwrap();
                print_graph_info(&format!("  W_{} worst", k), &g, &f, dg, &wg, dgp, &wgp);
            }
            let _ = (bl, bu);
        }
        for k in 3..=10 {
            let g = prism(k);
            let (dg, wg, ga, gl, gu, ba, _, _) = check_graph(&g);
            println!(
                "Prism P_{:2} (n={:2}): dim={} W={:?} max_gap_any={} max_gap_long={} max_gap_uniq={}",
                k, g.n, dg, wg, ga, gl, gu
            );
            if ga > 0 {
                let (f, dgp, wgp) = ba.unwrap();
                print_graph_info(&format!("  P_{} worst", k), &g, &f, dg, &wg, dgp, &wgp);
            }
        }
        for k in 3..=8 {
            let g = antiprism(k);
            let (dg, wg, ga, gl, gu, ba, _, _) = check_graph(&g);
            println!(
                "Antiprism A_{:2} (n={:2}): dim={} W={:?} max_gap_any={} max_gap_long={} max_gap_uniq={}",
                k, g.n, dg, wg, ga, gl, gu
            );
            if ga > 0 {
                let (f, dgp, wgp) = ba.unwrap();
                print_graph_info(&format!("  A_{} worst", k), &g, &f, dg, &wg, dgp, &wgp);
            }
        }
        for k in 3..=8 {
            let g = dual_graph(&antiprism(k));
            let (dg, wg, ga, gl, gu, ba, _, _) = check_graph(&g);
            println!(
                "Trapezohedron (dual A_{:2}, n={:2}): dim={} W={:?} max_gap_any={} max_gap_long={} max_gap_uniq={}",
                k, g.n, dg, wg, ga, gl, gu
            );
            if ga > 0 {
                let (f, dgp, wgp) = ba.unwrap();
                print_graph_info(&format!("  dual(A_{}) worst", k), &g, &f, dg, &wg, dgp, &wgp);
            }
        }
        for k in 3..=10 {
            let g = dual_graph(&prism(k));
            let (dg, wg, ga, gl, gu, ba, _, _) = check_graph(&g);
            println!(
                "Bipyramid (dual P_{:2}, n={:2}): dim={} W={:?} max_gap_any={} max_gap_long={} max_gap_uniq={}",
                k, g.n, dg, wg, ga, gl, gu
            );
            if ga > 0 {
                let (f, dgp, wgp) = ba.unwrap();
                print_graph_info(&format!("  dual(P_{}) worst", k), &g, &f, dg, &wg, dgp, &wgp);
            }
        }
    } else if mode == "gap2" {
        use std::io::Write;
        // 1. Check stacked prisms (layers x k)
        println!("=== Stacked Prisms (C_k x P_L) ===");
        for layers in 2..=4 {
            for k in 3..=8 {
                let n = layers * k;
                if n > 28 { continue; }
                let mut adj = vec![Vec::new(); n];
                for r in 0..layers {
                    for c in 0..k {
                        let u = r * k + c;
                        let nxt = r * k + (c + 1) % k;
                        let prv = r * k + (c + k - 1) % k;
                        let mut nb = Vec::new();
                        if r == 0 {
                            nb.push(prv); nb.push(nxt); nb.push((r + 1) * k + c);
                        } else if r == layers - 1 {
                            nb.push((r - 1) * k + c); nb.push(nxt); nb.push(prv);
                        } else {
                            nb.push((r - 1) * k + c); nb.push(nxt); nb.push((r + 1) * k + c); nb.push(prv);
                        }
                        adj[u] = nb;
                    }
                }
                let g = PlanarGraph { n, adj };
                assert!(g.is_planar_euler(), "stacked prism not planar");
                let (dg, wg, ga, gl, gu, ba, _, _) = check_graph(&g);
                if ga > 0 {
                    let (f, dgp, wgp) = ba.unwrap();
                    println!("C_{}xP_{} (n={}): dim={} dim'={} gap={} flen={} max_l={} max_u={}", k, layers, n, dg, dgp, ga, f.len(), gl, gu);
                    if ga >= 2 { print_graph_info("GAP>=2 STACKED PRISM", &g, &f, dg, &wg, dgp, &wgp); }
                } else {
                    println!("C_{}xP_{} (n={}): dim={} max_gap=0", k, layers, n, dg);
                }
            }
        }
        // 2. Check Closed Helms (W_k + outer cycle)
        println!("=== Closed Helms ===");
        for k in 3..=10 {
            let n = 2 * k + 1;
            let mut adj = vec![Vec::new(); n];
            adj[0] = (1..=k).collect();
            for i in 0..k {
                let v = 1 + i;
                let vn = 1 + (i + 1) % k;
                let vp = 1 + (i + k - 1) % k;
                let o = k + 1 + i;
                let on = k + 1 + (i + 1) % k;
                let op = k + 1 + (i + k - 1) % k;
                adj[v] = vec![0, vp, o, vn];
                adj[o] = vec![v, op, on];
            }
            let g = PlanarGraph { n, adj };
            assert!(g.is_planar_euler(), "closed helm not planar");
            let (dg, wg, ga, gl, gu, ba, _, _) = check_graph(&g);
            println!("ClosedHelm(k={}, n={}): dim={} max_gap_any={} long={} uniq={}", k, n, dg, ga, gl, gu);
            if ga > 0 {
                let (f, dgp, wgp) = ba.unwrap();
                if ga >= 2 || k <= 7 { print_graph_info(&format!("  CH_{}", k), &g, &f, dg, &wg, dgp, &wgp); }
            }
        }
        // 3. Check W_k for k=13..18
        println!("=== Wheels W_13..W_18 (triangular face [0,1,2] + rim) ===");
        for k in 13..=18 {
            let g = wheel(k);
            let dist_g = g.all_pairs_dist();
            let (dg, wg) = exact_metric_dim_general(&dist_g);
            let (dgp, wgp) = exact_metric_dim_pendant_fast(&dist_g, &[0, 1, 2]);
            let rim: Vec<usize> = (1..=k).collect();
            let (dr, _) = exact_metric_dim_pendant_fast(&dist_g, &rim);
            println!("W_{:2} (n={:2}): dim={} W={:?} dim'(tri)={} W0={:?} gap={} dim'(rim)={}", k, g.n, dg, wg, dgp, wgp, (dgp as isize)-(dg as isize), dr);
            let _ = std::io::stdout().flush();
        }
        // 4. Deterministic XorShift64 random + evolutionary search for gap >= 2 (n=8..22)
        println!("=== Evolutionary search for gap >= 2 (3-connected planar graphs, n<=22) ===");
        let mut seed: u64 = 0x5EED_6644_1800_CAFE;
        let mut next_u64 = || -> u64 {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        let u8_graph = PlanarGraph {
            n: 8,
            adj: vec![
                vec![6, 7, 3], vec![4, 3, 2], vec![7, 5, 4, 1, 3], vec![0, 2, 1],
                vec![5, 1, 2], vec![6, 4, 2], vec![0, 5, 7], vec![2, 0, 6],
            ],
        };
        let mut seeds = vec![PlanarGraph::k4(), wheel(5), wheel(8), prism(5), u8_graph, dual_graph(&antiprism(5))];
        let mut best_gap_seen = 1isize;
        let mut best_uniq_gap_seen = 1isize;
        let mut tested = 0usize;
        let mut gap_eq_2_any = 0usize;
        let mut gap_eq_2_uniq = 0usize;
        let t_start = Instant::now();
        // Fast random mutation from a 3-connected planar graph: either add random chord or random 3-connected split
        let mut pool: Vec<(isize, PlanarGraph)> = seeds.drain(..).map(|g| (0, g)).collect();
        while t_start.elapsed().as_secs() < 35 && tested < 8000 {
            let p_idx = (next_u64() as usize) % pool.len();
            let base = pool[p_idx].1.clone();
            let do_split = base.n < 18 && (next_u64() % 100 < 62);
            let child_opt = if do_split {
                // Pick a random vertex and try random splits until valid
                let z = (next_u64() as usize) % base.n;
                let d = base.adj[z].len();
                let nb = &base.adj[z];
                let s = (next_u64() as usize) % d;
                let len_b = 2 + (next_u64() as usize) % (d - 1);
                let rem = d - len_b;
                let share_start = (next_u64() & 1) != 0;
                let share_end = (next_u64() & 1) != 0;
                if (rem == 0 && !(share_start && share_end)) || rem + (share_start as usize) + (share_end as usize) < 2 {
                    None
                } else {
                    let w = base.n;
                    let mut g = base.clone();
                    g.n += 1;
                    g.adj.push(Vec::new());
                    let mut w_adj = vec![z];
                    for k in 0..len_b { w_adj.push(nb[(s + k) % d]); }
                    g.adj[w] = w_adj;
                    let mut z_adj = vec![w];
                    if share_end { z_adj.push(nb[(s + len_b - 1) % d]); }
                    for k in 0..rem { z_adj.push(nb[(s + len_b + k) % d]); }
                    if share_start { z_adj.push(nb[s]); }
                    g.adj[z] = z_adj;
                    for k in 0..len_b {
                        let u = nb[(s + k) % d];
                        let pu = g.pos(u, z);
                        if k == 0 && share_start { g.adj[u].insert(pu, w); }
                        else if k == len_b - 1 && share_end { g.adj[u].insert(pu + 1, w); }
                        else { g.adj[u][pu] = w; }
                    }
                    if g.is_planar_euler() && g.is_3_connected() { Some(g) } else { None }
                }
            } else {
                let faces = base.faces();
                let long_faces: Vec<&Vec<usize>> = faces.iter().filter(|f| f.len() >= 4).collect();
                if long_faces.is_empty() { None } else {
                    let f = long_faces[(next_u64() as usize) % long_faces.len()];
                    let fl = f.len();
                    let i = (next_u64() as usize) % fl;
                    let j = (next_u64() as usize) % fl;
                    let diff = if i >= j { i - j } else { j - i };
                    if diff < 2 || diff == fl - 1 || base.has_edge(f[i], f[j]) { None } else {
                        let mut g = base.clone();
                        let u = f[i]; let v = f[j];
                        let pu = g.pos(u, f[(i + fl - 1) % fl]);
                        let pv = g.pos(v, f[(j + fl - 1) % fl]);
                        g.adj[u].insert(pu, v);
                        g.adj[v].insert(pv, u);
                        if g.is_planar_euler() { Some(g) } else { None }
                    }
                }
            };
            if let Some(g) = child_opt {
                if g.n > 18 { continue; }
                tested += 1;
                let (dg, wg, ga, gl, gu, ba, _, bu) = check_graph(&g);
                if ga >= 2 && ga >= best_gap_seen {
                    gap_eq_2_any += 1;
                    if ga > best_gap_seen || gap_eq_2_any <= 3 {
                        best_gap_seen = ga;
                        let (f, dgp, wgp) = ba.unwrap();
                        print_graph_info("FOUND GAP>=2 (ANY FACE)!", &g, &f, dg, &wg, dgp, &wgp);
                        let _ = std::io::stdout().flush();
                    }
                }
                if gu >= 2 && gu >= best_uniq_gap_seen {
                    gap_eq_2_uniq += 1;
                    if gu > best_uniq_gap_seen || gap_eq_2_uniq <= 3 {
                        best_uniq_gap_seen = gu;
                        let (f, dgp, wgp) = bu.unwrap();
                        print_graph_info("FOUND GAP>=2 (UNIQUE LONGEST)!", &g, &f, dg, &wg, dgp, &wgp);
                        let _ = std::io::stdout().flush();
                    }
                }
                let _ = gl;
                // Keep interesting graphs in pool (bounded size 120)
                if ga >= 1 || pool.len() < 80 || (next_u64() % 10 == 0) {
                    if pool.len() >= 120 {
                        // Replace lowest-scoring random slot > 5
                        let slot = 6 + (next_u64() as usize) % (pool.len() - 6);
                        if ga >= pool[slot].0 || (next_u64() % 5 == 0) {
                            pool[slot] = (ga, g);
                        }
                    } else {
                        pool.push((ga, g));
                    }
                }
            }
        }
        println!("Evolutionary search finished: tested={} best_gap_any={} (hits>=2: {}) best_gap_uniq={} (hits>=2: {}) elapsed={:.2?}",
                 tested, best_gap_seen, gap_eq_2_any, best_uniq_gap_seen, gap_eq_2_uniq, t_start.elapsed());
    }
}
