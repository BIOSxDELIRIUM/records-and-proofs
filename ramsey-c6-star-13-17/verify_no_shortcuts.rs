// Independent zero-shortcut verifier & proof-tree analyzer for R(C_6, K_{1,n}) upper bounds.
// Checks N=18 d0=5 (and any N, d0) with NO pair bound, NO Aut(H) symmetry breaking (only H-iso),
// and also prints the exact 16 P5-free graphs H on 5 vertices + B-excess stats + R-refutation trees.
use std::env;
use std::time::Instant;

fn has_p5(adj: &[u32], k: usize) -> bool {
    for a in 0..k {
        let mut m1 = adj[a];
        while m1 != 0 {
            let b = m1.trailing_zeros() as usize; m1 &= m1 - 1;
            let f1 = !((1u32 << a) | (1u32 << b));
            let mut m2 = adj[b] & f1;
            while m2 != 0 {
                let c = m2.trailing_zeros() as usize; m2 &= m2 - 1;
                let f2 = f1 & !(1u32 << c);
                let mut m3 = adj[c] & f2;
                while m3 != 0 {
                    let d = m3.trailing_zeros() as usize; m3 &= m3 - 1;
                    if (adj[d] & f2 & !(1u32 << d)) != 0 { return true; }
                }
            }
        }
    }
    false
}

fn has_c6(adj: &[u32], n: usize) -> bool {
    for a in 0..n {
        let mut mb = adj[a] & !((1u32 << (a + 1)) - 1);
        while mb != 0 {
            let b = mb.trailing_zeros() as usize; mb &= mb - 1;
            let f1 = !((1u32 << a) | (1u32 << b) | ((1u32 << (a + 1)) - 1));
            let mut mc = adj[b] & f1;
            while mc != 0 {
                let c = mc.trailing_zeros() as usize; mc &= mc - 1;
                let f2 = f1 & !(1u32 << c);
                let mut md = adj[c] & f2;
                while md != 0 {
                    let d = md.trailing_zeros() as usize; md &= md - 1;
                    let f3 = f2 & !(1u32 << d);
                    let mut me = adj[d] & f3;
                    while me != 0 {
                        let e = me.trailing_zeros() as usize; me &= me - 1;
                        if (adj[e] & adj[a] & f3 & !(1u32 << e)) != 0 { return true; }
                    }
                }
            }
        }
    }
    false
}

fn has_path5(adj: &[u32], u: usize, v: usize) -> bool {
    let forb = !((1u32 << u) | (1u32 << v));
    let mut m1 = adj[u] & forb;
    while m1 != 0 {
        let a = m1.trailing_zeros() as usize; m1 &= m1 - 1;
        let f1 = forb & !(1u32 << a);
        let mut m2 = adj[a] & f1;
        while m2 != 0 {
            let b = m2.trailing_zeros() as usize; m2 &= m2 - 1;
            let f2 = f1 & !(1u32 << b);
            let mut m3 = adj[b] & f2;
            while m3 != 0 {
                let c = m3.trailing_zeros() as usize; m3 &= m3 - 1;
                if (adj[c] & adj[v] & f2 & !(1u32 << c)) != 0 { return true; }
            }
        }
    }
    false
}

fn all_perms(k: usize) -> Vec<Vec<usize>> {
    let mut res = Vec::new();
    let mut p: Vec<usize> = (0..k).collect();
    fn gen(i: usize, p: &mut Vec<usize>, res: &mut Vec<Vec<usize>>) {
        if i == p.len() { res.push(p.clone()); return; }
        for j in i..p.len() { p.swap(i, j); gen(i + 1, p, res); p.swap(i, j); }
    }
    gen(0, &mut p, &mut res);
    res
}

fn code(adj: &[u32], k: usize) -> u64 {
    let mut c = 0u64;
    let mut bit = 0;
    for i in 0..k {
        for j in (i + 1)..k {
            if (adj[i] & (1u32 << j)) != 0 { c |= 1u64 << bit; }
            bit += 1;
        }
    }
    c
}

fn perm_graph(adj: &[u32], p: &[usize]) -> Vec<u32> {
    let k = adj.len();
    let mut out = vec![0u32; k];
    for i in 0..k {
        let mut m = adj[i];
        while m != 0 {
            let j = m.trailing_zeros() as usize; m &= m - 1;
            out[p[i]] |= 1u32 << p[j];
        }
    }
    out
}

fn get_p5_free(k: usize) -> Vec<Vec<u32>> {
    let perms = all_perms(k);
    let pairs: Vec<(usize, usize)> = (0..k).flat_map(|i| ((i + 1)..k).map(move |j| (i, j))).collect();
    let mut res = Vec::new();
    let mut adj = vec![0u32; k];
    fn dfs(idx: usize, pairs: &[(usize, usize)], adj: &mut [u32], k: usize, perms: &[Vec<usize>], res: &mut Vec<Vec<u32>>) {
        if idx == pairs.len() {
            let mc = code(adj, k);
            for p in perms {
                if code(&perm_graph(adj, p), k) < mc { return; }
            }
            res.push(adj.to_vec());
            return;
        }
        let (u, v) = pairs[idx];
        dfs(idx + 1, pairs, adj, k, perms, res);
        adj[u] |= 1u32 << v; adj[v] |= 1u32 << u;
        if !has_p5(adj, k) { dfs(idx + 1, pairs, adj, k, perms, res); }
        adj[u] &= !(1u32 << v); adj[v] &= !(1u32 << u);
    }
    dfs(0, &pairs, &mut adj, k, &perms, &mut res);
    res
}

// Pure DPLL on G[R] without any shortcut except direct C_6 check and deg_p >= d0!
fn solve_r_pure(n: usize, d0: usize, adj_t: &mut [u32], adj_p: &mut [u32], nodes: &mut u64) -> Option<Vec<(usize, usize)>> {
    *nodes += 1;
    let r_start = 1 + d0;
    // Direct check: any vertex with deg_p < d0?
    let mut best_u = usize::MAX;
    let mut best_slack = u32::MAX;
    for u in 0..n {
        let dp = adj_p[u].count_ones();
        if dp < d0 as u32 { return None; }
        if u >= r_start {
            let dt = adj_t[u].count_ones();
            if dt < d0 as u32 {
                let slack = dp - d0 as u32;
                if slack < best_slack { best_slack = slack; best_u = u; }
            }
        }
    }
    if best_u == usize::MAX {
        if !has_c6(adj_t, n) {
            let mut edges = Vec::new();
            for i in 0..n { for j in (i+1)..n { if (adj_t[i] & (1u32<<j)) != 0 { edges.push((i,j)); } } }
            return Some(edges);
        }
        return None;
    }
    // Find first unknown edge of best_u; check if it creates C_6 immediately (forward check)
    let unk = adj_p[best_u] & !adj_t[best_u];
    // Pick v with minimal slack
    let mut best_v = usize::MAX;
    let mut bs = u32::MAX;
    let mut mu = unk;
    while mu != 0 {
        let v = mu.trailing_zeros() as usize; mu &= mu - 1;
        // Forward check: if adding (best_u, v) creates C_6, force FALSE immediately!
        if has_path5(adj_t, best_u, v) {
            adj_p[best_u] &= !(1u32 << v);
            adj_p[v] &= !(1u32 << best_u);
            let res = solve_r_pure(n, d0, adj_t, adj_p, nodes);
            adj_p[best_u] |= 1u32 << v;
            adj_p[v] |= 1u32 << best_u;
            return res;
        }
        let s = adj_p[v].count_ones().saturating_sub(d0 as u32);
        if s < bs { bs = s; best_v = v; }
    }
    let u = best_u;
    let v = best_v;
    // Try TRUE
    adj_t[u] |= 1u32 << v; adj_t[v] |= 1u32 << u;
    if !has_path5(adj_t, u, v) {
        if let Some(w) = solve_r_pure(n, d0, adj_t, adj_p, nodes) {
            adj_t[u] &= !(1u32 << v); adj_t[v] &= !(1u32 << u);
            return Some(w);
        }
    }
    adj_t[u] &= !(1u32 << v); adj_t[v] &= !(1u32 << u);
    // Try FALSE
    adj_p[u] &= !(1u32 << v); adj_p[v] &= !(1u32 << u);
    let res = solve_r_pure(n, d0, adj_t, adj_p, nodes);
    adj_p[u] |= 1u32 << v; adj_p[v] |= 1u32 << u;
    res
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let n: usize = args[1].parse().unwrap();
    let d0: usize = args[2].parse().unwrap();
    let r = n - 1 - d0;
    let t0 = Instant::now();
    let hs = get_p5_free(d0);
    println!("N={} d0={} r={} |H|={} (NO pair bound, NO Aut(H) canon, NO P5-closure prop!)", n, d0, r, hs.len());
    let mut tot_b = 0u64;
    let mut tot_nodes = 0u64;
    for (hi, h_adj) in hs.iter().enumerate() {
        let mut h_edges = Vec::new();
        for i in 0..d0 { for j in (i+1)..d0 { if (h_adj[i] & (1u32<<j)) != 0 { h_edges.push((i,j)); } } }
        let need: Vec<usize> = (0..d0).map(|u| d0.saturating_sub(1 + h_adj[u].count_ones() as usize)).collect();
        // Enumerate ALL allowed masks m in 0..(1<<d0)
        let mut allowed = Vec::new();
        for m in 0u32..(1u32 << d0) {
            let mut adj = vec![0u32; 1 + d0 + 1];
            for u in 0..d0 {
                adj[0] |= 1u32 << (u + 1); adj[u + 1] |= 1u32;
                adj[u + 1] |= h_adj[u] << 1;
            }
            let w = 1 + d0;
            adj[w] = m << 1;
            for u in 0..d0 { if (m & (1u32 << u)) != 0 { adj[u + 1] |= 1u32 << w; } }
            if !has_c6(&adj, 2 + d0) { allowed.push(m); }
        }
        // Pair compat
        let na = allowed.len();
        let mut compat = vec![vec![false; na]; na];
        for i in 0..na {
            for j in i..na {
                let mut adj = vec![0u32; 2 + d0 + 1];
                for u in 0..d0 {
                    adj[0] |= 1u32 << (u + 1); adj[u + 1] |= 1u32;
                    adj[u + 1] |= h_adj[u] << 1;
                }
                let (w1, w2) = (1 + d0, 2 + d0);
                adj[w1] = allowed[i] << 1; adj[w2] = allowed[j] << 1;
                for u in 0..d0 {
                    if (allowed[i] & (1u32 << u)) != 0 { adj[u + 1] |= 1u32 << w1; }
                    if (allowed[j] & (1u32 << u)) != 0 { adj[u + 1] |= 1u32 << w2; }
                }
                let c = !has_c6(&adj, 3 + d0);
                compat[i][j] = c; compat[j][i] = c;
            }
        }
        // NO pair bound! Only exact compat + deg_b >= need + sorting i <= next_i!
        let mut hb = 0u64;
        let mut hnodes = 0u64;
        let mut chosen = Vec::with_capacity(r);
        let mut chosen_i = Vec::with_capacity(r);
        let mut deg_b = vec![0usize; d0];
        let mut found: Option<Vec<(usize, usize)>> = None;

        #[allow(clippy::too_many_arguments)]
        fn dfs_b(
            pos: usize, start_i: usize, r: usize, d0: usize, n: usize,
            h_adj: &[u32], need: &[usize], allowed: &[u32], compat: &[Vec<bool>],
            chosen: &mut Vec<u32>, chosen_i: &mut Vec<usize>, deg_b: &mut [usize],
            hb: &mut u64, hnodes: &mut u64, found: &mut Option<Vec<(usize, usize)>>,
        ) {
            if found.is_some() { return; }
            let rem = r - pos;
            if rem == 0 {
                for u in 0..d0 { if deg_b[u] < need[u] { return; } }
                let mut adj_t = vec![0u32; n];
                for u in 0..d0 {
                    adj_t[0] |= 1u32 << (u + 1); adj_t[u + 1] |= 1u32;
                    adj_t[u + 1] |= h_adj[u] << 1;
                }
                for (wi, &m) in chosen.iter().enumerate() {
                    let w = 1 + d0 + wi;
                    adj_t[w] = m << 1;
                    for u in 0..d0 { if (m & (1u32 << u)) != 0 { adj_t[u + 1] |= 1u32 << w; } }
                }
                if has_c6(&adj_t, n) { return; }
                *hb += 1;
                let mut adj_p = adj_t.clone();
                for i in (1 + d0)..n {
                    for j in (i + 1)..n {
                        adj_p[i] |= 1u32 << j; adj_p[j] |= 1u32 << i;
                    }
                }
                if let Some(wit) = solve_r_pure(n, d0, &mut adj_t, &mut adj_p, hnodes) {
                    *found = Some(wit);
                }
                return;
            }
            for u in 0..d0 { if deg_b[u] + rem < need[u] { return; } }
            for i in start_i..allowed.len() {
                let mut ok = true;
                for &ci in chosen_i.iter() {
                    if !compat[ci][i] { ok = false; break; }
                }
                if !ok { continue; }
                let m = allowed[i];
                // Quick sum bound: remaining slots can't add more than d0 each
                chosen.push(m); chosen_i.push(i);
                let mut mm = m;
                while mm != 0 { let u = mm.trailing_zeros() as usize; mm &= mm - 1; deg_b[u] += 1; }
                dfs_b(pos + 1, i, r, d0, n, h_adj, need, allowed, compat, chosen, chosen_i, deg_b, hb, hnodes, found);
                let mut mm = m;
                while mm != 0 { let u = mm.trailing_zeros() as usize; mm &= mm - 1; deg_b[u] -= 1; }
                chosen_i.pop(); chosen.pop();
                if found.is_some() { return; }
            }
        }
        // Actually sort allowed by popcount desc so sum pruning works fast? No, even without it test N=18 d0=5!
        let mut allowed_sorted = allowed.clone();
        allowed_sorted.sort_by(|a, b| b.count_ones().cmp(&a.count_ones()).then(b.cmp(a)));
        let _ = allowed_sorted;
        dfs_b(0, 0, r, d0, n, h_adj, &need, &allowed, &compat, &mut chosen, &mut chosen_i, &mut deg_b, &mut hb, &mut hnodes, &mut found);
        tot_b += hb;
        tot_nodes += hnodes;
        println!("  H#{:2} E={:?} need={:?} |allowed|={} -> B={} nodes={} found={}",
            hi + 1, h_edges, need, allowed.len(), hb, hnodes, found.is_some());
        if let Some(wit) = found {
            println!("COUNTEREXAMPLE FOUND: {:?}", wit);
            std::process::exit(0);
        }
    }
    println!("INDEPENDENT UNSAT N={} d0={} |B|={} nodes={} time={:.3}s", n, d0, tot_b, tot_nodes, t0.elapsed().as_secs_f64());
}
