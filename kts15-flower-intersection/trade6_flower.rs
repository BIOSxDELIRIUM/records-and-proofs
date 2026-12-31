use std::time::Instant;

type Triple = [u8; 3];

// Fast exact test: fix T1 (6 triples on 0..n_trade-1), fix flower point 14 outside V(T1),
// and enumerate ALL isomorphism types of the flower F0 at 14 relative to T1!
// For each (T1, F0), we already have 13 of 35 triples FIXED (39 of 105 pairs fixed)!
// Moreover, ALL remaining points in {n_trade..13} are paired up into explicit pairs by F0,
// and we propagate ALL forced triples (pair with 1 common neighbor, OR point in a day with 1 valid triple)!
fn is_resolvable(blks: &[Triple; 35]) -> bool {
    let mut bmask = [0u16; 35];
    let mut by_pt: [Vec<usize>; 15] = std::array::from_fn(|_| Vec::new());
    for (i, &[a, b, c]) in blks.iter().enumerate() {
        bmask[i] = (1 << a) | (1 << b) | (1 << c);
        by_pt[a as usize].push(i);
        by_pt[b as usize].push(i);
        by_pt[c as usize].push(i);
    }
    let mut pcs: Vec<u64> = Vec::new();
    fn find_pc(used: u16, pcm: u64, bmask: &[u16; 35], by_pt: &[Vec<usize>; 15], pcs: &mut Vec<u64>) {
        if used == (1 << 15) - 1 { pcs.push(pcm); return; }
        let p = (!used).trailing_zeros() as usize;
        for &bi in &by_pt[p] {
            if (bmask[bi] & used) == 0 {
                find_pc(used | bmask[bi], pcm | (1u64 << bi), bmask, by_pt, pcs);
            }
        }
    }
    find_pc(0, 0, &bmask, &by_pt, &mut pcs);
    let mut by_blk: [Vec<usize>; 35] = std::array::from_fn(|_| Vec::new());
    for (pi, &cm) in pcs.iter().enumerate() {
        let mut tmp = cm;
        while tmp != 0 {
            let bi = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            by_blk[bi].push(pi);
        }
    }
    let all35 = (1u64 << 35) - 1;
    fn cover(used: u64, pcs: &[u64], by_blk: &[Vec<usize>; 35], all35: u64) -> bool {
        if used == all35 { return true; }
        let rem = all35 & !used;
        let mut best_b = 0usize;
        let mut best_c = 10000usize;
        let mut tmp = rem;
        while tmp != 0 {
            let bi = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            let mut c = 0;
            for &pi in &by_blk[bi] { if (pcs[pi] & used) == 0 { c += 1; } }
            if c == 0 { return false; }
            if c < best_c { best_c = c; best_b = bi; if c == 1 { break; } }
        }
        for &pi in &by_blk[best_b] {
            if (pcs[pi] & used) == 0 {
                if cover(used | pcs[pi], pcs, by_blk, all35) { return true; }
            }
        }
        false
    }
    cover(0, &pcs, &by_blk, all35)
}

#[inline]
fn forced_ok(adj: &[u16; 15]) -> bool {
    let mut owner = [[255u8; 15]; 15];
    for u in 0..15 {
        let mut m = adj[u] & !((1u16 << (u + 1)) - 1);
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            m &= m - 1;
            let cw = adj[u] & adj[v];
            let pop = cw.count_ones();
            if pop == 0 { return false; }
            if pop == 1 {
                let w = cw.trailing_zeros() as usize;
                for &(x, y, z) in &[(u, v, w), (u, w, v), (v, w, u)] {
                    let (a, b) = if x < y { (x, y) } else { (y, x) };
                    if owner[a][b] != 255 && owner[a][b] != z as u8 { return false; }
                    owner[a][b] = z as u8;
                }
            }
        }
    }
    true
}

// Enumerate all canonical (flower_pairs_in_T1) up to Aut(T1)!
fn trade_auts(n: usize, t1: &[Triple; 6]) -> Vec<Vec<usize>> {
    let mut tset = std::collections::BTreeSet::new();
    for &t in t1 { tset.insert(t); }
    let mut perms = Vec::new();
    let mut cur: Vec<usize> = (0..n).collect();
    fn gen(idx: usize, cur: &mut Vec<usize>, t1: &[Triple; 6], tset: &std::collections::BTreeSet<Triple>, out: &mut Vec<Vec<usize>>) {
        if idx == cur.len() {
            for &t in t1 {
                let mut nt = [cur[t[0] as usize] as u8, cur[t[1] as usize] as u8, cur[t[2] as usize] as u8];
                nt.sort();
                if !tset.contains(&nt) { return; }
            }
            out.push(cur.clone());
            return;
        }
        for i in idx..cur.len() {
            cur.swap(idx, i);
            gen(idx + 1, cur, t1, tset, out);
            cur.swap(idx, i);
        }
    }
    gen(0, &mut cur, t1, &tset, &mut perms);
    perms
}

fn solve_flower_case(label: &str, t1: [Triple; 6], t2_list: &[[Triple; 6]], f0: [Triple; 7]) {
    let t0 = Instant::now();
    // Place t1 (6 triples) and f0 (7 triples) into Days 0..6.
    // Even cleaner: assign the 6 triples of t1 to Days (canonical), AND then assign the 7 triples of f0 to Days 0..6 (bijection)!
    let mut base_adj = [(1u16 << 15) - 1; 15];
    for p in 0..15 { base_adj[p] &= !(1u16 << p); }
    for &t in t1.iter().chain(f0.iter()) {
        let [a, b, c] = t;
        base_adj[a as usize] &= !((1u16 << b) | (1u16 << c));
        base_adj[b as usize] &= !((1u16 << a) | (1u16 << c));
        base_adj[c as usize] &= !((1u16 << a) | (1u16 << b));
    }
    // Check day-assignments of t1 alone first (up to day perms):
    let mut da_t1: Vec<[usize; 6]> = Vec::new();
    fn gen_t1(idx: usize, max_d: usize, cur: &mut [usize; 6], t1: &[Triple; 6], out: &mut Vec<[usize; 6]>) {
        if idx == 6 { out.push(*cur); return; }
        let m = (1u16 << t1[idx][0]) | (1u16 << t1[idx][1]) | (1u16 << t1[idx][2]);
        for d in 0..=max_d.min(6) {
            let mut ok = true;
            for j in 0..idx {
                if cur[j] == d {
                    let mj = (1u16 << t1[j][0]) | (1u16 << t1[j][1]) | (1u16 << t1[j][2]);
                    if m & mj != 0 { ok = false; break; }
                }
            }
            if ok {
                cur[idx] = d;
                gen_t1(idx + 1, max_d + usize::from(d == max_d), cur, t1, out);
            }
        }
    }
    gen_t1(0, 0, &mut [0; 6], &t1, &mut da_t1);

    // Precompute flower-pair symmetry of outside points (pairs {u, v} where BOTH u,v >= n_trade):
    let mut total_nodes = 0u64;
    let mut total_k1 = 0u64;
    let mut total_k2 = 0u64;

    for d1 in &da_t1 {
        let mut init_used = [0u16; 7];
        for i in 0..6 {
            let [a, b, c] = t1[i];
            init_used[d1[i]] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
        }
        let max_d1 = *d1.iter().max().unwrap();
        // Assign the 7 triples of f0 to the 7 days (bijection!), breaking ties among empty days (> max_d1)
        // and symmetric outside-only flower triples!
        let mut f_used = 0u8;
        let mut da_f0 = [0usize; 7];

        struct Ctx<'a> {
            adj: [u16; 15],
            used_d: [u16; 7],
            blks: [Triple; 35],
            t2_list: &'a [[Triple; 6]],
            nodes: u64,
            k1: u64,
            k2: u64,
        }

        fn fill_k1(ctx: &mut Ctx, bidx: usize) {
            ctx.nodes += 1;
            if !forced_ok(&ctx.adj) { return; }
            if bidx == 35 {
                ctx.k1 += 1;
                for t2 in ctx.t2_list {
                    let mut k2 = ctx.blks;
                    for i in 0..6 { k2[i] = t2[i]; }
                    if is_resolvable(&k2) {
                        ctx.k2 += 1;
                        println!("FOUND K2! {:?}", ctx.blks);
                    }
                }
                return;
            }
            // Global MRV across ALL (day, uncovered point) pairs!! (Massive pruning!)
            let mut best_d = 0usize;
            let mut best_u = 0usize;
            let mut best_cnt = 1000usize;
            let mut best_cands = [(0u8, 0u8); 120];
            for d in 0..7 {
                let used = ctx.used_d[d];
                if used == (1u16 << 15) - 1 { continue; }
                let rem = ((1u16 << 15) - 1) & !used;
                let mut tmp = rem;
                while tmp != 0 {
                    let u = tmp.trailing_zeros() as usize;
                    tmp &= tmp - 1;
                    let nb = ctx.adj[u] & rem;
                    let mut cnt = 0usize;
                    let mut tb = nb;
                    while tb != 0 {
                        let b = tb.trailing_zeros() as usize;
                        tb &= tb - 1;
                        cnt += (ctx.adj[b] & nb & !((1u16 << (b + 1)) - 1)).count_ones() as usize;
                    }
                    if cnt == 0 { return; }
                    if cnt < best_cnt {
                        best_cnt = cnt;
                        best_d = d;
                        best_u = u;
                        if cnt == 1 { break; }
                    }
                }
                if best_cnt == 1 { break; }
            }
            let d = best_d;
            let a = best_u;
            let rem = ((1u16 << 15) - 1) & !ctx.used_d[d];
            let nb = ctx.adj[a] & rem;
            let mut ncand = 0usize;
            let mut tb = nb;
            while tb != 0 {
                let b = tb.trailing_zeros() as usize;
                tb &= tb - 1;
                let mut tc = ctx.adj[b] & nb & !((1u16 << (b + 1)) - 1);
                while tc != 0 {
                    let c = tc.trailing_zeros() as usize;
                    tc &= tc - 1;
                    best_cands[ncand] = (b as u8, c as u8);
                    ncand += 1;
                }
            }
            for i in 0..ncand {
                let (b, c) = (best_cands[i].0 as usize, best_cands[i].1 as usize);
                ctx.adj[a] &= !((1u16 << b) | (1u16 << c));
                ctx.adj[b] &= !((1u16 << a) | (1u16 << c));
                ctx.adj[c] &= !((1u16 << a) | (1u16 << b));
                ctx.used_d[d] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
                let mut tri = [a as u8, b as u8, c as u8];
                tri.sort();
                ctx.blks[bidx] = tri;
                fill_k1(ctx, bidx + 1);
                ctx.used_d[d] &= !((1u16 << a) | (1u16 << b) | (1u16 << c));
                ctx.adj[a] |= (1u16 << b) | (1u16 << c);
                ctx.adj[b] |= (1u16 << a) | (1u16 << c);
                ctx.adj[c] |= (1u16 << a) | (1u16 << b);
            }
        }

        // Assign f0 triples to days 0..6
        fn assign_f0(
            d: usize,
            f_used: &mut u8,
            da_f0: &mut [usize; 7],
            init_used: &[u16; 7],
            f0: &[Triple; 7],
            t1: &[Triple; 6],
            t2_list: &[[Triple; 6]],
            base_adj: &[u16; 15],
            max_d1: usize,
            nodes: &mut u64,
            k1: &mut u64,
            k2: &mut u64,
        ) {
            if d == 7 {
                let mut used_d = *init_used;
                let mut blks = [t1[0]; 35];
                for i in 0..6 { blks[i] = t1[i]; }
                for dd in 0..7 {
                    let [a, b, c] = f0[da_f0[dd]];
                    used_d[dd] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
                    blks[6 + dd] = f0[da_f0[dd]];
                }
                let mut ctx = Ctx { adj: *base_adj, used_d, blks, t2_list, nodes: 0, k1: 0, k2: 0 };
                fill_k1(&mut ctx, 13);
                *nodes += ctx.nodes;
                *k1 += ctx.k1;
                *k2 += ctx.k2;
                return;
            }
            // If d > max_d1 + 1, force increasing f0 index among empty days!
            let min_fi = if d > max_d1 + 1 { da_f0[d - 1] + 1 } else { 0 };
            for fi in min_fi..7 {
                if (*f_used >> fi) & 1 != 0 { continue; }
                let [a, b, c] = f0[fi];
                let m = (1u16 << a) | (1u16 << b) | (1u16 << c);
                if init_used[d] & m != 0 { continue; }
                *f_used |= 1 << fi;
                da_f0[d] = fi;
                assign_f0(d + 1, f_used, da_f0, init_used, f0, t1, t2_list, base_adj, max_d1, nodes, k1, k2);
                *f_used &= !(1 << fi);
            }
        }
        assign_f0(0, &mut f_used, &mut da_f0, &init_used, &f0, &t1, t2_list, &base_adj, max_d1, &mut total_nodes, &mut total_k1, &mut total_k2);
    }
    println!("  {}: nodes={} k1={} k2_ok={} ({:.2?})", label, total_nodes, total_k1, total_k2, t0.elapsed());
}

fn gen_flower_orbits(n: usize, t1: &[Triple; 6]) -> Vec<[Triple; 7]> {
    // Missing pairs inside 0..n-1
    let mut covered = [[false; 15]; 15];
    for &[a, b, c] in t1 {
        covered[a as usize][b as usize] = true; covered[b as usize][a as usize] = true;
        covered[a as usize][c as usize] = true; covered[c as usize][a as usize] = true;
        covered[b as usize][c as usize] = true; covered[c as usize][b as usize] = true;
    }
    let auts = trade_auts(n, t1);
    println!("  |Aut(T1)| = {}", auts.len());
    // A flower F0 at 14 partitions 0..13 into 7 disjoint pairs, none covered by t1.
    // Its isomorphism class under Aut(T1) x S_{14-n} is completely determined by the set of pairs BOTH inside 0..n-1!
    let mut seen = std::collections::BTreeSet::new();
    let mut out = Vec::new();
    let mut picked: Vec<(usize, usize)> = Vec::new();
    fn bt(
        start: usize, n: usize, covered: &[[bool; 15]; 15], used_mask: u16,
        picked: &mut Vec<(usize, usize)>,
        auts: &[Vec<usize>],
        seen: &mut std::collections::BTreeSet<Vec<(usize, usize)>>,
        out: &mut Vec<[Triple; 7]>,
    ) {
        // Need 2*len + (n - 2*len) <= 14 -> always true since n <= 8!
        // Also need enough outside points (14 - n) to pair the remaining (n - 2*len) points!
        let rem_in = n - 2 * picked.len();
        if rem_in <= 14 - n && (14 - n - rem_in) % 2 == 0 {
            // Canonicalize picked under auts
            let mut best: Option<Vec<(usize, usize)>> = None;
            for p in auts {
                let mut np: Vec<(usize, usize)> = picked.iter().map(|&(a, b)| {
                    let (x, y) = (p[a], p[b]);
                    if x < y { (x, y) } else { (y, x) }
                }).collect();
                np.sort();
                if best.as_ref().map_or(true, |b| &np < b) { best = Some(np); }
            }
            let key = best.unwrap();
            if seen.insert(key.clone()) {
                // Build concrete F0 at point 14
                let mut f0 = [[0u8; 3]; 7];
                let mut fi = 0usize;
                let mut used = 0u16;
                for &(a, b) in picked.iter() {
                    f0[fi] = [a as u8, b as u8, 14];
                    used |= (1 << a) | (1 << b);
                    fi += 1;
                }
                let mut nxt = n;
                for a in 0..n {
                    if (used >> a) & 1 == 0 {
                        f0[fi] = [a as u8, nxt as u8, 14];
                        fi += 1;
                        nxt += 1;
                    }
                }
                while nxt < 14 {
                    f0[fi] = [nxt as u8, (nxt + 1) as u8, 14];
                    fi += 1;
                    nxt += 2;
                }
                assert_eq!(fi, 7);
                out.push(f0);
            }
        }
        for a in start..n {
            if (used_mask >> a) & 1 != 0 { continue; }
            for b in (a + 1)..n {
                if (used_mask >> b) & 1 != 0 || covered[a][b] { continue; }
                picked.push((a, b));
                bt(a + 1, n, covered, used_mask | (1 << a) | (1 << b), picked, auts, seen, out);
                picked.pop();
            }
        }
    }
    bt(0, n, &covered, 0, &mut picked, &auts, &mut seen, &mut out);
    println!("  Canonical flower-pair embeddings: {}", out.len());
    out
}

fn main() {
    let t0_1 = [[0,1,4],[0,2,5],[0,3,6],[1,2,6],[1,3,5],[2,3,4]];
    let t0_2a = [[0,1,5],[0,2,6],[0,3,4],[1,2,4],[1,3,6],[2,3,5]];
    let t0_2b = [[0,1,6],[0,2,4],[0,3,5],[1,2,5],[1,3,4],[2,3,6]];
    println!("=== TRADE #0 (n=7) ===");
    for (i, f0) in gen_flower_orbits(7, &t0_1).into_iter().enumerate() {
        solve_flower_case(&format!("T0 case {}", i), t0_1, &[t0_2a, t0_2b], f0);
    }
    let t1_1 = [[0,2,3],[0,4,5],[0,6,7],[1,2,4],[1,3,6],[1,5,7]];
    let t1_2 = [[0,2,4],[0,3,6],[0,5,7],[1,2,3],[1,4,5],[1,6,7]];
    println!("=== TRADE #1 (n=8) ===");
    for (i, f0) in gen_flower_orbits(8, &t1_1).into_iter().enumerate() {
        solve_flower_case(&format!("T1 case {}", i), t1_1, &[t1_2], f0);
    }
}
