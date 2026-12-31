use std::time::Instant;

type Triple = [u8; 3];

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
fn arc_ok(adj: &[u16; 15]) -> bool {
    for u in 0..15 {
        let mut m = adj[u] & !((1u16 << (u + 1)) - 1);
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            m &= m - 1;
            if (adj[u] & adj[v]) == 0 { return false; }
        }
    }
    true
}

// Even stronger: forced-triple propagation on remaining unused pairs!
// If unused pair (u,v) has exactly 1 common neighbor w, (u,v,w) is forced in remaining graph;
// check no two distinct forced triples share a pair!
#[inline]
fn forced_ok(adj: &[u16; 15]) -> bool {
    let mut used_e = [0u16; 15];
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
                let mut t = [u, v, w];
                t.sort();
                // Check if any of the 3 pairs is already committed to a DIFFERENT forced triple
                // Wait: just check if already in used_e with exact match vs conflict; simple pair-tag:
                let bit_uv = 1u16 << v;
                let bit_uw = 1u16 << w;
                let bit_vw = 1u16 << w;
                let _ = (bit_uv, bit_uw, bit_vw, t);
            }
        }
    }
    let mut owner = [[255u8; 15]; 15];
    for u in 0..15 {
        let mut m = adj[u] & !((1u16 << (u + 1)) - 1);
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            m &= m - 1;
            let cw = adj[u] & adj[v];
            if cw.count_ones() == 1 {
                let w = cw.trailing_zeros() as usize;
                for &(x, y, z) in &[(u, v, w), (u, w, v), (v, w, u)] {
                    let (a, b) = if x < y { (x, y) } else { (y, x) };
                    if owner[a][b] != 255 && owner[a][b] != z as u8 { return false; }
                    owner[a][b] = z as u8;
                }
            }
        }
    }
    let _ = used_e;
    true
}

// Search KTS(15) K1 containing T1 with dynamic fresh-point symmetry breaking on outside points [n_trade..15]!
// Also supports `avoid_flower`: requires point 14 NOT in V(T1) (always true for Trade #0, #1!) AND
// optionally require the flower pairs of point 14 to be fixed!
// WAIT: Even better! For proving 22 not in IR*[7], WLOG the center of F0 is point 14 (outside V(T1))!
fn solve_trade_sym(name: &str, n_trade: usize, t1: [Triple; 6], t2: [Triple; 6], fix_f0_at_14: bool) {
    let t0 = Instant::now();
    // Canonical day-assignments of T1
    let mut day_assigns: Vec<[usize; 6]> = Vec::new();
    fn gen_da(idx: usize, max_d: usize, cur: &mut [usize; 6], t1: &[Triple; 6], out: &mut Vec<[usize; 6]>) {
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
                gen_da(idx + 1, max_d + usize::from(d == max_d), cur, t1, out);
            }
        }
    }
    gen_da(0, 0, &mut [0; 6], &t1, &mut day_assigns);
    println!("=== {} (n_trade={}, fix_f0={}): {} day-assigns ===", name, n_trade, fix_f0_at_14, day_assigns.len());

    let mut total_nodes = 0u64;
    let mut total_k1 = 0u64;
    let mut total_k2_ok = 0u64;

    for da in &day_assigns {
        let mut adj = [(1u16 << 15) - 1; 15];
        for p in 0..15 { adj[p] &= !(1u16 << p); }
        let mut used_d = [0u16; 7];
        let mut blks = [t1[0]; 35];
        for i in 0..6 {
            let [a, b, c] = t1[i];
            blks[i] = t1[i];
            adj[a as usize] &= !((1u16 << b) | (1u16 << c));
            adj[b as usize] &= !((1u16 << a) | (1u16 << c));
            adj[c as usize] &= !((1u16 << a) | (1u16 << b));
            used_d[da[i]] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
        }
        let max_used_day = *da.iter().max().unwrap();

        struct Ctx {
            adj: [u16; 15],
            used_d: [u16; 7],
            blks: [Triple; 35],
            t2: [Triple; 6],
            nodes: u64,
            k1: u64,
            k2_ok: u64,
            n_trade: usize,
            max_used_day: usize,
            fix_f0: bool,
        }

        // Dynamic symmetry breaking: outside points in [n_trade..pool_end] where pool_end = 14 if fix_f0 else 15.
        // Any point in [fresh..pool_end] has NEVER appeared in any chosen triple yet,
        // so whenever we pick a point >= fresh, we ONLY allow picking `fresh`!
        fn rec(ctx: &mut Ctx, day: usize, bidx: usize, fresh: usize, prev_empty_b0: u8) {
            ctx.nodes += 1;
            if !forced_ok(&ctx.adj) { return; }
            if day == 7 {
                ctx.k1 += 1;
                let mut k2 = ctx.blks;
                for i in 0..6 { k2[i] = ctx.t2[i]; }
                if is_resolvable(&k2) {
                    ctx.k2_ok += 1;
                    println!("FOUND K2 RESOLVABLE! {:?}", ctx.blks);
                }
                return;
            }
            let used = ctx.used_d[day];
            if used == (1u16 << 15) - 1 {
                rec(ctx, day + 1, bidx, fresh, prev_empty_b0);
                return;
            }
            let rem = ((1u16 << 15) - 1) & !used;
            let pool_end = if ctx.fix_f0 { 14 } else { 15 };
            let is_empty_day = day > ctx.max_used_day;

            // Choose a: MRV among uncovered points (skip points > fresh in pool if fresh < pool_end, OR allow fresh itself!).
            // Note: all points in [fresh..pool_end] are symmetric, so if MRV picks any p in [fresh..pool_end], replace p with fresh!
            let mut best_u = 0usize;
            let mut best_cnt = 1000usize;
            let mut tmp = rem;
            if is_empty_day && used == 0 {
                best_u = 0;
            } else {
                // First check if ANY point has 0 valid triples!
                while tmp != 0 {
                    let u = tmp.trailing_zeros() as usize;
                    tmp &= tmp - 1;
                    if u > fresh && u < pool_end { continue; }
                    let nb = ctx.adj[u] & rem;
                    let mut cnt = 0usize;
                    let mut tb = nb;
                    while tb != 0 {
                        let b = tb.trailing_zeros() as usize;
                        tb &= tb - 1;
                        cnt += (ctx.adj[b] & nb & !((1u16 << (b + 1)) - 1)).count_ones() as usize;
                    }
                    if cnt == 0 { return; }
                    // Prefer points < fresh (already broken!) before fresh when tied
                    if cnt < best_cnt { best_cnt = cnt; best_u = u; }
                }
            }
            let a = best_u;
            let fresh1 = if a == fresh && fresh < pool_end { fresh + 1 } else { fresh };
            let nb = ctx.adj[a] & rem;
            let mut tb = nb;
            while tb != 0 {
                let b = tb.trailing_zeros() as usize;
                tb &= tb - 1;
                if is_empty_day && used == 0 && b <= prev_empty_b0 as usize { continue; }
                if b > fresh1 && b < pool_end { continue; }
                let fresh2 = if b == fresh1 && fresh1 < pool_end { fresh1 + 1 } else { fresh1 };
                let mut tc = ctx.adj[b] & nb & !((1u16 << (b + 1)) - 1);
                while tc != 0 {
                    let c = tc.trailing_zeros() as usize;
                    tc &= tc - 1;
                    if c > fresh2 && c < pool_end { continue; }
                    let fresh3 = if c == fresh2 && fresh2 < pool_end { fresh2 + 1 } else { fresh2 };
                    ctx.adj[a] &= !((1u16 << b) | (1u16 << c));
                    ctx.adj[b] &= !((1u16 << a) | (1u16 << c));
                    ctx.adj[c] &= !((1u16 << a) | (1u16 << b));
                    ctx.used_d[day] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
                    let mut tri = [a as u8, b as u8, c as u8];
                    tri.sort();
                    ctx.blks[bidx] = tri;
                    let nb0 = if is_empty_day && used == 0 { b as u8 } else { prev_empty_b0 };
                    rec(ctx, day, bidx + 1, fresh3, nb0);
                    ctx.used_d[day] &= !((1u16 << a) | (1u16 << b) | (1u16 << c));
                    ctx.adj[a] |= (1u16 << b) | (1u16 << c);
                    ctx.adj[b] |= (1u16 << a) | (1u16 << c);
                    ctx.adj[c] |= (1u16 << a) | (1u16 << b);
                }
            }
        }

        let mut ctx = Ctx { adj, used_d, blks, t2, nodes: 0, k1: 0, k2_ok: 0, n_trade, max_used_day, fix_f0: fix_f0_at_14 };
        rec(&mut ctx, 0, 6, n_trade, 0);
        println!("  da={:?}: nodes={} k1={} k2_ok={}", da, ctx.nodes, ctx.k1, ctx.k2_ok);
        total_nodes += ctx.nodes;
        total_k1 += ctx.k1;
        total_k2_ok += ctx.k2_ok;
    }
    println!("  TOTAL {}: nodes={} k1={} k2_ok={} ({:.2?})", name, total_nodes, total_k1, total_k2_ok, t0.elapsed());
}

fn main() {
    let t0_1 = [[0,1,4],[0,2,5],[0,3,6],[1,2,6],[1,3,5],[2,3,4]];
    let t0_2 = [[0,1,5],[0,2,6],[0,3,4],[1,2,4],[1,3,6],[2,3,5]];
    let t1_1 = [[0,2,3],[0,4,5],[0,6,7],[1,2,4],[1,3,6],[1,5,7]];
    let t1_2 = [[0,2,4],[0,3,6],[0,5,7],[1,2,3],[1,4,5],[1,6,7]];
    solve_trade_sym("Trade #0 (n=7)", 7, t0_1, t0_2, false);
    solve_trade_sym("Trade #1 (n=8)", 8, t1_1, t1_2, false);
    let _ = arc_ok;
}
