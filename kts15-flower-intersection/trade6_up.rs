use std::collections::BTreeSet;
use std::time::Instant;

type Triple = [u8; 3];

// Same as trade6_cert.rs, PLUS:
// 1. Automatically collapses unit branches (cnt == 1) and counts TRUE decision nodes (cnt >= 2) vs unit steps vs leaves.
// 2. Also checks if a K2 leaf has a block in 0 parallel classes (1-step K2 refutation!).
// 3. Emits Kts15K22T0.lean and Kts15K22T1.lean proof-tree stats (and optionally the Lean files!).

fn k2_refute_depth(blks: &[Triple; 35]) -> (bool, usize, Option<usize>) {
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
    let zero_blk = (0..35).find(|&bi| by_blk[bi].is_empty());
    let all35 = (1u64 << 35) - 1;
    let mut nodes = 0usize;
    fn cover(used: u64, pcs: &[u64], by_blk: &[Vec<usize>; 35], all35: u64, nodes: &mut usize) -> bool {
        *nodes += 1;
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
                if cover(used | pcs[pi], pcs, by_blk, all35, nodes) { return true; }
            }
        }
        false
    }
    let ok = cover(0, &pcs, &by_blk, all35, &mut nodes);
    (ok, nodes, zero_blk)
}

#[inline]
fn forced_and_day_ok(adj: &[u16; 15], used_d: &[u16; 7]) -> bool {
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
                let fm = (1u16 << u) | (1u16 << v) | (1u16 << w);
                let mut ok_d = false;
                for d in 0..7 { if (used_d[d] & fm) == 0 { ok_d = true; break; } }
                if !ok_d { return false; }
            }
        }
    }
    true
}

fn trade_auts(n: usize, t1: &[Triple; 6]) -> Vec<Vec<usize>> {
    let tset: BTreeSet<Triple> = t1.iter().copied().collect();
    let mut out = Vec::new();
    let mut cur: Vec<usize> = (0..n).collect();
    fn gen(idx: usize, cur: &mut Vec<usize>, t1: &[Triple; 6], tset: &BTreeSet<Triple>, out: &mut Vec<Vec<usize>>) {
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
    gen(0, &mut cur, t1, &tset, &mut out);
    out
}

fn gen_flower_orbits(n: usize, t1: &[Triple; 6]) -> Vec<([Triple; 7], Vec<(usize, usize)>)> {
    let mut covered = [[false; 15]; 15];
    for &[a, b, c] in t1 {
        covered[a as usize][b as usize] = true; covered[b as usize][a as usize] = true;
        covered[a as usize][c as usize] = true; covered[c as usize][a as usize] = true;
        covered[b as usize][c as usize] = true; covered[c as usize][b as usize] = true;
    }
    let auts = trade_auts(n, t1);
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    let mut picked: Vec<(usize, usize)> = Vec::new();
    fn bt(
        start: usize, n: usize, covered: &[[bool; 15]; 15], used_mask: u16,
        picked: &mut Vec<(usize, usize)>, auts: &[Vec<usize>],
        seen: &mut BTreeSet<Vec<(usize, usize)>>,
        out: &mut Vec<([Triple; 7], Vec<(usize, usize)>)>,
    ) {
        let rem_in = n - 2 * picked.len();
        if rem_in <= 14 - n && (14 - n - rem_in) % 2 == 0 {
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
                out.push((f0, key));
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
    out
}

fn canon_day_configs(n: usize, t1: &[Triple; 6], f0: &[Triple; 7], picked: &[(usize, usize)]) -> Vec<[usize; 6]> {
    let auts = trade_auts(n, t1);
    let pset: BTreeSet<(usize, usize)> = picked.iter().copied().collect();
    let stab: Vec<Vec<usize>> = auts.into_iter().filter(|p| {
        for &(a, b) in picked {
            let (x, y) = (p[a], p[b]);
            let pair = if x < y { (x, y) } else { (y, x) };
            if !pset.contains(&pair) { return false; }
        }
        true
    }).collect();
    let f0_type: Vec<Vec<usize>> = f0.iter().map(|t| {
        t.iter().copied().filter(|&x| (x as usize) < n).map(|x| x as usize).collect()
    }).collect();
    let mut t1_map: Vec<Vec<usize>> = Vec::new();
    let mut f0_perm: Vec<[usize; 7]> = Vec::new();
    let t1_idx = |tri: Triple| t1.iter().position(|&x| x == tri).unwrap();
    for g in &stab {
        let mut tm = vec![0usize; 6];
        for j in 0..6 {
            let mut nt = [g[t1[j][0] as usize] as u8, g[t1[j][1] as usize] as u8, g[t1[j][2] as usize] as u8];
            nt.sort();
            tm[j] = t1_idx(nt);
        }
        let mut fp = [255usize; 7];
        let mut free_empty_src = Vec::new();
        let mut free_empty_dst = Vec::new();
        for i in 0..7 {
            if f0_type[i].is_empty() {
                free_empty_src.push(i);
                free_empty_dst.push(i);
            } else {
                let mut img: Vec<usize> = f0_type[i].iter().map(|&x| g[x]).collect();
                img.sort();
                let dst = f0_type.iter().position(|ft| ft == &img).unwrap();
                fp[i] = dst;
            }
        }
        if free_empty_src.is_empty() {
            t1_map.push(tm);
            f0_perm.push(fp);
        } else {
            let k = free_empty_src.len();
            let mut dst = free_empty_dst.clone();
            fn perm_e(idx: usize, k: usize, src: &[usize], dst: &mut [usize], fp_base: [usize; 7], tm: &[usize], t1m: &mut Vec<Vec<usize>>, f0p: &mut Vec<[usize; 7]>) {
                if idx == k {
                    let mut fp = fp_base;
                    for j in 0..k { fp[src[j]] = dst[j]; }
                    t1m.push(tm.to_vec());
                    f0p.push(fp);
                    return;
                }
                for i in idx..k {
                    dst.swap(idx, i);
                    perm_e(idx + 1, k, src, dst, fp_base, tm, t1m, f0p);
                    dst.swap(idx, i);
                }
            }
            perm_e(0, k, &free_empty_src, &mut dst, fp, &tm, &mut t1_map, &mut f0_perm);
        }
    }
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    let t1_mask: Vec<u16> = t1.iter().map(|&[a,b,c]| (1<<a)|(1<<b)|(1<<c)).collect();
    let f0_mask: Vec<u16> = f0.iter().map(|&[a,b,c]| (1<<a)|(1<<b)|(1<<c)).collect();
    let mut cur = [0usize; 6];
    fn bt_da(
        idx: usize, cur: &mut [usize; 6],
        t1_mask: &[u16], f0_mask: &[u16],
        t1_map: &[Vec<usize>], f0_perm: &[[usize; 7]],
        seen: &mut BTreeSet<[usize; 6]>, out: &mut Vec<[usize; 6]>,
    ) {
        if idx == 6 {
            let mut best = *cur;
            for s in 0..t1_map.len() {
                let mut nc = [0usize; 6];
                for j in 0..6 {
                    nc[t1_map[s][j]] = f0_perm[s][cur[j]];
                }
                if nc < best { best = nc; }
            }
            if seen.insert(best) {
                out.push(best);
            }
            return;
        }
        for d in 0..7 {
            if f0_mask[d] & t1_mask[idx] != 0 { continue; }
            let mut ok = true;
            for j in 0..idx {
                if cur[j] == d && (t1_mask[j] & t1_mask[idx] != 0) { ok = false; break; }
            }
            if ok {
                cur[idx] = d;
                bt_da(idx + 1, cur, t1_mask, f0_mask, t1_map, f0_perm, seen, out);
            }
        }
    }
    bt_da(0, &mut cur, &t1_mask, &f0_mask, &t1_map, &f0_perm, &mut seen, &mut out);
    out
}

#[derive(Default)]
struct Counters {
    branch_nodes: u64,
    unit_steps: u64,
    fail_leaves: u64,
    k1_leaves: u64,
    k1_zero_blk: u64,
    k2_max_nodes: usize,
}

fn solve_up(
    adj: &mut [u16; 15], used_d: &mut [u16; 7], blks: &mut [Triple; 35],
    bidx: usize, t2_list: &[[Triple; 6]], cnt: &mut Counters,
) {
    if !forced_and_day_ok(adj, used_d) { cnt.fail_leaves += 1; return; }
    if bidx == 35 {
        cnt.k1_leaves += 1;
        let mut all_zero = true;
        for t2 in t2_list {
            let mut k2 = *blks;
            for i in 0..6 { k2[i] = t2[i]; }
            let (ok, kn, zb) = k2_refute_depth(&k2);
            if ok { panic!("FOUND K2!"); }
            if kn > cnt.k2_max_nodes { cnt.k2_max_nodes = kn; }
            if zb.is_none() { all_zero = false; }
        }
        if all_zero { cnt.k1_zero_blk += 1; }
        return;
    }
    // Find MRV over (day, point) AND forced triples (only 1 valid day!)
    let mut best_d = 0; let mut best_u = 0; let mut best_cnt = 1000;
    let mut cands = [(0u8, 0u8); 100];
    for d in 0..7 {
        let rem = ((1u16 << 15) - 1) & !used_d[d];
        let mut tmp = rem;
        while tmp != 0 {
            let u = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            let nb = adj[u] & rem;
            let mut c = 0;
            let mut tb = nb;
            while tb != 0 {
                let b = tb.trailing_zeros() as usize;
                tb &= tb - 1;
                c += (adj[b] & nb & !((1u16 << (b + 1)) - 1)).count_ones() as usize;
            }
            if c == 0 { cnt.fail_leaves += 1; return; }
            if c < best_cnt {
                best_cnt = c; best_d = d; best_u = u;
                if c == 1 { break; }
            }
        }
        if best_cnt == 1 { break; }
    }
    // Also check forced triples (unused edge with 1 common neighbor) that fit in only 1 day!
    if best_cnt > 1 {
        let mut best_f_days = 8usize;
        let mut best_ft = (0usize, 0usize, 0usize);
        let mut best_f_mask = 0u8;
        for u in 0..15 {
            let mut m = adj[u] & !((1u16 << (u + 1)) - 1);
            while m != 0 {
                let v = m.trailing_zeros() as usize;
                m &= m - 1;
                let cw = adj[u] & adj[v];
                if cw.count_ones() == 1 {
                    let w = cw.trailing_zeros() as usize;
                    let fm = (1u16 << u) | (1u16 << v) | (1u16 << w);
                    let mut dm = 0u8;
                    let mut dc = 0usize;
                    for d in 0..7 { if (used_d[d] & fm) == 0 { dm |= 1 << d; dc += 1; } }
                    if dc == 0 { cnt.fail_leaves += 1; return; }
                    if dc < best_f_days {
                        best_f_days = dc;
                        best_ft = (u, v, w);
                        best_f_mask = dm;
                        if dc == 1 { break; }
                    }
                }
            }
            if best_f_days == 1 { break; }
        }
        if best_f_days <= 7 && best_f_days < best_cnt {
            // Branch on WHICH DAY gets forced triple (u, v, w)!
            if best_f_days == 1 { cnt.unit_steps += 1; } else { cnt.branch_nodes += 1; }
            let (u, v, w) = best_ft;
            let mut tri = [u as u8, v as u8, w as u8];
            tri.sort();
            adj[u] &= !((1u16 << v) | (1u16 << w));
            adj[v] &= !((1u16 << u) | (1u16 << w));
            adj[w] &= !((1u16 << u) | (1u16 << v));
            let fm = (1u16 << u) | (1u16 << v) | (1u16 << w);
            for d in 0..7 {
                if (best_f_mask >> d) & 1 != 0 {
                    used_d[d] |= fm;
                    blks[bidx] = tri;
                    solve_up(adj, used_d, blks, bidx + 1, t2_list, cnt);
                    used_d[d] &= !fm;
                }
            }
            adj[u] |= (1u16 << v) | (1u16 << w);
            adj[v] |= (1u16 << u) | (1u16 << w);
            adj[w] |= (1u16 << u) | (1u16 << v);
            return;
        }
    }
    if best_cnt == 1 { cnt.unit_steps += 1; } else { cnt.branch_nodes += 1; }
    let d = best_d; let a = best_u;
    let rem = ((1u16 << 15) - 1) & !used_d[d];
    let nb = adj[a] & rem;
    let mut nc = 0;
    let mut tb = nb;
    while tb != 0 {
        let b = tb.trailing_zeros() as usize;
        tb &= tb - 1;
        let mut tc = adj[b] & nb & !((1u16 << (b + 1)) - 1);
        while tc != 0 {
            let c = tc.trailing_zeros() as usize;
            tc &= tc - 1;
            cands[nc] = (b as u8, c as u8);
            nc += 1;
        }
    }
    for i in 0..nc {
        let (b, c) = (cands[i].0 as usize, cands[i].1 as usize);
        adj[a] &= !((1u16 << b) | (1u16 << c));
        adj[b] &= !((1u16 << a) | (1u16 << c));
        adj[c] &= !((1u16 << a) | (1u16 << b));
        used_d[d] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
        let mut tri = [a as u8, b as u8, c as u8];
        tri.sort();
        blks[bidx] = tri;
        solve_up(adj, used_d, blks, bidx + 1, t2_list, cnt);
        used_d[d] &= !((1u16 << a) | (1u16 << b) | (1u16 << c));
        adj[a] |= (1u16 << b) | (1u16 << c);
        adj[b] |= (1u16 << a) | (1u16 << c);
        adj[c] |= (1u16 << a) | (1u16 << b);
    }
}

fn main() {
    let t0 = Instant::now();
    let cases = [
        ("Trade #0 (n=7)", 7usize,
            [[0,1,4],[0,2,5],[0,3,6],[1,2,6],[1,3,5],[2,3,4]],
            vec![[[0,1,5],[0,2,6],[0,3,4],[1,2,4],[1,3,6],[2,3,5]],
                 [[0,1,6],[0,2,4],[0,3,5],[1,2,5],[1,3,4],[2,3,6]]]),
        ("Trade #1 (n=8)", 8usize,
            [[0,2,3],[0,4,5],[0,6,7],[1,2,4],[1,3,6],[1,5,7]],
            vec![[[0,2,4],[0,3,6],[0,5,7],[1,2,3],[1,4,5],[1,6,7]]]),
    ];
    for (name, n, t1, t2_list) in &cases {
        let orbs = gen_flower_orbits(*n, t1);
        let mut tot = Counters::default();
        let mut ncfg = 0usize;
        for (f0, picked) in &orbs {
            let dcs = canon_day_configs(*n, t1, f0, picked);
            ncfg += dcs.len();
            let mut base_adj = [(1u16 << 15) - 1; 15];
            for p in 0..15 { base_adj[p] &= !(1u16 << p); }
            for &t in t1.iter().chain(f0.iter()) {
                let [a, b, c] = t;
                base_adj[a as usize] &= !((1u16 << b) | (1u16 << c));
                base_adj[b as usize] &= !((1u16 << a) | (1u16 << c));
                base_adj[c as usize] &= !((1u16 << a) | (1u16 << b));
            }
            for da in &dcs {
                let mut used_d = [0u16; 7];
                let mut blks = [t1[0]; 35];
                for i in 0..6 {
                    let [a, b, c] = t1[i];
                    blks[i] = t1[i];
                    used_d[da[i]] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
                }
                for d in 0..7 {
                    let [a, b, c] = f0[d];
                    blks[6 + d] = f0[d];
                    used_d[d] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
                }
                let mut adj = base_adj;
                solve_up(&mut adj, &mut used_d, &mut blks, 13, t2_list, &mut tot);
            }
        }
        println!("{}: configs={} BRANCH_NODES={} unit_steps={} fail_leaves={} k1={} (zero_blk_k2={}) max_k2_nodes={} ({:.2?})",
            name, ncfg, tot.branch_nodes, tot.unit_steps, tot.fail_leaves, tot.k1_leaves, tot.k1_zero_blk, tot.k2_max_nodes, t0.elapsed());
    }
}
