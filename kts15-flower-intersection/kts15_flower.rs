use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::time::Instant;

// A triple on {0..14} represented as [u8; 3] sorted, and bitmask u16.
// A KTS(15) has 7 parallel classes, each of 5 triples.
type Triple = [u8; 3];
type PClass = [Triple; 5];
type Kts = [PClass; 7];

#[inline]
fn triple_mask(t: Triple) -> u16 {
    (1u16 << t[0]) | (1u16 << t[1]) | (1u16 << t[2])
}

#[inline]
fn norm_triple(mut a: u8, mut b: u8, mut c: u8) -> Triple {
    if a > b { std::mem::swap(&mut a, &mut b); }
    if b > c { std::mem::swap(&mut b, &mut c); }
    if a > b { std::mem::swap(&mut a, &mut b); }
    [a, b, c]
}

fn norm_pclass(mut pc: PClass) -> PClass {
    for t in &mut pc {
        *t = norm_triple(t[0], t[1], t[2]);
    }
    pc.sort();
    pc
}

fn norm_kts(mut k: Kts) -> Kts {
    for pc in &mut k {
        *pc = norm_pclass(*pc);
    }
    k.sort();
    k
}

fn verify_kts(k: &Kts) -> bool {
    let mut pair_seen = [[false; 15]; 15];
    let mut count = 0usize;
    for pc in k {
        let mut pmask = 0u16;
        for t in pc {
            let [a, b, c] = *t;
            if !(a < b && b < c && c < 15) { return false; }
            let tm = triple_mask(*t);
            if pmask & tm != 0 { return false; }
            pmask |= tm;
            for (x, y) in [(a, b), (a, c), (b, c)] {
                if pair_seen[x as usize][y as usize] { return false; }
                pair_seen[x as usize][y as usize] = true;
            }
            count += 1;
        }
        if pmask != (1u16 << 15) - 1 { return false; }
    }
    if count != 35 { return false; }
    for i in 0..15 {
        for j in (i + 1)..15 {
            if !pair_seen[i][j] { return false; }
        }
    }
    true
}

// Bipartite 3-regular templates between Day 0 (L_0..4) and Day 1 (R_0..4).
// Complement in K_{5,5} is either C_10 (template 0) or C_6 U C_4 (template 1).
// Each template returns (day0, day1, edge_grid[l][r] = point or 255).
fn make_template(kind: usize) -> (PClass, PClass, [[u8; 5]; 5]) {
    let mut non_edge = [[false; 5]; 5];
    if kind == 0 {
        // C_10: (i, i) and ((i+1)%5, i)
        for i in 0..5 {
            non_edge[i][i] = true;
            non_edge[(i + 1) % 5][i] = true;
        }
    } else {
        // C_6 on 0,1,2: (0,0),(1,0),(1,1),(2,1),(2,2),(0,2)
        non_edge[0][0] = true; non_edge[1][0] = true;
        non_edge[1][1] = true; non_edge[2][1] = true;
        non_edge[2][2] = true; non_edge[0][2] = true;
        // C_4 on 3,4
        non_edge[3][3] = true; non_edge[3][4] = true;
        non_edge[4][3] = true; non_edge[4][4] = true;
    }
    let mut grid = [[255u8; 5]; 5];
    let mut pt = 0u8;
    let mut l_triples = [[0u8; 3]; 5];
    let mut l_cnt = [0usize; 5];
    let mut r_triples = [[0u8; 3]; 5];
    let mut r_cnt = [0usize; 5];
    for l in 0..5 {
        for r in 0..5 {
            if !non_edge[l][r] {
                grid[l][r] = pt;
                l_triples[l][l_cnt[l]] = pt; l_cnt[l] += 1;
                r_triples[r][r_cnt[r]] = pt; r_cnt[r] += 1;
                pt += 1;
            }
        }
    }
    assert_eq!(pt, 15);
    (norm_pclass(l_triples), norm_pclass(r_triples), grid)
}

// Compute all automorphisms of the bipartite complement (preserving L-side and R-side).
fn template_auts(kind: usize) -> Vec<([usize; 5], [usize; 5])> {
    let (_, _, grid) = make_template(kind);
    let mut res = Vec::new();
    let perms = all_perms_5();
    for pl in &perms {
        for pr in &perms {
            let mut ok = true;
            'chk: for l in 0..5 {
                for r in 0..5 {
                    let e1 = grid[l][r] != 255;
                    let e2 = grid[pl[l]][pr[r]] != 255;
                    if e1 != e2 { ok = false; break 'chk; }
                }
            }
            if ok {
                res.push((*pl, *pr));
            }
        }
    }
    res
}

fn all_perms_5() -> Vec<[usize; 5]> {
    let mut res = Vec::with_capacity(120);
    let mut a = [0usize, 1, 2, 3, 4];
    fn gen(a: &mut [usize; 5], idx: usize, res: &mut Vec<[usize; 5]>) {
        if idx == 5 { res.push(*a); return; }
        for i in idx..5 {
            a.swap(idx, i);
            gen(a, idx + 1, res);
            a.swap(idx, i);
        }
    }
    gen(&mut a, 0, &mut res);
    res
}

fn apply_perm_kts(k: &Kts, perm: &[u8; 15]) -> Kts {
    let mut out = [[[0u8; 3]; 5]; 7];
    for d in 0..7 {
        for i in 0..5 {
            let [a, b, c] = k[d][i];
            out[d][i] = norm_triple(perm[a as usize], perm[b as usize], perm[c as usize]);
        }
        out[d].sort();
    }
    out.sort();
    out
}

// Compute exact canonical form of a KTS(15) and exact |Aut(KTS)|.
// For every ordered pair (d0, d1) of distinct parallel classes, find bipartite incidence
// between d0 (L) and d1 (R), identify C_10 (kind 0) vs C_6 U C_4 (kind 1), map to template.
fn canonicalize_kts(
    k: &Kts,
    t0: &[[u8; 5]; 5],
    t1: &[[u8; 5]; 5],
    auts0: &[([usize; 5], [usize; 5])],
    auts1: &[([usize; 5], [usize; 5])],
) -> (Kts, usize) {
    let mut lmask = [[0u16; 5]; 7];
    for d in 0..7 {
        for i in 0..5 {
            lmask[d][i] = triple_mask(k[d][i]);
        }
    }
    let mut best_kind = 2usize;
    let mut best_kts: Option<Kts> = None;
    let mut aut_count = 0usize;

    // Precompute one base isomorphism of a pair of classes to template 0 or 1.
    for d0 in 0..7 {
        for d1 in 0..7 {
            if d0 == d1 { continue; }
            let mut adj = [[255u8; 5]; 5];
            let mut non_l = [[0usize; 2]; 5];
            let mut non_l_cnt = [0usize; 5];
            let mut non_r = [[0usize; 2]; 5];
            let mut non_r_cnt = [0usize; 5];
            for l in 0..5 {
                for r in 0..5 {
                    let inter = lmask[d0][l] & lmask[d1][r];
                    if inter != 0 {
                        adj[l][r] = inter.trailing_zeros() as u8;
                    } else {
                        non_l[l][non_l_cnt[l]] = r; non_l_cnt[l] += 1;
                        non_r[r][non_r_cnt[r]] = l; non_r_cnt[r] += 1;
                    }
                }
            }
            // Trace cycles in bipartite complement starting from L0
            let mut l_ord = [0usize; 5];
            let mut r_ord = [0usize; 5];
            let mut l_vis = [false; 5];
            let mut r_vis = [false; 5];
            let mut l_pos = 0usize;
            let mut r_pos = 0usize;
            let mut cycle_lens = Vec::new();
            for start_l in 0..5 {
                if l_vis[start_l] { continue; }
                let mut cur_l = start_l;
                let mut clen = 0usize;
                while !l_vis[cur_l] {
                    l_vis[cur_l] = true;
                    l_ord[l_pos] = cur_l; l_pos += 1;
                    clen += 1;
                    let mut next_r = non_l[cur_l][0];
                    if r_vis[next_r] { next_r = non_l[cur_l][1]; }
                    r_vis[next_r] = true;
                    r_ord[r_pos] = next_r; r_pos += 1;
                    let mut next_l = non_r[next_r][0];
                    if l_vis[next_l] { next_l = non_r[next_r][1]; }
                    cur_l = next_l;
                }
                cycle_lens.push(clen);
            }
            // Wait: in template 0 (C_10): (0,0),(0,1),(1,1),(1,2)... matches trace directly!
            // In template 1 (C_6 U C_4): cycle_lens is [3,2] or [2,3]. Put 3 first!
            let kind = if cycle_lens.len() == 1 { 0 } else { 1 };
            if kind == 1 && cycle_lens[0] == 2 {
                // rotate l_ord and r_ord by 2
                let mut nl = [0usize; 5];
                let mut nr = [0usize; 5];
                for i in 0..3 { nl[i] = l_ord[i + 2]; nr[i] = r_ord[i + 2]; }
                for i in 0..2 { nl[i + 3] = l_ord[i]; nr[i + 3] = r_ord[i]; }
                l_ord = nl; r_ord = nr;
            }
            // Wait: verify that non_l(l_ord[i]) = {r_ord[i], r_ord[i+1]} etc.
            if kind > best_kind { continue; }
            let (tgrid, auts) = if kind == 0 { (t0, auts0) } else { (t1, auts1) };
            for (pl, pr) in auts {
                let mut perm = [255u8; 15];
                for l in 0..5 {
                    for r in 0..5 {
                        let old_pt = adj[l_ord[l]][r_ord[r]];
                        let new_pt = tgrid[pl[l]][pr[r]];
                        if old_pt != 255 {
                            assert!(new_pt != 255);
                            perm[old_pt as usize] = new_pt;
                        } else {
                            assert!(new_pt == 255);
                        }
                    }
                }
                let cand = apply_perm_kts(k, &perm);
                if kind < best_kind {
                    best_kind = kind;
                    best_kts = Some(cand);
                    aut_count = 1;
                } else {
                    let b = best_kts.as_ref().unwrap();
                    if cand < *b {
                        best_kts = Some(cand);
                        aut_count = 1;
                    } else if cand == *b {
                        aut_count += 1;
                    }
                }
            }
        }
    }
    (best_kts.unwrap(), aut_count)
}

// Enumerate ALL completions of (Day 0, Day 1) to full KTS(15) (Days 2..6).
// Symmetry-break Days 2..6 by increasing min partner of point 0 in each day.
fn enumerate_from_template(
    kind: usize,
    t0: &[[u8; 5]; 5],
    t1: &[[u8; 5]; 5],
    auts0: &[([usize; 5], [usize; 5])],
    auts1: &[([usize; 5], [usize; 5])],
    seen: &mut BTreeMap<Kts, (usize, usize)>, // canonical KTS -> (|Aut|, count)
) -> usize {
    let (d0, d1, _) = make_template(kind);
    let mut adj = [((1u16 << 15) - 1); 15];
    for p in 0..15 { adj[p] &= !(1u16 << p); }
    for pc in [&d0, &d1] {
        for t in pc {
            let [a, b, c] = *t;
            adj[a as usize] &= !((1u16 << b) | (1u16 << c));
            adj[b as usize] &= !((1u16 << a) | (1u16 << c));
            adj[c as usize] &= !((1u16 << a) | (1u16 << b));
        }
    }
    let mut cur: Kts = [[[0u8; 3]; 5]; 7];
    cur[0] = d0;
    cur[1] = d1;
    let mut raw_count = 0usize;

    struct Ctx<'a> {
        adj: [u16; 15],
        cur: Kts,
        raw_count: usize,
        t0: &'a [[u8; 5]; 5],
        t1: &'a [[u8; 5]; 5],
        auts0: &'a [([usize; 5], [usize; 5])],
        auts1: &'a [([usize; 5], [usize; 5])],
        seen: &'a mut BTreeMap<Kts, (usize, usize)>,
    }

    fn build_day(ctx: &mut Ctx, day: usize, used_pts: u16, slot: usize, prev_p0_min: u8) {
        if slot == 5 {
            let new_p0_min = ctx.cur[day][0][1]; // since slot 0 always starts with pt 0
            if day == 6 {
                ctx.raw_count += 1;
                let (canon, aut) = canonicalize_kts(&ctx.cur, ctx.t0, ctx.t1, ctx.auts0, ctx.auts1);
                let e = ctx.seen.entry(canon).or_insert((aut, 0));
                e.1 += 1;
                return;
            }
            build_day(ctx, day + 1, 0, 0, new_p0_min);
            return;
        }
        // Choose smallest unused point (slot 0 always picks point 0!).
        let rem = ((1u16 << 15) - 1) & !used_pts;
        let a = rem.trailing_zeros() as usize;
        // Candidates for b, c: both in adj[a] & rem, with c in adj[b], a < b < c.
        let mut cands_b = ctx.adj[a] & rem;
        // Wait: if slot == 0 (a == 0), require b > prev_p0_min!
        if slot == 0 {
            let min_b = prev_p0_min as usize + 1;
            if min_b >= 15 { return; }
            cands_b &= !((1u16 << min_b) - 1);
            // Also, we need 6 - day more values of b strictly after b (since Days day..6 have strictly increasing min partner of 0, and each day consumes 2 partners of 0).
            // Actually just check popcount of remaining partners >= 2*(7-day) is automatic; just prune if b is too big:
            // there are 7 - day days left (including this one), needing 2*(7-day) partners total, with at least (6-day) partners > b.
            let need_after = 6 - day;
            let all_p0 = ctx.adj[0];
            while cands_b != 0 {
                let b = cands_b.trailing_zeros() as usize;
                cands_b &= cands_b - 1;
                let higher = all_p0 & !((1u16 << (b + 1)) - 1);
                if (higher.count_ones() as usize) < need_after { continue; }
                let mut cands_c = ctx.adj[a] & ctx.adj[b] & rem & !((1u16 << (b + 1)) - 1);
                while cands_c != 0 {
                    let c = cands_c.trailing_zeros() as usize;
                    cands_c &= cands_c - 1;
                    // Update adj
                    ctx.adj[a] &= !((1u16 << b) | (1u16 << c));
                    ctx.adj[b] &= !((1u16 << a) | (1u16 << c));
                    ctx.adj[c] &= !((1u16 << a) | (1u16 << b));
                    ctx.cur[day][slot] = [a as u8, b as u8, c as u8];
                    let nu = used_pts | (1u16 << a) | (1u16 << b) | (1u16 << c);
                    // Forward check: every uncovered point must have >= 2 remaining neighbors among uncovered points (Wait: except if slot==4, handled).
                    if forward_ok(&ctx.adj, nu) {
                        build_day(ctx, day, nu, slot + 1, prev_p0_min);
                    }
                    ctx.adj[a] |= (1u16 << b) | (1u16 << c);
                    ctx.adj[b] |= (1u16 << a) | (1u16 << c);
                    ctx.adj[c] |= (1u16 << a) | (1u16 << b);
                }
            }
            return;
        }
        // For slots 1..4, prune by MRV? Actually pick smallest unused point or MRV; let's pick MRV among remaining!
        let mut best_a = a;
        let mut best_deg = (ctx.adj[a] & rem).count_ones();
        let mut tmp = rem;
        while tmp != 0 {
            let u = tmp.trailing_zeros() as usize;
            tmp &= tmp - 1;
            let deg = (ctx.adj[u] & rem).count_ones();
            if deg < 2 { return; }
            if deg < best_deg {
                best_deg = deg;
                best_a = u;
            }
        }
        let a = best_a;
        let mut cands_b = ctx.adj[a] & rem;
        while cands_b != 0 {
            let b = cands_b.trailing_zeros() as usize;
            cands_b &= cands_b - 1;
            let mut cands_c = ctx.adj[a] & ctx.adj[b] & rem & !((1u16 << (b + 1)) - 1);
            while cands_c != 0 {
                let c = cands_c.trailing_zeros() as usize;
                cands_c &= cands_c - 1;
                ctx.adj[a] &= !((1u16 << b) | (1u16 << c));
                ctx.adj[b] &= !((1u16 << a) | (1u16 << c));
                ctx.adj[c] &= !((1u16 << a) | (1u16 << b));
                ctx.cur[day][slot] = norm_triple(a as u8, b as u8, c as u8);
                let nu = used_pts | (1u16 << a) | (1u16 << b) | (1u16 << c);
                if slot == 4 || forward_ok(&ctx.adj, nu) {
                    build_day(ctx, day, nu, slot + 1, prev_p0_min);
                }
                ctx.adj[a] |= (1u16 << b) | (1u16 << c);
                ctx.adj[b] |= (1u16 << a) | (1u16 << c);
                ctx.adj[c] |= (1u16 << a) | (1u16 << b);
            }
        }
    }

    #[inline]
    fn forward_ok(adj: &[u16; 15], used_pts: u16) -> bool {
        let mut rem = ((1u16 << 15) - 1) & !used_pts;
        while rem != 0 {
            let u = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            if (adj[u] & !used_pts).count_ones() < 2 { return false; }
        }
        true
    }

    let mut ctx = Ctx { adj, cur, raw_count, t0, t1, auts0, auts1, seen };
    build_day(&mut ctx, 2, 0, 0, 0);
    ctx.raw_count
}

// Compute underlying STS(15) block set and compute |Aut(STS)| via backtracking (point 0..14).
// Also map STS to a canonical representative among the found KTS's underlying STSs.
fn kts_blocks(k: &Kts) -> Vec<Triple> {
    let mut bs = Vec::with_capacity(35);
    for pc in k {
        for t in pc { bs.push(*t); }
    }
    bs.sort();
    bs
}

fn sts_isomorphic(b1: &[Triple], b2: &[Triple]) -> bool {
    let mut third1 = [[255u8; 15]; 15];
    let mut third2 = [[255u8; 15]; 15];
    for &[a, b, c] in b1 {
        third1[a as usize][b as usize] = c; third1[b as usize][a as usize] = c;
        third1[a as usize][c as usize] = b; third1[c as usize][a as usize] = b;
        third1[b as usize][c as usize] = a; third1[c as usize][b as usize] = a;
    }
    for &[a, b, c] in b2 {
        third2[a as usize][b as usize] = c; third2[b as usize][a as usize] = c;
        third2[a as usize][c as usize] = b; third2[c as usize][a as usize] = b;
        third2[b as usize][c as usize] = a; third2[c as usize][b as usize] = a;
    }
    // Map a basis of STS(15): pick 0,1 (determines 2), pick 3 not in {0,1,2} (determines 4,5,6), pick 7 not in span...
    // Actually simple closure propagation!
    fn assign(
        p1: &[u8; 15], p2: &[u8; 15],
        third1: &[[u8; 15]; 15], third2: &[[u8; 15]; 15],
        u: usize, v: usize,
    ) -> Option<([u8; 15], [u8; 15])> {
        let mut m1 = *p1;
        let mut m2 = *p2;
        let mut queue = Vec::with_capacity(15);
        if m1[u] != 255 {
            return if m1[u] == v as u8 { Some((m1, m2)) } else { None };
        }
        if m2[v] != 255 { return None; }
        m1[u] = v as u8;
        m2[v] = u as u8;
        queue.push(u);
        let mut qi = 0;
        while qi < queue.len() {
            let x = queue[qi]; qi += 1;
            let fx = m1[x] as usize;
            for y in 0..15 {
                if y == x || m1[y] == 255 { continue; }
                let fy = m1[y] as usize;
                let z = third1[x][y] as usize;
                let fz = third2[fx][fy] as usize;
                if m1[z] == 255 {
                    if m2[fz] != 255 { return None; }
                    m1[z] = fz as u8;
                    m2[fz] = z as u8;
                    queue.push(z);
                } else if m1[z] != fz as u8 {
                    return None;
                }
            }
        }
        Some((m1, m2))
    }
    fn dfs(
        m1: &[u8; 15], m2: &[u8; 15],
        third1: &[[u8; 15]; 15], third2: &[[u8; 15]; 15],
    ) -> bool {
        let next = (0..15).find(|&i| m1[i] == 255);
        let Some(u) = next else { return true; };
        for v in 0..15 {
            if m2[v] != 255 { continue; }
            if let Some((nm1, nm2)) = assign(m1, m2, third1, third2, u, v) {
                if dfs(&nm1, &nm2, third1, third2) { return true; }
            }
        }
        false
    }
    let m1 = [255u8; 15];
    let m2 = [255u8; 15];
    dfs(&m1, &m2, &third1, &third2)
}

fn sts_aut_count(b1: &[Triple]) -> usize {
    let mut third = [[255u8; 15]; 15];
    for &[a, b, c] in b1 {
        third[a as usize][b as usize] = c; third[b as usize][a as usize] = c;
        third[a as usize][c as usize] = b; third[c as usize][a as usize] = b;
        third[b as usize][c as usize] = a; third[c as usize][b as usize] = a;
    }
    fn assign(
        p1: &[u8; 15], p2: &[u8; 15], third: &[[u8; 15]; 15], u: usize, v: usize,
    ) -> Option<([u8; 15], [u8; 15])> {
        let mut m1 = *p1;
        let mut m2 = *p2;
        if m1[u] != 255 { return if m1[u] == v as u8 { Some((m1, m2)) } else { None }; }
        if m2[v] != 255 { return None; }
        m1[u] = v as u8; m2[v] = u as u8;
        let mut q = Vec::with_capacity(15);
        q.push(u);
        let mut qi = 0;
        while qi < q.len() {
            let x = q[qi]; qi += 1;
            let fx = m1[x] as usize;
            for y in 0..15 {
                if y == x || m1[y] == 255 { continue; }
                let fy = m1[y] as usize;
                let z = third[x][y] as usize;
                let fz = third[fx][fy] as usize;
                if m1[z] == 255 {
                    if m2[fz] != 255 { return None; }
                    m1[z] = fz as u8; m2[fz] = z as u8; q.push(z);
                } else if m1[z] != fz as u8 { return None; }
            }
        }
        Some((m1, m2))
    }
    fn dfs(m1: &[u8; 15], m2: &[u8; 15], third: &[[u8; 15]; 15]) -> usize {
        let Some(u) = (0..15).find(|&i| m1[i] == 255) else { return 1; };
        let mut tot = 0;
        for v in 0..15 {
            if m2[v] != 255 { continue; }
            if let Some((nm1, nm2)) = assign(m1, m2, third, u, v) {
                tot += dfs(&nm1, &nm2, third);
            }
        }
        tot
    }
    dfs(&[255u8; 15], &[255u8; 15], &third)
}

// Compute point orbits under Aut(KTS) directly from canonicalization maps.
fn kts_aut_orbits(
    k: &Kts,
    t0: &[[u8; 5]; 5],
    t1: &[[u8; 5]; 5],
    auts0: &[([usize; 5], [usize; 5])],
    auts1: &[([usize; 5], [usize; 5])],
) -> (Vec<u8>, usize) {
    // Collect all automorphisms of k (assuming k is already canonical, i.e., equals best_kts).
    let mut lmask = [[0u16; 5]; 7];
    for d in 0..7 {
        for i in 0..5 { lmask[d][i] = triple_mask(k[d][i]); }
    }
    // First compute which kind gives canonical k:
    let (canon, expected_aut) = canonicalize_kts(k, t0, t1, auts0, auts1);
    assert_eq!(&canon, k);
    let mut aut_perms: Vec<[u8; 15]> = Vec::new();
    for d0 in 0..7 {
        for d1 in 0..7 {
            if d0 == d1 { continue; }
            let mut adj = [[255u8; 5]; 5];
            let mut non_l = [[0usize; 2]; 5];
            let mut non_l_cnt = [0usize; 5];
            let mut non_r = [[0usize; 2]; 5];
            let mut non_r_cnt = [0usize; 5];
            for l in 0..5 {
                for r in 0..5 {
                    let inter = lmask[d0][l] & lmask[d1][r];
                    if inter != 0 {
                        adj[l][r] = inter.trailing_zeros() as u8;
                    } else {
                        non_l[l][non_l_cnt[l]] = r; non_l_cnt[l] += 1;
                        non_r[r][non_r_cnt[r]] = l; non_r_cnt[r] += 1;
                    }
                }
            }
            let mut l_ord = [0usize; 5];
            let mut r_ord = [0usize; 5];
            let mut l_vis = [false; 5];
            let mut r_vis = [false; 5];
            let mut l_pos = 0usize;
            let mut r_pos = 0usize;
            let mut cycle_lens = Vec::new();
            for start_l in 0..5 {
                if l_vis[start_l] { continue; }
                let mut cur_l = start_l;
                let mut clen = 0usize;
                while !l_vis[cur_l] {
                    l_vis[cur_l] = true;
                    l_ord[l_pos] = cur_l; l_pos += 1;
                    clen += 1;
                    let mut next_r = non_l[cur_l][0];
                    if r_vis[next_r] { next_r = non_l[cur_l][1]; }
                    r_vis[next_r] = true;
                    r_ord[r_pos] = next_r; r_pos += 1;
                    let mut next_l = non_r[next_r][0];
                    if l_vis[next_l] { next_l = non_r[next_r][1]; }
                    cur_l = next_l;
                }
                cycle_lens.push(clen);
            }
            let kind = if cycle_lens.len() == 1 { 0 } else { 1 };
            if kind == 1 && cycle_lens[0] == 2 {
                let mut nl = [0usize; 5];
                let mut nr = [0usize; 5];
                for i in 0..3 { nl[i] = l_ord[i + 2]; nr[i] = r_ord[i + 2]; }
                for i in 0..2 { nl[i + 3] = l_ord[i]; nr[i + 3] = r_ord[i]; }
                l_ord = nl; r_ord = nr;
            }
            let (tgrid, auts) = if kind == 0 { (t0, auts0) } else { (t1, auts1) };
            for (pl, pr) in auts {
                let mut perm = [255u8; 15];
                for l in 0..5 {
                    for r in 0..5 {
                        let old_pt = adj[l_ord[l]][r_ord[r]];
                        let new_pt = tgrid[pl[l]][pr[r]];
                        if old_pt != 255 { perm[old_pt as usize] = new_pt; }
                    }
                }
                if apply_perm_kts(k, &perm) == *k {
                    aut_perms.push(perm);
                }
            }
        }
    }
    assert_eq!(aut_perms.len(), expected_aut);
    let mut visited = [false; 15];
    let mut reps = Vec::new();
    for p in 0..15u8 {
        if visited[p as usize] { continue; }
        reps.push(p);
        for perm in &aut_perms {
            visited[perm[p as usize] as usize] = true;
        }
    }
    (reps, expected_aut)
}

// Root a KTS at point `root` so that the flower at `root` equals
// F0 = {{0,1,2},{0,3,4},{0,5,6},{0,7,8},{0,9,10},{0,11,12},{0,13,14}}.
fn root_kts_at_f0(k: &Kts, root: u8) -> (Kts, [u8; 15]) {
    let mut partners = Vec::with_capacity(7);
    for pc in k {
        for &[a, b, c] in pc {
            if a == root { partners.push((b, c)); }
            else if b == root { partners.push((a, c)); }
            else if c == root { partners.push((a, b)); }
        }
    }
    assert_eq!(partners.len(), 7);
    partners.sort();
    let mut perm = [255u8; 15];
    perm[root as usize] = 0;
    for (i, (u, v)) in partners.iter().enumerate() {
        perm[*u as usize] = (1 + 2 * i) as u8;
        perm[*v as usize] = (2 + 2 * i) as u8;
    }
    let rk = apply_perm_kts(k, &perm);
    // Double check F0 is in rk
    let mut f0_found = 0;
    for pc in &rk {
        for &[a, b, c] in pc {
            if a == 0 {
                assert!(b == c - 1 && (b % 2 == 1));
                f0_found += 1;
            }
        }
    }
    assert_eq!(f0_found, 7);
    (rk, perm)
}

// Non-flower triples encoded as (slot_idx in 0..35, bitmask_3 in 0..7)
// For a point x in 1..14, pair_idx = (x-1)/2 in 0..6, bit = (x-1)%2 in 0..1.
#[derive(Clone)]
struct RootedKts {
    class_idx: usize,
    root_pt: u8,
    kts: Kts,
    // slot_id[(p,q,r)] for 0<=p<q<r<7 -> list of 3-bit codes (p->bit2, q->bit1, r->bit0)
    by_slot: [Vec<u8>; 35],
    // Flat list of 28 non-flower triples as (p, q, r, bp, bq, br)
    triples: [(u8, u8, u8, u8, u8, u8); 28],
}

fn slot_table() -> ([[[u8; 7]; 7]; 7], [[u8; 3]; 35]) {
    let mut to_id = [[[255u8; 7]; 7]; 7];
    let mut from_id = [[0u8; 3]; 35];
    let mut id = 0u8;
    for p in 0..7 {
        for q in (p + 1)..7 {
            for r in (q + 1)..7 {
                to_id[p][q][r] = id;
                from_id[id as usize] = [p as u8, q as u8, r as u8];
                id += 1;
            }
        }
    }
    assert_eq!(id, 35);
    (to_id, from_id)
}

fn make_rooted(class_idx: usize, root_pt: u8, k: &Kts, to_id: &[[[u8; 7]; 7]; 7]) -> RootedKts {
    let (rk, _) = root_kts_at_f0(k, root_pt);
    let mut by_slot: [Vec<u8>; 35] = std::array::from_fn(|_| Vec::new());
    let mut triples = [(0u8, 0u8, 0u8, 0u8, 0u8, 0u8); 28];
    let mut ti = 0usize;
    for pc in &rk {
        for &[a, b, c] in pc {
            if a == 0 { continue; }
            let (p, bp) = ((a - 1) / 2, (a - 1) % 2);
            let (q, bq) = ((b - 1) / 2, (b - 1) % 2);
            let (r, br) = ((c - 1) / 2, (c - 1) % 2);
            assert!(p < q && q < r && r < 7);
            let sid = to_id[p as usize][q as usize][r as usize] as usize;
            let code = (bp << 2) | (bq << 1) | br;
            by_slot[sid].push(code);
            triples[ti] = (p, q, r, bp, bq, br);
            ti += 1;
        }
    }
    assert_eq!(ti, 28);
    RootedKts { class_idx, root_pt, kts: rk, by_slot, triples }
}

fn all_perms_7() -> Vec<[u8; 7]> {
    let mut res = Vec::with_capacity(5040);
    let mut a = [0u8, 1, 2, 3, 4, 5, 6];
    fn gen(a: &mut [u8; 7], idx: usize, res: &mut Vec<[u8; 7]>) {
        if idx == 7 { res.push(*a); return; }
        for i in idx..7 {
            a.swap(idx, i);
            gen(a, idx + 1, res);
            a.swap(idx, i);
        }
    }
    gen(&mut a, 0, &mut res);
    res
}

fn apply_flower_perm(k: &Kts, sigma: &[u8; 7], flip: u8) -> Kts {
    let mut perm = [0u8; 15];
    for p in 0..7 {
        let sp = sigma[p] as usize;
        let fl = (flip >> sp) & 1;
        perm[1 + 2 * p] = (1 + 2 * sp + fl as usize) as u8;
        perm[2 + 2 * p] = (1 + 2 * sp + (1 - fl as usize)) as u8;
    }
    apply_perm_kts(k, &perm)
}

fn count_common_triples(a: &Kts, b: &Kts) -> usize {
    let mut sa = HashSet::with_capacity(35);
    for pc in a { for t in pc { sa.insert(*t); } }
    let mut cnt = 0;
    for pc in b { for t in pc { if sa.contains(t) { cnt += 1; } } }
    cnt
}

// Check if two KTS(15) sharing F0 also have their parallel classes compatible on shared triples (exact same day grouping of shared triples, up to permuting days).
fn check_res_compatible(a: &Kts, b: &Kts) -> bool {
    let mut day_a: HashMap<Triple, usize> = HashMap::new();
    for (d, pc) in a.iter().enumerate() {
        for &t in pc { day_a.insert(t, d); }
    }
    let mut map = [255usize; 7];
    for (d, pc) in b.iter().enumerate() {
        for &t in pc {
            if let Some(&da) = day_a.get(&t) {
                if map[d] == 255 { map[d] = da; }
                else if map[d] != da { return false; }
            }
        }
    }
    // Check injectivity on assigned days
    let mut used = 0u8;
    for &m in &map {
        if m != 255 {
            if (used >> m) & 1 != 0 { return false; }
            used |= 1 << m;
        }
    }
    true
}

fn write_json_and_summary(
    classes: &[(Kts, usize, usize, usize, Vec<u8>)], // (kts, aut_kts, aut_sts, sts_id, orbits)
    all_mask: u32,
    compat_mask: u32,
    witnesses: &[Option<(usize, u8, usize, u8, [u8; 7], u8, Kts, Kts)>],
    compat_witnesses: &[Option<(usize, u8, usize, u8, [u8; 7], u8, Kts, Kts)>],
    pair_masks: &BTreeMap<(usize, usize), u32>,
) -> std::io::Result<()> {
    use std::fmt::Write;
    let mut s = String::new();
    writeln!(s, "{{").unwrap();
    writeln!(s, "  \"r\": 7,").unwrap();
    writeln!(s, "  \"v\": 15,").unwrap();
    writeln!(s, "  \"num_non_isomorphic_kts15\": {},", classes.len()).unwrap();
    writeln!(s, "  \"classes\": [").unwrap();
    for (i, (k, aut_kts, aut_sts, sts_id, orbits)) in classes.iter().enumerate() {
        writeln!(s, "    {{\"idx\": {}, \"sts_id\": {}, \"aut_sts\": {}, \"aut_kts\": {}, \"orbit_reps\": {:?}, \"days\": {:?}}}{}",
            i, sts_id, aut_sts, aut_kts, orbits, k,
            if i + 1 < classes.len() { "," } else { "" }).unwrap();
    }
    writeln!(s, "  ],").unwrap();
    let ach: Vec<usize> = (0..=28).filter(|&k| (all_mask >> k) & 1 != 0).collect();
    let miss: Vec<usize> = (0..=28).filter(|&k| (all_mask >> k) & 1 == 0).collect();
    let cach: Vec<usize> = (0..=28).filter(|&k| (compat_mask >> k) & 1 != 0).collect();
    let cmiss: Vec<usize> = (0..=28).filter(|&k| (compat_mask >> k) & 1 == 0).collect();
    writeln!(s, "  \"spectrum_k_achievable\": {:?},", ach).unwrap();
    writeln!(s, "  \"spectrum_k_impossible\": {:?},", miss).unwrap();
    writeln!(s, "  \"res_compat_k_achievable\": {:?},", cach).unwrap();
    writeln!(s, "  \"res_compat_k_impossible\": {:?},", cmiss).unwrap();
    writeln!(s, "  \"pair_class_spectra\": {{").unwrap();
    for (idx, ((i, j), m)) in pair_masks.iter().enumerate() {
        let ks: Vec<usize> = (0..=28).filter(|&k| (m >> k) & 1 != 0).collect();
        writeln!(s, "    \"{}-{}\": {:?}{}", i, j, ks, if idx + 1 < pair_masks.len() { "," } else { "" }).unwrap();
    }
    writeln!(s, "  }},").unwrap();
    writeln!(s, "  \"witnesses\": [").unwrap();
    let mut first = true;
    for k in 0..=28 {
        if let Some((ci, ri, cj, rj, sigma, flip, ka, kb)) = &witnesses[k] {
            if !first { writeln!(s, ",").unwrap(); }
            first = false;
            let compat = check_res_compatible(ka, kb);
            write!(s, "    {{\"k\": {}, \"total_common\": {}, \"ci\": {}, \"ri\": {}, \"cj\": {}, \"rj\": {}, \"sigma\": {:?}, \"flip\": {}, \"res_compat\": {}, \"a\": {:?}, \"b\": {:?}}}",
                k, k + 7, ci, ri, cj, rj, sigma, flip, compat, ka, kb).unwrap();
        }
    }
    writeln!(s, "\n  ],").unwrap();
    writeln!(s, "  \"compat_witnesses\": [").unwrap();
    let mut first = true;
    for k in 0..=28 {
        if let Some((ci, ri, cj, rj, sigma, flip, ka, kb)) = &compat_witnesses[k] {
            if !first { writeln!(s, ",").unwrap(); }
            first = false;
            write!(s, "    {{\"k\": {}, \"total_common\": {}, \"ci\": {}, \"ri\": {}, \"cj\": {}, \"rj\": {}, \"sigma\": {:?}, \"flip\": {}, \"a\": {:?}, \"b\": {:?}}}",
                k, k + 7, ci, ri, cj, rj, sigma, flip, ka, kb).unwrap();
        }
    }
    writeln!(s, "\n  ]").unwrap();
    writeln!(s, "}}").unwrap();
    std::fs::write("kts15_results.json", s)
}

fn main() {
    let t_start = Instant::now();
    let (_, _, t0) = make_template(0);
    let (_, _, t1) = make_template(1);
    let auts0 = template_auts(0);
    let auts1 = template_auts(1);
    println!("Template aut counts: C10={}, C6+C4={}", auts0.len(), auts1.len());

    let mut seen: BTreeMap<Kts, (usize, usize)> = BTreeMap::new();
    let raw0 = enumerate_from_template(0, &t0, &t1, &auts0, &auts1, &mut seen);
    println!("Template 0 (C10): raw={} distinct_so_far={} ({:.2?})", raw0, seen.len(), t_start.elapsed());
    let raw1 = enumerate_from_template(1, &t0, &t1, &auts0, &auts1, &mut seen);
    println!("Template 1 (C6+C4): raw={} total_distinct={} ({:.2?})", raw1, seen.len(), t_start.elapsed());

    // Classify underlying STS(15) and point orbits
    let mut sts_reps: Vec<Vec<Triple>> = Vec::new();
    let mut sts_auts: Vec<usize> = Vec::new();
    let mut classes: Vec<(Kts, usize, usize, usize, Vec<u8>)> = Vec::new();
    for (k, (aut_kts, raw_hits)) in &seen {
        assert!(verify_kts(k));
        let blks = kts_blocks(k);
        let mut sts_id = None;
        for (idx, rep) in sts_reps.iter().enumerate() {
            if sts_isomorphic(&blks, rep) {
                sts_id = Some(idx);
                break;
            }
        }
        let sid = match sts_id {
            Some(x) => x,
            None => {
                let a = sts_aut_count(&blks);
                sts_reps.push(blks);
                sts_auts.push(a);
                sts_reps.len() - 1
            }
        };
        let (orbits, aut_check) = kts_aut_orbits(k, &t0, &t1, &auts0, &auts1);
        assert_eq!(*aut_kts, aut_check);
        println!("KTS #{}: STS_grp={} |Aut(STS)|={} |Aut(KTS)|={} raw_hits={} orbit_reps={:?}",
            classes.len(), sid, sts_auts[sid], aut_kts, raw_hits, orbits);
        classes.push((*k, *aut_kts, sts_auts[sid], sid, orbits));
    }
    println!("Total distinct KTS(15): {}, distinct resolvable STS(15): {}", classes.len(), sts_reps.len());

    // Build all rooted KTS(15)
    let (to_id, _from_id) = slot_table();
    let mut rooted: Vec<RootedKts> = Vec::new();
    for (ci, (k, _, _, _, orbits)) in classes.iter().enumerate() {
        for &r in orbits {
            rooted.push(make_rooted(ci, r, k, &to_id));
        }
    }
    println!("Total orbit-representative rooted KTS(15): {}", rooted.len());

    // Precompute all 16 flip indices for each 3-bit pattern (pos a < b < c in 0..7, target diff 3 bits)
    let perms7 = all_perms_7();
    let mut flip_lists: Vec<[[u8; 16]; 8]> = vec![[[0u8; 16]; 8]; 35];
    for p in 0..7u8 {
        for q in (p + 1)..7u8 {
            for r in (q + 1)..7u8 {
                let sid = to_id[p as usize][q as usize][r as usize] as usize;
                for diff in 0..8u8 {
                    let dp = (diff >> 2) & 1;
                    let dq = (diff >> 1) & 1;
                    let dr = diff & 1;
                    let mut idx = 0;
                    for f in 0..128u8 {
                        if ((f >> p) & 1) == dp && ((f >> q) & 1) == dq && ((f >> r) & 1) == dr {
                            flip_lists[sid][diff as usize][idx] = f;
                            idx += 1;
                        }
                    }
                    assert_eq!(idx, 16);
                }
            }
        }
    }

    let t_scan = Instant::now();
    let mut all_mask: u32 = 0;
    let mut compat_mask: u32 = 0;
    let mut witnesses: Vec<Option<(usize, u8, usize, u8, [u8; 7], u8, Kts, Kts)>> = vec![None; 29];
    let mut compat_witnesses: Vec<Option<(usize, u8, usize, u8, [u8; 7], u8, Kts, Kts)>> = vec![None; 29];
    let mut pair_masks: BTreeMap<(usize, usize), u32> = BTreeMap::new();
    let mut total_pairs_checked = 0u64;
    let mut total_g_checked = 0u64;

    // Cross-check fast counter against direct apply_flower_perm on first pair, first 20 sigmas!
    for i in 0..rooted.len() {
        let a = &rooted[i];
        for j in i..rooted.len() {
            let b = &rooted[j];
            total_pairs_checked += 1;
            let mut local_mask: u32 = 0;
            for (si, sigma) in perms7.iter().enumerate() {
                let mut cnt = [0u8; 128];
                for &(p, q, r, bp, bq, br) in &b.triples {
                    let mut x = (sigma[p as usize], bp);
                    let mut y = (sigma[q as usize], bq);
                    let mut z = (sigma[r as usize], br);
                    if x.0 > y.0 { std::mem::swap(&mut x, &mut y); }
                    if y.0 > z.0 { std::mem::swap(&mut y, &mut z); }
                    if x.0 > y.0 { std::mem::swap(&mut x, &mut y); }
                    let sid = to_id[x.0 as usize][y.0 as usize][z.0 as usize] as usize;
                    let bcode = (x.1 << 2) | (y.1 << 1) | z.1;
                    for &acode in &a.by_slot[sid] {
                        let diff = (bcode ^ acode) as usize;
                        let fl = &flip_lists[sid][diff];
                        for &f in fl {
                            cnt[f as usize] += 1;
                        }
                    }
                }
                if i == 0 && j == 0 && si < 5 {
                    for f in 0..128u8 {
                        let gb = apply_flower_perm(&b.kts, sigma, f);
                        let exact = count_common_triples(&a.kts, &gb);
                        assert_eq!(exact, cnt[f as usize] as usize + 7, "Mismatch at si={} f={}", si, f);
                    }
                }
                total_g_checked += 128;
                for f in 0..128u8 {
                    let kv = cnt[f as usize] as usize;
                    debug_assert!(kv <= 28);
                    let bit = 1u32 << kv;
                    local_mask |= bit;
                    if (all_mask & bit) == 0 {
                        let gb = apply_flower_perm(&b.kts, sigma, f);
                        assert_eq!(count_common_triples(&a.kts, &gb), kv + 7);
                        assert!(verify_kts(&a.kts) && verify_kts(&gb));
                        all_mask |= bit;
                        witnesses[kv] = Some((a.class_idx, a.root_pt, b.class_idx, b.root_pt, *sigma, f, a.kts, gb));
                    }
                    if (compat_mask & bit) == 0 {
                        let gb = apply_flower_perm(&b.kts, sigma, f);
                        if check_res_compatible(&a.kts, &gb) {
                            assert_eq!(count_common_triples(&a.kts, &gb), kv + 7);
                            compat_mask |= bit;
                            compat_witnesses[kv] = Some((a.class_idx, a.root_pt, b.class_idx, b.root_pt, *sigma, f, a.kts, gb));
                        }
                    }
                }
            }
            let key = (a.class_idx.min(b.class_idx), a.class_idx.max(b.class_idx));
            *pair_masks.entry(key).or_insert(0) |= local_mask;
        }
    }

    let ach: Vec<usize> = (0..=28).filter(|&k| (all_mask >> k) & 1 != 0).collect();
    let miss: Vec<usize> = (0..=28).filter(|&k| (all_mask >> k) & 1 == 0).collect();
    let cach: Vec<usize> = (0..=28).filter(|&k| (compat_mask >> k) & 1 != 0).collect();
    let cmiss: Vec<usize> = (0..=28).filter(|&k| (compat_mask >> k) & 1 == 0).collect();
    println!("Scan done in {:.2?}: {} rooted pairs, {} (K1,K2,g) triples checked", t_scan.elapsed(), total_pairs_checked, total_g_checked);
    println!("EXACT KTS(15) flower spectrum k (total common = k+7):");
    println!("  ACHIEVABLE ({}): {:?}", ach.len(), ach);
    println!("  IMPOSSIBLE ({}): {:?}", miss.len(), miss);
    println!("Resolution-compatible sub-spectrum k:");
    println!("  ACHIEVABLE ({}): {:?}", cach.len(), cach);
    println!("  IMPOSSIBLE ({}): {:?}", cmiss.len(), cmiss);
    for ((i, j), m) in &pair_masks {
        let ks: Vec<usize> = (0..=28).filter(|&k| (m >> k) & 1 != 0).collect();
        println!("  pair ({}, {}): {:?}", i, j, ks);
    }
    write_json_and_summary(&classes, all_mask, compat_mask, &witnesses, &compat_witnesses, &pair_masks).unwrap();
    println!("Wrote kts15_results.json. Total elapsed: {:.2?}", t_start.elapsed());
}
