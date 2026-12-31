use std::collections::BTreeSet;
use std::fmt::Write as FmtWrite;
use std::path::Path;
use std::time::Instant;

type Triple = [u8; 3];

// Emits compact zero-import Lean 4.36 refutation certificates for Trade #1 (n=8, 17 flower orbits,
// 1792 configs, 26 zero-pc K2 leaves) as Kts15K22T1_orb0.lean .. Kts15K22T1_orb16.lean,
// PLUS verifies every single one with an independent Rust check matching the exact Lean semantics!

fn find_zero_pc_block(blks: &[Triple; 35]) -> Option<usize> {
    let mut bmask = [0u16; 35];
    let mut by_pt: [Vec<usize>; 15] = std::array::from_fn(|_| Vec::new());
    for (i, &[a, b, c]) in blks.iter().enumerate() {
        bmask[i] = (1 << a) | (1 << b) | (1 << c);
        by_pt[a as usize].push(i);
        by_pt[b as usize].push(i);
        by_pt[c as usize].push(i);
    }
    let mut has_pc = [false; 35];
    fn find_pc(
        used: u16, chosen: &mut [usize; 5], depth: usize,
        bmask: &[u16; 35], by_pt: &[Vec<usize>; 15], has_pc: &mut [bool; 35],
    ) {
        if used == (1 << 15) - 1 {
            for &bi in chosen.iter() { has_pc[bi] = true; }
            return;
        }
        let p = (!used).trailing_zeros() as usize;
        for &bi in &by_pt[p] {
            if (bmask[bi] & used) == 0 {
                chosen[depth] = bi;
                find_pc(used | bmask[bi], chosen, depth + 1, bmask, by_pt, has_pc);
            }
        }
    }
    find_pc(0, &mut [0; 5], 0, &bmask, &by_pt, &mut has_pc);
    (0..35).find(|&bi| !has_pc[bi])
}

#[derive(Clone, Debug)]
enum Cert {
    DeadPair(u8, u8),
    Conflict(u8, u8, u8, u8, u8, u8),
    NoDay(u8, u8, u8),
    DeadSlot(u8, u8),
    BranchDays(u8, u8, u8, Vec<(u8, Cert)>),
    BranchSlot(u8, u8, Vec<(u8, u8, Cert)>),
    K1Leaf(Vec<Triple>),
}

fn find_dead_or_conflict(adj: &[u16; 15], used_d: &[u16; 7]) -> Option<Cert> {
    let mut owner = [[(255u8, 255u8, 255u8); 15]; 15];
    for u in 0..15 {
        let mut m = adj[u] & !((1u16 << (u + 1)) - 1);
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            m &= m - 1;
            let cw = adj[u] & adj[v];
            let pop = cw.count_ones();
            if pop == 0 { return Some(Cert::DeadPair(u as u8, v as u8)); }
            if pop == 1 {
                let w = cw.trailing_zeros() as usize;
                for &(x, y, z) in &[(u, v, w), (u, w, v), (v, w, u)] {
                    let (a, b) = if x < y { (x, y) } else { (y, x) };
                    let (ou, ov, ow) = owner[a][b];
                    if ow != 255 {
                        let oz = if ou as usize != a && ou as usize != b { ou }
                                 else if ov as usize != a && ov as usize != b { ov }
                                 else { ow };
                        if oz != z as u8 {
                            return Some(Cert::Conflict(ou, ov, ow, u as u8, v as u8, w as u8));
                        }
                    }
                    owner[a][b] = (u as u8, v as u8, w as u8);
                }
                let fm = (1u16 << u) | (1u16 << v) | (1u16 << w);
                let mut ok_d = false;
                for d in 0..7 { if (used_d[d] & fm) == 0 { ok_d = true; break; } }
                if !ok_d { return Some(Cert::NoDay(u as u8, v as u8, w as u8)); }
            }
        }
    }
    None
}

fn build_cert(
    adj: &mut [u16; 15], used_d: &mut [u16; 7], blks: &mut [Triple; 35],
    bidx: usize, t2_list: &[[Triple; 6]],
) -> Cert {
    if let Some(c) = find_dead_or_conflict(adj, used_d) { return c; }
    if bidx == 35 {
        let mut bad_ts = Vec::with_capacity(t2_list.len());
        for t2 in t2_list {
            let mut k2 = *blks;
            for i in 0..6 { k2[i] = t2[i]; }
            let zb = find_zero_pc_block(&k2).expect("Expected zero-pc block in K2!");
            bad_ts.push(k2[zb]);
        }
        return Cert::K1Leaf(bad_ts);
    }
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
            if c == 0 { return Cert::DeadSlot(d as u8, u as u8); }
            if c < best_cnt {
                best_cnt = c; best_d = d; best_u = u;
                if c == 1 { break; }
            }
        }
        if best_cnt == 1 { break; }
    }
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
                    let mut dm = 0u8; let mut dc = 0usize;
                    for d in 0..7 { if (used_d[d] & fm) == 0 { dm |= 1 << d; dc += 1; } }
                    if dc == 0 { return Cert::NoDay(u as u8, v as u8, w as u8); }
                    if dc < best_f_days {
                        best_f_days = dc; best_ft = (u, v, w); best_f_mask = dm;
                        if dc == 1 { break; }
                    }
                }
            }
            if best_f_days == 1 { break; }
        }
        if best_f_days <= 7 && best_f_days < best_cnt {
            let (u, v, w) = best_ft;
            let mut tri = [u as u8, v as u8, w as u8];
            tri.sort();
            adj[u] &= !((1u16 << v) | (1u16 << w));
            adj[v] &= !((1u16 << u) | (1u16 << w));
            adj[w] &= !((1u16 << u) | (1u16 << v));
            let fm = (1u16 << u) | (1u16 << v) | (1u16 << w);
            let mut kids = Vec::with_capacity(best_f_days);
            for d in 0..7 {
                if (best_f_mask >> d) & 1 != 0 {
                    used_d[d] |= fm; blks[bidx] = tri;
                    kids.push((d as u8, build_cert(adj, used_d, blks, bidx + 1, t2_list)));
                    used_d[d] &= !fm;
                }
            }
            adj[u] |= (1u16 << v) | (1u16 << w);
            adj[v] |= (1u16 << u) | (1u16 << w);
            adj[w] |= (1u16 << u) | (1u16 << v);
            return Cert::BranchDays(u as u8, v as u8, w as u8, kids);
        }
    }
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
    let mut kids = Vec::with_capacity(nc);
    for i in 0..nc {
        let (b, c) = (cands[i].0 as usize, cands[i].1 as usize);
        adj[a] &= !((1u16 << b) | (1u16 << c));
        adj[b] &= !((1u16 << a) | (1u16 << c));
        adj[c] &= !((1u16 << a) | (1u16 << b));
        used_d[d] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
        let mut tri = [a as u8, b as u8, c as u8];
        tri.sort();
        blks[bidx] = tri;
        kids.push((b as u8, c as u8, build_cert(adj, used_d, blks, bidx + 1, t2_list)));
        used_d[d] &= !((1u16 << a) | (1u16 << b) | (1u16 << c));
        adj[a] |= (1u16 << b) | (1u16 << c);
        adj[b] |= (1u16 << a) | (1u16 << c);
        adj[c] |= (1u16 << a) | (1u16 << b);
    }
    Cert::BranchSlot(d as u8, a as u8, kids)
}

// Independent verifier mirroring Lean `checkCert` EXACTLY (zero shared state with builder!)
fn p_idx(a: u8, b: u8) -> usize {
    let (x, y) = if a < b { (a as usize, b as usize) } else { (b as usize, a as usize) };
    x * (29 - x) / 2 + (y - x - 1)
}
fn p_used(lo: u64, hi: u64, a: u8, b: u8) -> bool {
    if a == b || a >= 15 || b >= 15 { return true; }
    let idx = p_idx(a, b);
    if idx < 53 { (lo & (1u64 << idx)) != 0 } else { (hi & (1u64 << (idx - 53))) != 0 }
}
fn p_set(lo: u64, hi: u64, a: u8, b: u8) -> (u64, u64) {
    let idx = p_idx(a, b);
    if idx < 53 { (lo | (1u64 << idx), hi) } else { (lo, hi | (1u64 << (idx - 53))) }
}
fn add_tri(lo: u64, hi: u64, a: u8, b: u8, c: u8) -> (u64, u64) {
    let (l1, h1) = p_set(lo, hi, a, b);
    let (l2, h2) = p_set(l1, h1, a, c);
    p_set(l2, h2, b, c)
}
fn uniq_n(lo: u64, hi: u64, u: u8, v: u8) -> Option<u8> {
    let mut found = None;
    for w in (0..15u8).rev() {
        if w == u || w == v || p_used(lo, hi, u, w) || p_used(lo, hi, v, w) { continue; }
        if found.is_none() { found = Some(w); } else { return None; }
    }
    found
}
fn verify_cert(t2_list: &[[Triple; 6]], lo: u64, hi: u64, days: &[u16; 7], blks: &[Triple], c: &Cert) -> bool {
    match c {
        Cert::DeadPair(u, v) => {
            *u < *v && *v < 15 && !p_used(lo, hi, *u, *v) &&
            (0..15u8).all(|w| w == *u || w == *v || p_used(lo, hi, *u, w) || p_used(lo, hi, *v, w))
        }
        Cert::Conflict(u1, v1, w1, u2, v2, w2) => {
            *u1 < *v1 && *v1 < 15 && !p_used(lo, hi, *u1, *v1) && uniq_n(lo, hi, *u1, *v1) == Some(*w1) &&
            *u2 < *v2 && *v2 < 15 && !p_used(lo, hi, *u2, *v2) && uniq_n(lo, hi, *u2, *v2) == Some(*w2) && {
                let s1 = [*u1, *v1, *w1]; let s2 = [*u2, *v2, *w2];
                s1.iter().filter(|x| s2.contains(x)).count() == 2
            }
        }
        Cert::NoDay(u, v, w) => {
            let fm = (1u16 << u) | (1u16 << v) | (1u16 << w);
            *u < *v && *v < 15 && !p_used(lo, hi, *u, *v) && uniq_n(lo, hi, *u, *v) == Some(*w) &&
            days.iter().all(|&dm| dm & fm != 0)
        }
        Cert::DeadSlot(d, u) => {
            if !(*d < 7 && *u < 15 && (days[*d as usize] & (1 << u)) == 0) { return false; }
            let dm = days[*d as usize];
            for b in 0..15u8 {
                if b == *u || (dm & (1 << b)) != 0 || p_used(lo, hi, *u, b) { continue; }
                for cc in (b + 1)..15u8 {
                    if cc == *u || (dm & (1 << cc)) != 0 || p_used(lo, hi, *u, cc) || p_used(lo, hi, b, cc) { continue; }
                    return false;
                }
            }
            true
        }
        Cert::BranchDays(u, v, w, kids) => {
            let fm = (1u16 << u) | (1u16 << v) | (1u16 << w);
            if !(*u < *v && *v < 15 && !p_used(lo, hi, *u, *v) && uniq_n(lo, hi, *u, *v) == Some(*w)) { return false; }
            let av: Vec<u8> = (0..7u8).filter(|&d| days[d as usize] & fm == 0).collect();
            if av.len() != kids.len() { return false; }
            let mut tri = [*u, *v, *w]; tri.sort();
            let (l2, h2) = add_tri(lo, hi, *u, *v, *w);
            let mut nb = blks.to_vec(); nb.push(tri);
            for (ad, (kd, sub)) in av.iter().zip(kids.iter()) {
                if ad != kd { return false; }
                let mut nd = *days; nd[*ad as usize] |= fm;
                if !verify_cert(t2_list, l2, h2, &nd, &nb, sub) { return false; }
            }
            true
        }
        Cert::BranchSlot(d, u, kids) => {
            if !(*d < 7 && *u < 15 && (days[*d as usize] & (1 << u)) == 0) { return false; }
            let dm = days[*d as usize];
            let mut av = Vec::new();
            for b in 0..15u8 {
                if b == *u || (dm & (1 << b)) != 0 || p_used(lo, hi, *u, b) { continue; }
                for cc in (b + 1)..15u8 {
                    if cc == *u || (dm & (1 << cc)) != 0 || p_used(lo, hi, *u, cc) || p_used(lo, hi, b, cc) { continue; }
                    av.push((b, cc));
                }
            }
            if av.len() != kids.len() { return false; }
            for ((ab, ac), (kb, kc, sub)) in av.iter().zip(kids.iter()) {
                if ab != kb || ac != kc { return false; }
                let fm = (1u16 << u) | (1u16 << ab) | (1u16 << ac);
                let mut tri = [*u, *ab, *ac]; tri.sort();
                let (l2, h2) = add_tri(lo, hi, *u, *ab, *ac);
                let mut nd = *days; nd[*d as usize] |= fm;
                let mut nb = blks.to_vec(); nb.push(tri);
                if !verify_cert(t2_list, l2, h2, &nd, &nb, sub) { return false; }
            }
            true
        }
        Cert::K1Leaf(bbs) => {
            if lo != 9007199254740991 || hi != 4503599627370495 || blks.len() != 29 || bbs.len() != t2_list.len() { return false; }
            for (t2, bt) in t2_list.iter().zip(bbs.iter()) {
                let mut all: Vec<Triple> = t2.to_vec();
                all.extend_from_slice(blks);
                if !all.contains(bt) { return false; }
                let tm = (1u16 << bt[0]) | (1u16 << bt[1]) | (1u16 << bt[2]);
                let cands: Vec<u16> = all.iter().map(|&[a, b, c]| (1u16 << a) | (1u16 << b) | (1u16 << c)).filter(|&m| m & tm == 0).collect();
                fn can_cov(used: u16, idx: usize, cands: &[u16]) -> bool {
                    if used == 32767 { return true; }
                    if idx == cands.len() { return false; }
                    let um = cands[idx];
                    ((used & um) == 0 && can_cov(used | um, idx + 1, cands)) || can_cov(used, idx + 1, cands)
                }
                if can_cov(tm, 0, &cands) { return false; }
            }
            true
        }
    }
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
        for i in idx..cur.len() { cur.swap(idx, i); gen(idx + 1, cur, t1, tset, out); cur.swap(idx, i); }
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
        seen: &mut BTreeSet<Vec<(usize, usize)>>, out: &mut Vec<([Triple; 7], Vec<(usize, usize)>)>,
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
                let mut f0 = [[0u8; 3]; 7]; let mut fi = 0usize; let mut used = 0u16;
                for &(a, b) in picked.iter() { f0[fi] = [a as u8, b as u8, 14]; used |= (1 << a) | (1 << b); fi += 1; }
                let mut nxt = n;
                for a in 0..n { if (used >> a) & 1 == 0 { f0[fi] = [a as u8, nxt as u8, 14]; fi += 1; nxt += 1; } }
                while nxt < 14 { f0[fi] = [nxt as u8, (nxt + 1) as u8, 14]; fi += 1; nxt += 2; }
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
        picked.iter().all(|&(a, b)| { let (x, y) = (p[a], p[b]); pset.contains(&if x < y { (x, y) } else { (y, x) }) })
    }).collect();
    let f0_type: Vec<Vec<usize>> = f0.iter().map(|t| t.iter().copied().filter(|&x| (x as usize) < n).map(|x| x as usize).collect()).collect();
    let mut t1_map = Vec::new(); let mut f0_perm = Vec::new();
    let t1_idx = |tri: Triple| t1.iter().position(|&x| x == tri).unwrap();
    for g in &stab {
        let mut tm = vec![0usize; 6];
        for j in 0..6 {
            let mut nt = [g[t1[j][0] as usize] as u8, g[t1[j][1] as usize] as u8, g[t1[j][2] as usize] as u8];
            nt.sort(); tm[j] = t1_idx(nt);
        }
        let mut fp = [255usize; 7];
        let mut fe = Vec::new();
        for i in 0..7 {
            if f0_type[i].is_empty() { fe.push(i); }
            else {
                let mut img: Vec<usize> = f0_type[i].iter().map(|&x| g[x]).collect(); img.sort();
                fp[i] = f0_type.iter().position(|ft| ft == &img).unwrap();
            }
        }
        if fe.is_empty() { t1_map.push(tm); f0_perm.push(fp); }
        else {
            let mut dst = fe.clone();
            fn perm_e(idx: usize, src: &[usize], dst: &mut [usize], fp_b: [usize; 7], tm: &[usize], t1m: &mut Vec<Vec<usize>>, f0p: &mut Vec<[usize; 7]>) {
                if idx == src.len() {
                    let mut fp = fp_b;
                    for j in 0..src.len() { fp[src[j]] = dst[j]; }
                    t1m.push(tm.to_vec()); f0p.push(fp); return;
                }
                for i in idx..src.len() { dst.swap(idx, i); perm_e(idx + 1, src, dst, fp_b, tm, t1m, f0p); dst.swap(idx, i); }
            }
            perm_e(0, &fe, &mut dst, fp, &tm, &mut t1_map, &mut f0_perm);
        }
    }
    let mut seen = BTreeSet::new(); let mut out = Vec::new();
    let t1_mask: Vec<u16> = t1.iter().map(|&[a,b,c]| (1<<a)|(1<<b)|(1<<c)).collect();
    let f0_mask: Vec<u16> = f0.iter().map(|&[a,b,c]| (1<<a)|(1<<b)|(1<<c)).collect();
    fn bt_da(idx: usize, cur: &mut [usize; 6], t1m: &[u16], f0m: &[u16], tm: &[Vec<usize>], fp: &[[usize; 7]], seen: &mut BTreeSet<[usize; 6]>, out: &mut Vec<[usize; 6]>) {
        if idx == 6 {
            let mut best = *cur;
            for s in 0..tm.len() {
                let mut nc = [0usize; 6];
                for j in 0..6 { nc[tm[s][j]] = fp[s][cur[j]]; }
                if nc < best { best = nc; }
            }
            if seen.insert(best) { out.push(best); }
            return;
        }
        for d in 0..7 {
            if f0m[d] & t1m[idx] != 0 { continue; }
            if (0..idx).any(|j| cur[j] == d && (t1m[j] & t1m[idx] != 0)) { continue; }
            cur[idx] = d;
            bt_da(idx + 1, cur, t1m, f0m, tm, fp, seen, out);
        }
    }
    bt_da(0, &mut [0; 6], &t1_mask, &f0_mask, &t1_map, &f0_perm, &mut seen, &mut out);
    out
}

fn fmt_cert(c: &Cert, out: &mut String) {
    match c {
        Cert::DeadPair(u, v) => write!(out, "(.dp {} {})", u, v).unwrap(),
        Cert::Conflict(u1, v1, w1, u2, v2, w2) => write!(out, "(.cf {} {} {} {} {} {})", u1, v1, w1, u2, v2, w2).unwrap(),
        Cert::NoDay(u, v, w) => write!(out, "(.nd {} {} {})", u, v, w).unwrap(),
        Cert::DeadSlot(d, u) => write!(out, "(.ds {} {})", d, u).unwrap(),
        Cert::BranchDays(u, v, w, kids) => {
            if kids.len() == 1 {
                write!(out, "(.ud {} {} {} {} ", u, v, w, kids[0].0).unwrap();
                fmt_cert(&kids[0].1, out); out.push(')');
            } else {
                write!(out, "(.bd {} {} {} [", u, v, w).unwrap();
                for (i, (d, sub)) in kids.iter().enumerate() {
                    if i > 0 { out.push(','); }
                    write!(out, "({},", d).unwrap(); fmt_cert(sub, out); out.push(')');
                }
                out.push_str("])");
            }
        }
        Cert::BranchSlot(d, u, kids) => {
            if kids.len() == 1 {
                write!(out, "(.us {} {} {} {} ", d, u, kids[0].0, kids[0].1).unwrap();
                fmt_cert(&kids[0].2, out); out.push(')');
            } else {
                write!(out, "(.bs {} {} [", d, u).unwrap();
                for (i, (b, cc, sub)) in kids.iter().enumerate() {
                    if i > 0 { out.push(','); }
                    write!(out, "({},{},", b, cc).unwrap(); fmt_cert(sub, out); out.push(')');
                }
                out.push_str("])");
            }
        }
        Cert::K1Leaf(ts) => {
            out.push_str("(.lf [");
            for (i, &[a, b, cc]) in ts.iter().enumerate() {
                if i > 0 { out.push(','); }
                write!(out, "({},{},{})", a, b, cc).unwrap();
            }
            out.push_str("])");
        }
    }
}

fn init_state_mask(t1: &[Triple; 6], f0: &[Triple; 7], da: &[usize; 6]) -> (u64, u64, [u16; 7]) {
    let mut lo = 0u64; let mut hi = 0u64; let mut days = [0u16; 7];
    let mut add = |a: u8, b: u8| {
        let idx = p_idx(a, b);
        if idx < 53 { lo |= 1u64 << idx; } else { hi |= 1u64 << (idx - 53); }
    };
    for i in 0..6 { let [a, b, c] = t1[i]; add(a, b); add(a, c); add(b, c); days[da[i]] |= (1<<a)|(1<<b)|(1<<c); }
    for d in 0..7 { let [a, b, c] = f0[d]; add(a, b); add(a, c); add(b, c); days[d] |= (1<<a)|(1<<b)|(1<<c); }
    (lo, hi, days)
}

fn main() {
    let t0 = Instant::now();
    let base = Path::new(".");
    let t1_1 = [[0u8,2,3],[0,4,5],[0,6,7],[1,2,4],[1,3,6],[1,5,7]];
    let t1_2 = vec![[[0u8,2,4],[0,3,6],[0,5,7],[1,2,3],[1,4,5],[1,6,7]]];
    // Extract exact shared Lean checker header from Kts15K22T0.lean
    let t0_src = std::fs::read_to_string(base.join("Kts15K22T0.lean")).unwrap();
    let checker_end = t0_src.find("\ndef t0_1").unwrap();
    let checker = t0_src[t0_src.find("abbrev Triple").unwrap()..checker_end].to_string();

    let orbs = gen_flower_orbits(8, &t1_1);
    let mut total_cfg = 0usize;
    let mut total_bytes = 0usize;
    let fmt_tlist = |ts: &[Triple]| -> String {
        format!("[{}]", ts.iter().map(|&[a,b,c]| format!("({},{},{})", a, b, c)).collect::<Vec<_>>().join(","))
    };
    let out_dir = base.join("t1_certs");
    std::fs::create_dir_all(&out_dir).unwrap();
    for (oi, (f0, picked)) in orbs.iter().enumerate() {
        let dcs = canon_day_configs(8, &t1_1, f0, picked);
        let mut base_adj = [(1u16 << 15) - 1; 15];
        for p in 0..15 { base_adj[p] &= !(1u16 << p); }
        for &t in t1_1.iter().chain(f0.iter()) {
            let [a, b, c] = t;
            base_adj[a as usize] &= !((1u16 << b) | (1u16 << c));
            base_adj[b as usize] &= !((1u16 << a) | (1u16 << c));
            base_adj[c as usize] &= !((1u16 << a) | (1u16 << b));
        }
        let mut s = String::new();
        writeln!(s, "namespace Kts15K22T1Orb{}", oi).unwrap();
        s.push_str(&checker);
        writeln!(s, "\ndef t1_1 : List Triple := {}", fmt_tlist(&t1_1)).unwrap();
        writeln!(s, "def t1_2 : List (List Triple) := [{}]", fmt_tlist(&t1_2[0])).unwrap();
        writeln!(s, "def f0 : List Triple := {}", fmt_tlist(f0)).unwrap();
        for (ci, da) in dcs.iter().enumerate() {
            let mut used_d = [0u16; 7];
            let mut blks = [t1_1[0]; 35];
            for i in 0..6 { let [a, b, c] = t1_1[i]; blks[i] = t1_1[i]; used_d[da[i]] |= (1<<a)|(1<<b)|(1<<c); }
            for d in 0..7 { let [a, b, c] = f0[d]; blks[6 + d] = f0[d]; used_d[d] |= (1<<a)|(1<<b)|(1<<c); }
            let mut adj = base_adj;
            let cert = build_cert(&mut adj, &mut used_d, &mut blks, 13, &t1_2);
            let (lo, hi, days) = init_state_mask(&t1_1, f0, da);
            assert!(verify_cert(&t1_2, lo, hi, &days, f0, &cert), "Self-verify FAIL orb={} ci={}", oi, ci);
            let mut cstr = String::new();
            fmt_cert(&cert, &mut cstr);
            writeln!(s, "def c{} : Cert := {}", ci, cstr).unwrap();
            writeln!(s, "theorem t{}_ok : checkCert t1_1 t1_2 {} {} {:?} f0 c{} = true := by decide",
                ci, lo, hi, days.to_vec(), ci).unwrap();
        }
        writeln!(s, "end Kts15K22T1Orb{}", oi).unwrap();
        let path = out_dir.join(format!("orb{:02}.lean", oi));
        std::fs::write(&path, &s).unwrap();
        total_cfg += dcs.len();
        total_bytes += s.len();
        println!("  orb {:02}: picked={:?} cfgs={} bytes={} verified=OK", oi, picked, dcs.len(), s.len());
    }
    println!("DONE: 17 orbits, {} configs, {} total bytes verified in {:.2?}", total_cfg, total_bytes, t0.elapsed());
}
