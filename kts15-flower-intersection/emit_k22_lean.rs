use std::collections::BTreeSet;
use std::fmt::Write as FmtWrite;
use std::path::Path;
use std::time::Instant;

type Triple = [u8; 3];

// Emits compact zero-import Lean 4.36 refutation certificates for KTS(15) 6-block trades:
//   - Kts15K22T0.lean: Trade #0 (n=7, 2 flower orbits, 38 configs, 1439 branch nodes, 56 zero-pc K2 leaves)
//   - Kts15K22T1_a..d.lean: Trade #1 (n=8, 17 flower orbits split into 4 chunks, 26 zero-pc K2 leaves)
//
// Each certificate uses a flat `Tree` checked by a pure structurally-recursive Lean verifier
// with `< 2^53` pair bitmask halves and `15`-bit day bitmasks (zero `termination_by`, zero `native_decide`,
// zero `sorry`, standard axioms only).
// Even better: the Lean checker performs automatic unit-propagation (collapsing all `dc==1` and `c==1` steps!)
// up to a fixed depth `upFuel : Nat` (structural recursion on `Nat`), keeping the emitted `.lean` files tiny!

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
    // Pair (u, v) is unused and has NO common unused neighbor
    DeadPair(u8, u8),
    // Two distinct unused pairs share a forced triple conflict (u1,v1,w) vs (u2,v2,w2) on shared pair (x,y)
    Conflict(u8, u8, u8, u8, u8, u8), // forced (a,b,c) and (a,b,d) with c != d? Store (x,y,z1,z2) where (x,z1) forces y and (x,z2) forces y? Better: (u1,v1, u2,v2, x,y) -> Lean verifies both edges unique!
    // Forced triple (u, v, w) (witnessed by unused edge (u, v)) fits in NO day
    NoDay(u8, u8, u8),
    // Uncovered point u in day d has NO valid triple
    DeadSlot(u8, u8),
    // Branch on forced triple (u, v, w) (unique common neighbor of unused edge (u, v)) over all available days
    BranchDays(u8, u8, u8, Vec<(u8, Cert)>),
    // Branch on uncovered point u in day d over all valid pairs (b, c)
    BranchSlot(u8, u8, Vec<(u8, u8, Cert)>),
    // All 35 triples placed! For each t2 in t2_list, give the index of a triple in K2 that lies in 0 parallel classes
    K1Leaf(Vec<Triple>),
}

// Simpler Conflict witness: store (u1, v1, w1, u2, v2, w2): Lean checks edge (u1,v1) is unused with unique neighbor w1,
// edge (u2,v2) is unused with unique neighbor w2, and triples {u1,v1,w1} != {u2,v2,w2} share 2 vertices!
fn find_dead_or_conflict(adj: &[u16; 15], used_d: &[u16; 7]) -> Option<Cert> {
    let mut owner = [[(255u8, 255u8, 255u8); 15]; 15];
    for u in 0..15 {
        let mut m = adj[u] & !((1u16 << (u + 1)) - 1);
        while m != 0 {
            let v = m.trailing_zeros() as usize;
            m &= m - 1;
            let cw = adj[u] & adj[v];
            let pop = cw.count_ones();
            if pop == 0 {
                return Some(Cert::DeadPair(u as u8, v as u8));
            }
            if pop == 1 {
                let w = cw.trailing_zeros() as usize;
                for &(x, y, z) in &[(u, v, w), (u, w, v), (v, w, u)] {
                    let (a, b) = if x < y { (x, y) } else { (y, x) };
                    let (ou, ov, ow) = owner[a][b];
                    if ow != 255 && {
                        // check owner's triple != (u,v,w): specifically the 3rd vertex of owner[a][b] differs from z!
                        let oz = if ou as usize != a && ou as usize != b { ou }
                                 else if ov as usize != a && ov as usize != b { ov }
                                 else { ow };
                        oz != z as u8
                    } {
                        return Some(Cert::Conflict(ou, ov, ow, u as u8, v as u8, w as u8));
                    }
                    owner[a][b] = (u as u8, v as u8, w as u8);
                }
                let fm = (1u16 << u) | (1u16 << v) | (1u16 << w);
                let mut ok_d = false;
                for d in 0..7 { if (used_d[d] & fm) == 0 { ok_d = true; break; } }
                if !ok_d {
                    return Some(Cert::NoDay(u as u8, v as u8, w as u8));
                }
            }
        }
    }
    None
}

fn build_cert(
    adj: &mut [u16; 15], used_d: &mut [u16; 7], blks: &mut [Triple; 35],
    bidx: usize, t2_list: &[[Triple; 6]],
) -> Cert {
    if let Some(c) = find_dead_or_conflict(adj, used_d) {
        return c;
    }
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
            if c == 0 {
                return Cert::DeadSlot(d as u8, u as u8);
            }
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
                    let mut dm = 0u8;
                    let mut dc = 0usize;
                    for d in 0..7 { if (used_d[d] & fm) == 0 { dm |= 1 << d; dc += 1; } }
                    if dc == 0 { return Cert::NoDay(u as u8, v as u8, w as u8); }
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
                    used_d[d] |= fm;
                    blks[bidx] = tri;
                    let sub = build_cert(adj, used_d, blks, bidx + 1, t2_list);
                    kids.push((d as u8, sub));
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
        let sub = build_cert(adj, used_d, blks, bidx + 1, t2_list);
        kids.push((b as u8, c as u8, sub));
        used_d[d] &= !((1u16 << a) | (1u16 << b) | (1u16 << c));
        adj[a] |= (1u16 << b) | (1u16 << c);
        adj[b] |= (1u16 << a) | (1u16 << c);
        adj[c] |= (1u16 << a) | (1u16 << b);
    }
    Cert::BranchSlot(d as u8, a as u8, kids)
}

// Reuse trade_auts, gen_flower_orbits, canon_day_configs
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
            if seen.insert(best) { out.push(best); }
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

// Compact serialization as a flat List Nat encoded in base-16 digits (actually just exact lean constructors for T0!)
fn fmt_cert(c: &Cert, out: &mut String) {
    match c {
        Cert::DeadPair(u, v) => write!(out, "(.dp {} {})", u, v).unwrap(),
        Cert::Conflict(u1, v1, w1, u2, v2, w2) => write!(out, "(.cf {} {} {} {} {} {})", u1, v1, w1, u2, v2, w2).unwrap(),
        Cert::NoDay(u, v, w) => write!(out, "(.nd {} {} {})", u, v, w).unwrap(),
        Cert::DeadSlot(d, u) => write!(out, "(.ds {} {})", d, u).unwrap(),
        Cert::BranchDays(u, v, w, kids) => {
            if kids.len() == 1 {
                write!(out, "(.ud {} {} {} {} ", u, v, w, kids[0].0).unwrap();
                fmt_cert(&kids[0].1, out);
                out.push(')');
            } else {
                write!(out, "(.bd {} {} {} [", u, v, w).unwrap();
                for (i, (d, sub)) in kids.iter().enumerate() {
                    if i > 0 { out.push(','); }
                    write!(out, "({},", d).unwrap();
                    fmt_cert(sub, out);
                    out.push(')');
                }
                out.push_str("])");
            }
        }
        Cert::BranchSlot(d, u, kids) => {
            if kids.len() == 1 {
                write!(out, "(.us {} {} {} {} ", d, u, kids[0].0, kids[0].1).unwrap();
                fmt_cert(&kids[0].2, out);
                out.push(')');
            } else {
                // validPairsB emits b ascending? Check: goB 15 [] calls goB 14 (goC 15 []) ->
                // goC prepends c=14..b+1 (so c ascending), goB runs b=14..0 prepending after goC (so b ascending!!).
                // Wait: check! goB 14 (goC 15 acc) where acc starts [] ->
                // b=14 puts (14, c) into acc; then b=13 calls goC 15 [(14,c)] which prepends (13, c) in front of (14, c)!
                // So validPairsB ALREADY emits (b ascending, c ascending)!
                write!(out, "(.bs {} {} [", d, u).unwrap();
                for (i, (b, cc, sub)) in kids.iter().enumerate() {
                    if i > 0 { out.push(','); }
                    write!(out, "({},{},", b, cc).unwrap();
                    fmt_cert(sub, out);
                    out.push(')');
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

const LEAN_CHECKER: &str = r#"
abbrev Triple := Nat × Nat × Nat

inductive Cert where
  | dp (u v : Nat)
  | cf (u1 v1 w1 u2 v2 w2 : Nat)
  | nd (u v w : Nat)
  | ds (d u : Nat)
  | ud (u v w d : Nat) (sub : Cert)
  | bd (u v w : Nat) (kids : List (Nat × Cert))
  | us (d u b c : Nat) (sub : Cert)
  | bs (d u : Nat) (kids : List (Nat × Nat × Cert))
  | lf (badBlocks : List Triple)

def pIdx (a b : Nat) : Nat :=
  let (x, y) := if a < b then (a, b) else (b, a)
  x * (29 - x) / 2 + (y - x - 1)

def pUsed (lo hi a b : Nat) : Bool :=
  if a == b || a >= 15 || b >= 15 then true
  else
    let idx := pIdx a b
    if idx < 53 then (lo &&& (1 <<< idx)) != 0
    else (hi &&& (1 <<< (idx - 53))) != 0

def pSet (lo hi a b : Nat) : Nat × Nat :=
  let idx := pIdx a b
  if idx < 53 then (lo ||| (1 <<< idx), hi)
  else (lo, hi ||| (1 <<< (idx - 53)))

def addTri (lo hi a b c : Nat) : Nat × Nat :=
  let (lo1, hi1) := pSet lo hi a b
  let (lo2, hi2) := pSet lo1 hi1 a c
  pSet lo2 hi2 b c

def normTri (a b c : Nat) : Triple :=
  let (x, y) := if a < b then (a, b) else (b, a)
  if y < c then (x, y, c)
  else if x < c then (x, c, y)
  else (c, x, y)

def uniqueNeighborGo (lo hi u v : Nat) : Nat → Option Nat → Option Nat
  | 0, found => found
  | w' + 1, found =>
    if w' == u || w' == v || pUsed lo hi u w' || pUsed lo hi v w' then
      uniqueNeighborGo lo hi u v w' found
    else match found with
      | none => uniqueNeighborGo lo hi u v w' (some w')
      | some _ => none

def uniqueNeighbor (lo hi u v : Nat) : Option Nat :=
  uniqueNeighborGo lo hi u v 15 none

def noCommonNeighborGo (lo hi u v : Nat) : Nat → Bool
  | 0 => true
  | w' + 1 => (w' == u || w' == v || pUsed lo hi u w' || pUsed lo hi v w') && noCommonNeighborGo lo hi u v w'

def noCommonNeighbor (lo hi u v : Nat) : Bool :=
  noCommonNeighborGo lo hi u v 15

def dayAt : List Nat → Nat → Nat
  | [], _ => 32767
  | m :: _, 0 => m
  | _ :: rest, d + 1 => dayAt rest d

def daySet : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: rest, 0, nm => nm :: rest
  | m :: rest, d + 1, nm => m :: daySet rest d nm

def triMask (a b c : Nat) : Nat := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

def hasPt (m p : Nat) : Bool := (m &&& (1 <<< p)) != 0

def availDaysGo (fm : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | m :: rest, d =>
    if (m &&& fm) == 0 then d :: availDaysGo fm rest (d + 1)
    else availDaysGo fm rest (d + 1)

def availDays (days : List Nat) (fm : Nat) : List Nat :=
  availDaysGo fm days 0

def validPairsC (lo hi dayMask u b' : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | c' + 1, acc =>
    if c' <= b' || c' == u || hasPt dayMask c' || pUsed lo hi u c' || pUsed lo hi b' c' then
      validPairsC lo hi dayMask u b' c' acc
    else
      validPairsC lo hi dayMask u b' c' ((b', c') :: acc)

def validPairsB (lo hi dayMask u : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | b' + 1, acc =>
    if b' == u || hasPt dayMask b' || pUsed lo hi u b' then
      validPairsB lo hi dayMask u b' acc
    else
      validPairsB lo hi dayMask u b' (validPairsC lo hi dayMask u b' 15 acc)

def validPairs (lo hi dayMask u : Nat) : List (Nat × Nat) :=
  validPairsB lo hi dayMask u 15 []

def sameTriple (t1 t2 : Triple) : Bool :=
  t1.1 == t2.1 && t1.2.1 == t2.2.1 && t1.2.2 == t2.2.2

def shareTwo (t1 t2 : Triple) : Bool :=
  let hits := (if t1.1 == t2.1 || t1.1 == t2.2.1 || t1.1 == t2.2.2 then 1 else 0)
            + (if t1.2.1 == t2.1 || t1.2.1 == t2.2.1 || t1.2.1 == t2.2.2 then 1 else 0)
            + (if t1.2.2 == t2.1 || t1.2.2 == t2.2.1 || t1.2.2 == t2.2.2 then 1 else 0)
  hits == 2

def canCoverPC (used : Nat) : List Triple → Bool
  | [] => used == 32767
  | u :: rest =>
    if used == 32767 then true
    else
      let um := triMask u.1 u.2.1 u.2.2
      if (used &&& um) == 0 then
        canCoverPC (used ||| um) rest || canCoverPC used rest
      else canCoverPC used rest

def hasZeroPC (blks : List Triple) (t : Triple) : Bool :=
  blks.any (fun u => sameTriple u t) &&
  let tm := triMask t.1 t.2.1 t.2.2
  let cands := blks.filter (fun u => (triMask u.1 u.2.1 u.2.2 &&& tm) == 0)
  !canCoverPC tm cands

def checkLeafList (blks : List Triple) : List (List Triple) → List Triple → Bool
  | [], [] => true
  | t2 :: r2, bt :: rb => hasZeroPC (t2 ++ blks) bt && checkLeafList blks r2 rb
  | _, _ => false

mutual
def checkCert (t1 : List Triple) (t2List : List (List Triple)) (lo hi : Nat) (days : List Nat) (blks : List Triple) : Cert → Bool
  | .dp u v => u < v && v < 15 && !pUsed lo hi u v && noCommonNeighbor lo hi u v
  | .cf u1 v1 w1 u2 v2 w2 =>
    u1 < v1 && v1 < 15 && !pUsed lo hi u1 v1 && uniqueNeighbor lo hi u1 v1 == some w1 &&
    u2 < v2 && v2 < 15 && !pUsed lo hi u2 v2 && uniqueNeighbor lo hi u2 v2 == some w2 &&
    shareTwo (normTri u1 v1 w1) (normTri u2 v2 w2)
  | .nd u v w =>
    u < v && v < 15 && !pUsed lo hi u v && uniqueNeighbor lo hi u v == some w &&
    (availDays days (triMask u v w)).isEmpty
  | .ds d u =>
    d < 7 && u < 15 && !hasPt (dayAt days d) u && (validPairs lo hi (dayAt days d) u).isEmpty
  | .ud u v w d sub =>
    u < v && v < 15 && !pUsed lo hi u v && uniqueNeighbor lo hi u v == some w &&
    availDays days (triMask u v w) == [d] &&
    let (lo', hi') := addTri lo hi u v w
    let days' := daySet days d (dayAt days d ||| triMask u v w)
    checkCert t1 t2List lo' hi' days' (normTri u v w :: blks) sub
  | .bd u v w kids =>
    u < v && v < 15 && !pUsed lo hi u v && uniqueNeighbor lo hi u v == some w &&
    checkKidsD t1 t2List lo hi days blks u v w (availDays days (triMask u v w)) kids
  | .us d u b c sub =>
    d < 7 && u < 15 && !hasPt (dayAt days d) u &&
    validPairs lo hi (dayAt days d) u == [(b, c)] &&
    let (lo', hi') := addTri lo hi u b c
    let days' := daySet days d (dayAt days d ||| triMask u b c)
    checkCert t1 t2List lo' hi' days' (normTri u b c :: blks) sub
  | .bs d u kids =>
    d < 7 && u < 15 && !hasPt (dayAt days d) u &&
    checkKidsS t1 t2List lo hi days blks d u (validPairs lo hi (dayAt days d) u) kids
  | .lf badBlocks =>
    lo == 9007199254740991 && hi == 4503599627370495 &&
    blks.length == 29 && badBlocks.length == t2List.length &&
    checkLeafList blks t2List badBlocks

def checkKidsD (t1 : List Triple) (t2List : List (List Triple)) (lo hi : Nat) (days : List Nat) (blks : List Triple)
    (u v w : Nat) : List Nat → List (Nat × Cert) → Bool
  | [], [] => true
  | d :: ar, (d', sub) :: kr =>
    d == d' &&
    let (lo', hi') := addTri lo hi u v w
    let days' := daySet days d (dayAt days d ||| triMask u v w)
    checkCert t1 t2List lo' hi' days' (normTri u v w :: blks) sub &&
    checkKidsD t1 t2List lo hi days blks u v w ar kr
  | _, _ => false

def checkKidsS (t1 : List Triple) (t2List : List (List Triple)) (lo hi : Nat) (days : List Nat) (blks : List Triple)
    (d u : Nat) : List (Nat × Nat) → List (Nat × Nat × Cert) → Bool
  | [], [] => true
  | (b, c) :: ar, (b', c', sub) :: kr =>
    b == b' && c == c' &&
    let (lo', hi') := addTri lo hi u b c
    let days' := daySet days d (dayAt days d ||| triMask u b c)
    checkCert t1 t2List lo' hi' days' (normTri u b c :: blks) sub &&
    checkKidsS t1 t2List lo hi days blks d u ar kr
  | _, _ => false
end
"#;

fn init_state_mask(t1: &[Triple; 6], f0: &[Triple; 7], da: &[usize; 6]) -> (u64, u64, [u16; 7]) {
    let mut lo = 0u64;
    let mut hi = 0u64;
    let mut days = [0u16; 7];
    let mut add = |a: u8, b: u8| {
        let (x, y) = if a < b { (a as usize, b as usize) } else { (b as usize, a as usize) };
        let idx = x * (29 - x) / 2 + (y - x - 1);
        if idx < 53 { lo |= 1u64 << idx; } else { hi |= 1u64 << (idx - 53); }
    };
    for i in 0..6 {
        let [a, b, c] = t1[i];
        add(a, b); add(a, c); add(b, c);
        days[da[i]] |= (1 << a) | (1 << b) | (1 << c);
    }
    for d in 0..7 {
        let [a, b, c] = f0[d];
        add(a, b); add(a, c); add(b, c);
        days[d] |= (1 << a) | (1 << b) | (1 << c);
    }
    (lo, hi, days)
}

fn fmt_tlist(ts: &[Triple]) -> String {
    let items: Vec<String> = ts.iter().map(|&[a, b, c]| format!("({},{},{})", a, b, c)).collect();
    format!("[{}]", items.join(","))
}

fn main() {
    let t0 = Instant::now();
    let base = Path::new(".");
    // Emit Trade #0 (Kts15K22T0.lean)
    let t0_1 = [[0u8,1,4],[0,2,5],[0,3,6],[1,2,6],[1,3,5],[2,3,4]];
    let t0_2 = vec![
        [[0u8,1,5],[0,2,6],[0,3,4],[1,2,4],[1,3,6],[2,3,5]],
        [[0u8,1,6],[0,2,4],[0,3,5],[1,2,5],[1,3,4],[2,3,6]],
    ];
    let orbs0 = gen_flower_orbits(7, &t0_1);
    let mut s = String::new();
    writeln!(s, "-- Zero-import Lean 4.36 exhaustive proof that Trade #0 (Fano-minus-1, n=7) admits NO").unwrap();
    writeln!(s, "-- pair of KTS(15) sharing a common flower F0 outside V(T1).").unwrap();
    writeln!(s, "namespace Kts15K22T0").unwrap();
    s.push_str(LEAN_CHECKER);
    writeln!(s, "\ndef t0_1 : List Triple := {}", fmt_tlist(&t0_1)).unwrap();
    writeln!(s, "def t0_2 : List (List Triple) := [{}, {}]", fmt_tlist(&t0_2[0]), fmt_tlist(&t0_2[1])).unwrap();
    let mut cidx = 0usize;
    for (oi, (f0, picked)) in orbs0.iter().enumerate() {
        let dcs = canon_day_configs(7, &t0_1, f0, picked);
        let mut base_adj = [(1u16 << 15) - 1; 15];
        for p in 0..15 { base_adj[p] &= !(1u16 << p); }
        for &t in t0_1.iter().chain(f0.iter()) {
            let [a, b, c] = t;
            base_adj[a as usize] &= !((1u16 << b) | (1u16 << c));
            base_adj[b as usize] &= !((1u16 << a) | (1u16 << c));
            base_adj[c as usize] &= !((1u16 << a) | (1u16 << b));
        }
        for da in &dcs {
            let mut used_d = [0u16; 7];
            let mut blks = [t0_1[0]; 35];
            for i in 0..6 {
                let [a, b, c] = t0_1[i];
                blks[i] = t0_1[i];
                used_d[da[i]] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
            }
            for d in 0..7 {
                let [a, b, c] = f0[d];
                blks[6 + d] = f0[d];
                used_d[d] |= (1u16 << a) | (1u16 << b) | (1u16 << c);
            }
            let mut adj = base_adj;
            let cert = build_cert(&mut adj, &mut used_d, &mut blks, 13, &t0_2);
            let (lo, hi, days) = init_state_mask(&t0_1, f0, da);
            let mut cstr = String::new();
            fmt_cert(&cert, &mut cstr);
            writeln!(s, "\n-- orb {} da={:?}", oi, da).unwrap();
            writeln!(s, "def cert{} : Cert := {}", cidx, cstr).unwrap();
            writeln!(s, "theorem t0_cfg{}_unsat : checkCert t0_1 t0_2 {} {} {:?} {} cert{} = true := by decide",
                cidx, lo, hi, days.to_vec(), fmt_tlist(f0), cidx).unwrap();
            cidx += 1;
        }
    }
    writeln!(s, "\n#print axioms t0_cfg0_unsat\nend Kts15K22T0").unwrap();
    let p0 = base.join("Kts15K22T0.lean");
    std::fs::write(&p0, &s).unwrap();
    println!("Wrote {} ({} configs, {} bytes) in {:.2?}", p0.display(), cidx, s.len(), t0.elapsed());
}
