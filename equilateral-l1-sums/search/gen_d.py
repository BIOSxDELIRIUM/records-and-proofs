"""Writes data/block_3_5.json and data/block_5_10.json: blocks (k,be;k+be), Q^2=1/4. Search only (numpy, scipy); verify.py checks the result.
python3 gen_d.py seed.json tries        (seed.json comes from minr.py)"""
import sys, os, json, numpy as np, scipy.linalg as sl
from fractions import Fraction as Fr
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, H); import verify as V
sd = json.load(open(sys.argv[1])); U0 = np.array(sd['U']); k, be = sd['k'], sd['be']; N = k + be; al = k - 1; m = al - 1; iu = np.triu_indices(k); rng = np.random.default_rng(1)
def fj(z):
    p = z[:-1].reshape(N, m); R = z[-1]
    h = 1 + (p ** 2).sum(1); df = p[:, None] - p[None]; d2 = (df ** 2).sum(2) + np.eye(N); r = 2 * R * np.sqrt(d2 / np.outer(h, h)); np.fill_diagonal(r, 0)
    G = .25 - .5 * (1 - r) ** 2; np.fill_diagonal(G, .25); w, U = np.linalg.eigh(G); U = U[:, :k]; E = (1 - r) * r; dr = E[:, :, None] * (df / d2[:, :, None] - (p / h[:, None])[:, None])
    B = np.einsum('ija,jq->iaq', dr, U); J = np.einsum('ip,iaq->pqia', U, B); J = J + J.transpose(1, 0, 2, 3); return np.diag(w[:k])[iu], np.hstack([J[iu].reshape(len(iu[0]), -1), (U.T @ E @ U / R)[iu][:, None]]), w, G
def newton(z, mask, it):
    for _ in range(it): F, J, w, G = fj(z); z = z.copy(); z[mask] -= np.linalg.lstsq(J[:, mask], F, rcond=1e-12)[0]
    return z, np.abs(fj(z)[0]).max()
best = None
for _ in range(int(sys.argv[2])):
    u = U0 @ np.linalg.qr(rng.normal(size=(al, al)))[0]
    if u[:, -1].max() > .9: continue
    z = np.append(np.round(u[:, :-1] / (1 - u[:, -1:]), 3).ravel(), sd['R']); J = fj(z)[1]; n = len(J); q = J[:, -1] / np.linalg.norm(J[:, -1]); piv = sl.qr(J[:, :-1] - np.outer(q, q @ J[:, :-1]), pivoting=True, mode='economic')[2][:n - 1]
    free = np.append(np.sort(piv), N * m); z, e = newton(z, free, 20)
    if not e < 1e-13: continue
    F, J, w, G = fj(z); sv = np.linalg.svd(J[:, free], compute_uv=False)[-1]
    if best is None or sv > best[0]: best = (sv, w[k], z[-1], z, free)
print('smallest singular value %.4f, next eigenvalue %.4f, R %.6f' % best[:3]); z, free = best[3:]; p = z[:-1].reshape(N, m)
piv = sl.qr(fj(z)[3], pivoting=True)[2]; order = np.concatenate([np.sort(piv[:be]), np.sort(piv[be:])]); inv = np.argsort(order); fr = [(-1, 0)] + sorted((int(inv[f // m]), int(f % m)) for f in free[:-1]); p = p[order]
P = [[Fr(str(round(float(x), 3))) for x in r] for r in p]; R = Fr(z[-1])
for i, a in fr[1:]: P[i][a] = Fr(p[i][a])
rnd = lambda x: Fr(round(x * 10 ** 30), 10 ** 30)
for it in range(8):                                        # Newton in high precision
    F, J = V.jac([[V.iv(x) for x in r] for r in P], V.iv(R), fr, k); Y = V.finv([[float(x) for x in r] for r in J]); f = [Fr((x.lo + x.hi) // 2, V.ONE) for x in F]; print(it, float(max(map(abs, f))))
    for (i, a), y in zip(fr, Y):
        s = sum(Fr(c) * g for c, g in zip(y, f))
        if i < 0: R = rnd(R - s)
        else: P[i][a] = rnd(P[i][a] - s)
def dec(x): s = '%030d' % abs(int(x * 10 ** 30)); s = s.zfill(31); return ('-' if x < 0 else '') + s[:-30] + '.' + (s[-30:].rstrip('0') or '0')
c = dict(k=k, be=be, R=dec(R), rad='1/100000000000000000000', free=fr, p=[[dec(x) for x in r] for r in P]); assert [[Fr(x) for x in r] for r in c['p']] == P
print('check', V.checkD(c, k, be)); json.dump(c, open(os.path.join(H, 'data', 'block_%d_%d.json' % (k, be)), 'w'), indent=1)
