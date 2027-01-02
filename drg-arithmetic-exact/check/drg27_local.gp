\\ drg27_local.gp: an independent recomputation in PARI/GP of the local conditions at 2, 5 and 7
\\ for the intersection array {27,16,9;1,3,12}. Written from the definitions in the note; exact.py was consulted only for
\\ its output conventions, to compare the answers.
\\ Hilbert symbols, Smith forms and kernels come from PARI. Run: gp -q drg27_local.gp < /dev/null  (LIMIT=n in the environment: only the first n classes of V_13)
default(parisize, "400M");

\\ ---- the scheme, from the array alone ----
bb = [27,16,9,0]; cc = [0,1,3,12]; kk = bb[1];            \\ bb[i+1] = b_i, cc[i+1] = c_i
aa = vector(4, i, kk - bb[i] - cc[i]);                      \\ aa[i+1] = a_i
Mi = matrix(4, 4);
for(col = 1, 4, Mi[col, col] = aa[col]; if(col > 1, Mi[col-1, col] = bb[col-1]); if(col < 4, Mi[col+1, col] = cc[col+1]));
th = Vec(vecsort(nfroots(, charpoly(Mi)), , 4));
if(th != [27, 13, 3, -3], error("eigenvalues ", th));
Pv(t) = { my(p = vector(4)); p[1] = 1; p[2] = t;
  for(i = 1, 2, p[i+2] = (t * p[i+1] - bb[i] * p[i] - aa[i+1] * p[i+1]) / cc[i+2]); p; }
ki = Pv(kk); N = vecsum(ki);
mult(t) = N / sum(i = 1, 4, Pv(t)[i]^2 / ki[i]);
mm = vector(4, s, mult(th[s]));
if(ki != [1, 27, 144, 108] || N != 280 || mm != [1, 27, 63, 189], error("parameters"));
PM = matrix(4, 4, s, i, Pv(th[s])[i]);                     \\ PM[s, i] = P_(i-1)(th[s])
dP = matdet(PM);
print("P = ", PM, "  det P = ", dP, " = ", factor(dP), "  N = ", N, "  m = ", mm);

\\ ---- blocks at the odd primes ----
blocks(p) = { my(B = List(), done = vector(4));
  for(s = 1, 4, if(!done[s], my(b = List()); for(u = s, 4, if(!done[u] && PM[u,] % p == PM[s,] % p, listput(b, th[u]); done[u] = 1)); listput(B, Vec(b)))); Vec(B); }
print("blocks mod 5: ", blocks(5), "   blocks mod 7: ", blocks(7));
b7 = blocks(7); b5 = blocks(5);
if(!setsearch(Set(b7), [3]), error("V_3 is not alone mod 7"));
\\ V_3 alone in a block mod 7 (not the block of 0): only a unimodular Z_7-lattice in V_3 is needed, so v_7(D_3) is even.
badp = factor(2 * dP)[, 1]~;
print("primes dividing 2 det P: ", badp);
D3 = [d | d <- [1, 2, 5, 7, 10, 14, 35, 70], valuation(d, 7) % 2 == 0];
print("possible D_3 (square-free, primes of 2 det P, v_7 even): ", D3);

\\ ---- 2-adic arithmetic ----
sq(x) = numerator(x) * denominator(x);
hil(x, y) = hilbert(sq(x), sq(y), 2);
cls(x) = { my(y = sq(x), v = valuation(y, 2)); [v % 2, (y / 2^v) % 8]; }
sameclass(x, y) = cls(x * y) == [0, 1];
inv(L) = { my(d = 1, c = 1); for(i = 1, #L, c *= hil(d, L[i]); d *= L[i]); [d, c]; }   \\ c = prod_(i<k) (a_i,a_k)_2
addinv(I, J) = [I[1] * J[1], I[2] * J[2] * hil(I[1], J[1])];
issame(I, J) = sameclass(I[1], J[1]) && I[2] == J[2];
Hr(r) = { my(I = [1, 1]); for(i = 1, r, I = addinv(I, inv([1, -1]))); I; };
\\ all 16 pairs (d,c) occur in dimension >= 3: check for dimension 3 by brute force over diagonal forms
REP = [1, 3, 5, 7, 2, 6, 10, 14];
{ my(S = Set()); forvec(u = [[1,8],[1,8],[1,8]], my(I = inv(vector(3, i, REP[u[i]]))); S = setunion(S, Set([[cls(I[1]), I[2]]])));
  if(#S != 16, error("classes in dim 3: ", #S)); }
\\ Hilbert symbol table check against the formula for units and 2
{ for(i = 1, 8, for(l = 1, 8, my(x = REP[i], y = REP[l], vx = valuation(x,2), vy = valuation(y,2), u = x/2^vx, w = y/2^vy,
    e = ((u-1)/2)*((w-1)/2) + vx*(w^2-1)/8 + vy*(u^2-1)/8);
    if(hilbert(x, y, 2) != (-1)^e, error("hilbert ", x, " ", y)))); }
print("Hilbert symbols at 2: table ok; 16 classes in dimension 3: ok");

E = [2, 6, 10, 14, 4, 12, 20, 28];                           \\ norms 2u and 4u, u odd
findK(n, tgt) = { my(IH);
  forstep(kd = 0, 4, 2, IH = Hr((n - kd) / 2);
    if(kd == 0 && issame(IH, tgt), return([]));
    if(kd == 2, for(i = 1, 8, for(l = i, 8, my(K = [E[i], E[l]]); if(issame(addinv(inv(K), IH), tgt), return(K)))));
    if(kd == 4, forvec(u = [[1,8],[1,8],[1,8],[1,8]], my(K = vector(4, z, E[u[z]])); if(issame(addinv(inv(K), IH), tgt), return(K)), 1)));
  error("no K for ", n, " ", tgt); }

T = [13, 3, -3]; mT = [27, 63, 189];
\\ K[s][class] for the 16 classes (d, c) of V_t; the complement of x_t, x_t.x_t = m_t/N, is <2u or 4u lines> + planes
{ KK = vector(3, s, vector(16, z, my(d = REP[(z-1) % 8 + 1], c = if(z <= 8, 1, -1), q = mT[s] / N, dp = d * q);
  findK(mT[s] - 1, [dp, c * hil(q, dp)]))); }
in2(x) = x == 0 || valuation(x, 2) >= 1;                      \\ x in 2 Z_(2)
inZ(x) = x == 0 || valuation(x, 2) >= 0;                      \\ x in Z_(2)
m2(x) = if(in2(x), 0, 1);
isin(B, v) = { my(z = matsolve(B, v)); for(i = 1, #z, if(!inZ(z[i]), return(0))); 1; }

\\ ---- one local problem at 2 ----
test(z13, z3, zm3, check) = {
  my(Z = [z13, z3, zm3], tags = [27, 13, 3, -3], norms = [N, mT[1]/N, mT[2]/N, mT[3]/N], n, G, AA, jv, x, B, Gm, steps = 0);
  for(s = 1, 3, my(K = KK[s][Z[s]]); tags = concat(tags, vector(#K, i, T[s])); norms = concat(norms, K));
  n = #tags; G = matdiagonal(norms);
  AA = vector(4, i, matdiagonal(vector(n, l, Pv(tags[l])[i])));          \\ A_(i-1) acts on each line by P_(i-1)(tag)
  jv = vectorv(n, l, l == 1);
  x = vectorv(n, l, if(l == 1, 1/N, if(l <= 4, 1, 0)));
  B = matrix(n, n);
  for(i = 1, 4, B[, i] = AA[i] * x);
  for(l = 5, n, B[, l] = vectorv(n, u, u == l));
  if(!isin(B, jv), error("j not in M0"));
  \\ M0 is good: integral and (d) on a basis (both maps are additive mod 2 on an integral lattice)
  Gm = B~ * G * B;
  for(a = 1, n, for(b = 1, n, if(!inZ(Gm[a, b]), error("M0 not integral"))));
  for(a = 1, n, my(y = B[, a]); if(!in2(y~ * G * y - y~ * G * jv), error("M0 parity 0")); for(i = 2, 4, if(!in2(y~ * G * AA[i] * y), error("M0 parity ", i))));
  while(1,
    Gm = B~ * G * B; my(den = denominator(Gm), s, U, V, D, idx = List(), BV, BVi, gens, Mk, ker, found = 0);
    if(valuation(den, 2) != 0, error("not integral"));
    my(R = matsnf(den * Gm, 1)); U = R[1]; V = R[2]; D = R[3];
    for(i = 1, n, if(D[i, i] != 0 && valuation(D[i, i], 2) >= 1, listput(idx, i)));
    if(#idx == 0, break);
    BV = B * V; BVi = BV^-1;
    gens = vector(#idx, l, BV[, idx[l]] / 2);
    \\ linear condition (A_i - P_i(27)) v in M, i = 1..3, as an F_2-kernel
    Mk = matrix(3 * n, #idx);
    for(l = 1, #idx, for(i = 2, 4, my(w = (AA[i] - Pv(27)[i]) * gens[l], zz = 2 * BVi * w);
      for(u = 1, n, if(!inZ(zz[u]), error("2-torsion broken")); Mk[(i-2)*n + u, l] = m2(zz[u]))));
    ker = matker(Mod(Mk, 2));
    forstep(mask = 1, 2^#ker - 1, 1,
      my(e = lift(sum(b = 1, #ker, bittest(mask, b-1) * ker[, b])), v = sum(l = 1, #idx, e[l] * gens[l]), ok = 1);
      if(!in2(v~ * G * v - v~ * G * jv), ok = 0);
      for(i = 2, 4, if(ok && !in2(v~ * G * AA[i] * v), ok = 0));
      if(ok, my(p = 0); for(l = 1, #idx, if(e[l] && !p, p = idx[l])); B = BV; B[, p] = v; steps++; found = 1; break));
    if(!found, break));
  Gm = B~ * G * B;
  my(uni = valuation(matdet(Gm), 2) == 0);
  if(uni && check,                                             \\ verify the final lattice from scratch
    for(a = 1, n, for(b = 1, n, if(!inZ(Gm[a, b]), error("final not integral"))));
    for(i = 2, 4, my(C = B^-1 * AA[i] * B); for(a = 1, n, for(b = 1, n, if(!inZ(C[a, b]), error("final not stable")))));
    if(!isin(B, jv) || isin(B, jv / 2), error("final j"));
    for(a = 1, n, my(y = B[, a]); if(!in2(y~ * G * y - y~ * G * jv), error("final parity 0"));
      for(i = 2, 4, if(!in2(y~ * G * AA[i] * y), error("final parity ", i)))));
  [uni, steps, n]; }

\\ ---- all 16^3 triples ----
name(z) = Str(REP[(z-1) % 8 + 1], if(z <= 8, "+", "-"));
LIMIT = if(getenv("LIMIT"), eval(getenv("LIMIT")), 16);
{ my(pos = 0, neg = 0, t0 = getabstime(), d3set = Set());
  for(z13 = 1, LIMIT, for(z3 = 1, 16, for(zm3 = 1, 16,
    my(r = test(z13, z3, zm3, 1));
    if(r[1], pos++; d3set = setunion(d3set, Set([REP[(z3-1) % 8 + 1]])); print("POS ", name(z13), " ", name(z3), " ", name(zm3), " steps ", r[2], " rank ", r[3]), neg++))));
  print("positive triples: ", pos, "   none: ", neg, "   time ", getabstime() - t0, " ms");
  print("d(V_3) classes among positive triples: ", d3set);
  print("classes at 2 of the possible D_3: ", vector(#D3, i, cls(D3[i])), "  (as [v_2 mod 2, odd part mod 8])"); }
