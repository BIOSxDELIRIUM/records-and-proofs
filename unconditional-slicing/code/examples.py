"""Values of F(K) = sum_i log(3 int_K x_i^2) - (n+2) log|K| for the positive parts K of some
unconditional bodies in R^3 (Table 1 of paper.tex), and the ratio L/L_cube = exp(F/(2n)).
Closed forms; mpmath with 30 digits.  Also checks that the simplex is stationary (g_j = 0).
"""
from mpmath import mp, mpf, log, pi, gamma, exp

mp.dps = 30


def F_pball(ps):
    """Positive part of {sum |x_i|^{p_i} <= 1} (Dirichlet's integrals); p = inf allowed."""
    inv = [mpf(0) if p == "inf" else 1 / mpf(p) for p in ps]
    s = sum(inv)
    vol = 1
    for a in inv:
        vol *= gamma(1 + a)
    vol /= gamma(1 + s)
    tot = 0
    for j, a in enumerate(inv):
        # 3 int x_j^2 = 3 * Gamma(1+3a)/(3) ... written as Gamma(1 + 3a) prod_{i!=j} Gamma(1+a_i) / Gamma(1+s+2a)
        num = gamma(1 + 3 * a)
        for i, b in enumerate(inv):
            if i != j:
                num *= gamma(1 + b)
        tot += log(num / gamma(1 + s + 2 * a))
    return tot - (len(ps) + 2) * log(vol)


def phi(a):
    return a * log((a + 1) * (a + 2)) - 2 * log(gamma(a + 1))


rows = []
rows.append(("cube [-1,1]^3", F_pball(["inf", "inf", "inf"])))
rows.append(("[-1,1] x planar cross-polytope", F_pball(["inf", 1, 1])))
rows.append(("cross-polytope B_1^3", F_pball([1, 1, 1])))
rows.append(("l_1-sum of a square and a segment", phi(2) + phi(1) - phi(3)))
Fdisc = 2 * log(3 / pi)
rows.append(("cylinder [-1,1] x disc", Fdisc))
rows.append(("double cone (l_1-sum of disc and segment)", Fdisc + phi(2) + phi(1) - phi(3)))
rows.append(("Euclidean ball B_2^3", F_pball([2, 2, 2])))
rows.append(("l_4 ball", F_pball([4, 4, 4])))
rows.append(("|x| + y^2 + |z|^3 <= 1", F_pball([1, 2, 3])))
rows.append(("|x| + |y| + z^2 <= 1", F_pball([1, 1, 2])))
for name, F in rows:
    print(f"{name:45s} F = {mp.nstr(F, 6):>10s}   L/L_cube = {mp.nstr(exp(F / 6), 6)}")

# the simplex conv(0, e1, e2, e3) is stationary: in normal position y_ij = z_j = 5/3, g_j = 0
s2 = mpf(10) / 3                      # scale^2 giving 3 E x_i^2 = 1 (E x_i^2 = 1/10 on the simplex)
y = s2 * mpf(1) / 2                   # 3 E x^2 on the triangle {x+y<=1} is 1/2
z = s2 * mpf(1) / 2                   # 3 E (1-x-y)^2 on the triangle is 1/2
print("simplex: y_ij =", mp.nstr(y, 6), " z_j =", mp.nstr(z, 6), " g_j =", mp.nstr(2 * y + z - 5, 6),
      " normal-position volume =", mp.nstr(s2**mpf(1.5) / 6, 6))
