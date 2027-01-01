#!/usr/bin/env python3
"""Numerical checks for paper.tex. Run python3 -B check.py with NumPy and SciPy.

The grids test formulas, not the dimension threshold. No numerical
input enters the proof.
"""

import math
import time
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, pi, prod, sqrt

import numpy as np
from scipy import special as sp


def require(ok, *detail):
    if not ok:
        raise AssertionError(detail)


def close(x, y, eps=2e-11):
    np.testing.assert_allclose(x, y, atol=eps, rtol=eps)


def logvol(n):
    return n/2 * math.log(pi) - math.lgamma(n/2 + 1)


def ratio(n):
    return math.exp(logvol(n-1) - logvol(n))


def pairing(j, n):
    return prod(n + 2*i for i in range(j))


def eigen(n, k):
    if k % 2:
        return F(0)
    return F((-1)**(k//2) * prod(range(1, k, 2)), pairing(k//2, n-1))


def dim(n, k):
    return comb(n+k-1, k) - (comb(n+k-3, k-2) if k >= 2 else 0)


@lru_cache(None)
def legendre(count):
    return sp.roots_legendre(count)


def interval(lo, hi, count):
    x, w = legendre(count)
    return lo + (hi-lo)*(x+1)/2, w*((hi-lo)/2)


def coordinate(n, count=80):
    x, w = sp.roots_jacobi(count, (n-3)/2, (n-3)/2)
    return x, w/w.sum()


def zonal(n, k, t):
    # Gegenbauer polynomial with value 1 at the pole.
    a = (n-2)/2
    return sp.eval_gegenbauer(k, a, t) / sp.eval_gegenbauer(k, a, 1.0)


def harmonics():
    # Exact integration via beta moments. Coefficient lists from the
    # Gegenbauer recurrence start at degree zero.
    tests = 0
    for n in (3, 4, 10, 32, 128, 512, 10001):
        polys = [[F(1)], [F(0), F(1)]]
        for k in range(1, 20):
            h = [F(0)] + [(2*k+n-2)*v for v in polys[-1]]
            for i, v in enumerate(polys[-2]):
                h[i] -= k*v
            polys.append([v/(k+n-2) for v in h])
        moments = [F(1), F(0)]
        for i in range(2, 56):
            moments.append(moments[-2]*F(i-1, n+i-2))
        for k, h in enumerate(polys):
            require(sum(h) == 1 and h[0] == eigen(n, k), n, k)
            coeff = [(i, x) for i, x in enumerate(h) if x]
            norm2 = sum(x*y*moments[i+j] for i, x in coeff for j, y in coeff)
            require(norm2 * dim(n, k) == 1, n, k, norm2)
            for l in range(33):
                actual = sum(x*moments[i+l] for i, x in coeff)
                j, odd = divmod(l-k, 2)
                expected = (F(0) if odd or j < 0 else
                            F(factorial(l), 2**j * factorial(j) * pairing(k+j, n)))
                require(actual == expected, n, k, l, actual, expected)
                tests += 1
    print(f"Exact zonal moments: {tests} triples, dimensions, norms and Radon signs OK")


def kernels():
    worst = 0.0
    for n in (8, 16, 32, 64, 128):
        t, w = coordinate(n)
        for ell, sr in ((12, 0.8), (18, 1.6), (30, 2.5)):
            arg = sr*sqrt(n)*t
            q = sum((-1)**j * arg**(2*j) / float(factorial(2*j))
                    for j in range(ell//2))
            err = sqrt(w @ (q-np.cos(arg))**2)
            bound = sr**ell * sqrt(prod(range(1, 2*ell, 2))) / factorial(ell)
            require(err <= bound+1e-12, n, ell, err, bound)
            mass = w @ q**2
            spectral = 0.0
            for k in range(0, ell, 2):
                lam = w @ (q*zonal(n, k, t))
                spectral += dim(n, k)*lam**2
                require(abs(lam) <= sqrt(mass/dim(n, k))+1e-13, n, k)
            close(spectral, mass)
            worst = max(worst, abs(spectral-mass))
    print(f"Taylor remainder and kernel multipliers OK, max Parseval error {worst:.2g}")


def tensor_centering():
    # Equal mixture of a square and a hexagon, both of radius sqrt(2).
    # Complete to n=8 by independent signs in the other six slots.
    # This checks only the algebra of (4.5)'s application. The discrete
    # law itself need not have the Poincare bound for the angular law.
    theta = 2*pi*np.r_[np.arange(4)/4, np.arange(6)/6]
    weights = np.r_[np.full(4, 1/8), np.full(6, 1/12)]
    z = sqrt(2)*np.stack([np.cos(theta), np.sin(theta)], axis=1)
    close(np.einsum('b,bi,bj->ij', weights, z, z), np.eye(2))

    def mean(v):
        return np.einsum('b,b...->...', weights, v)

    for k in (4, 6, 8, 10):
        # Re (x_1+i x_2)^k, with zero entries off the first two axes.
        idx = np.indices((2,)*k).sum(axis=0)
        tensor = (1j**idx).real / sqrt(2**(k-1))
        close(np.trace(tensor, axis1=0, axis2=1), 0)
        close(np.sum(tensor**2), 1)
        f = [np.broadcast_to(tensor, (len(z),)+tensor.shape)]
        for j in range(1, k+1):
            f.append(np.einsum('b...i,bi->b...', f[-1], z))
        close(mean(f[2]), 0)
        for j in range(4, k+1, 2):
            correction = (j-1)*np.einsum('...i,bi->b...', mean(f[j-2]), z)
            w = f[j-1]-correction
            close(mean(w), 0)
            close(mean(np.einsum('b...i,bi->b...', w, z)), mean(f[j]))
            # Require a nonzero subtraction for the most sensitive test.
            if j == 6:
                require(np.linalg.norm(correction.ravel()) > 1, k, j)
    print("Trace-free tensor slices and centring correction OK")


def ellipsoids():
    # Compute sections by restriction of the defining quadratic form.
    rng = np.random.default_rng(20270101)
    worst = 0.0
    for n in (3, 7, 16, 41, 96):
        for aspect in (1, 3, 100):
            radii = np.geomspace(1, aspect, n)
            for _ in range(4):
                frame = np.linalg.qr(rng.standard_normal((n, n)))[0]
                u, plane = frame[:, 0], frame[:, 1:]
                basis = plane / radii[:, None]
                logsec = logvol(n-1) - np.log(np.linalg.svd(basis, compute_uv=False)).sum()
                height = np.linalg.norm(radii*u)
                logbody = logvol(n) + np.log(radii).sum()
                value = height * math.exp(logsec-logbody) / ratio(n)
                worst = max(worst, abs(value-1))
    require(worst < 2e-11, worst)
    print(f"Ellipsoid equality, max error {worst:.2g}")


def fourier():
    # Y uniform in sqrt(n) B^n. Use the radial Bessel integral for its
    # characteristic function, and ball-lens volumes for the convolution.
    worst, scaled = 0.0, []
    for n in (16, 32, 64):
        k = n//2
        volume = math.exp(logvol(n) + k*math.log(n))
        surface = n * math.exp(logvol(n))
        nodes, weights = interval(0, 1, 24)
        s = (np.arange(100)[:, None] + nodes).ravel()
        ds = np.tile(weights, 100)
        arg = sqrt(n)*s
        phi = sp.jv(k, arg) * np.exp(sp.gammaln(k+1) + k*np.log(2/arg))
        central = np.dot(ds, phi) / (pi * ratio(n)/sqrt(n))
        close(central, 1, 2e-10)
        r, dr = interval(0, 2*sqrt(n), 240)
        f2 = sp.betainc((n+1)/2, 0.5, 1-r*r/(4*n)) / volume
        close(surface * (np.dot(dr, r**(n-1) * f2)), 1.0)
        rhs = {1: 1/volume, 2: surface * (np.dot(dr, r**(n-1) * f2**2))}
        for m in (1, 2, 4, 32, 128):
            lhs = surface * (np.dot(ds, s**(n-1) * phi**(2*m))) / (2*pi)**n
            if m == 1:
                # The polar integrand decays only as s^(-2). At x=100 sqrt(n)
                # the derivative of the Bessel sum below is -2k J_k(x)^2/x.
                a = sp.jv(np.arange(k+1), 100*sqrt(n))**2
                tail = (a[0]+a[-1]+2*a[1:-1].sum())/(2*k)
                lhs += surface*(2**k*factorial(k))**2/n**k * tail/(2*pi)**n
            if m in rhs:
                err = abs(lhs / rhs[m] - 1)
                worst = max(worst, err)
                require(err < 2e-9, n, m, err)
            scaled.append(sqrt(m) * lhs**(1/n))
    # Test both sides of the rounding switch in the dyadic estimate.
    for n in (256, 1024, 10**7):
        c1 = 3
        t0 = 2*c1*sqrt(n/32)
        for t in t0*np.geomspace(0.001, 100, 151):
            m = max(32, math.ceil(4*c1*c1*n/t**2))
            logfactor = n/(2*m)*math.log(c1*sqrt(n/m)/t)
            if t <= t0:
                require(logfactor <= -math.log(2)*t*t/(16*c1*c1) + 1e-12, n, t)
            else:
                close(logfactor, n/64*math.log(t0/(2*t)))
    print(f"Fourier inversion and dyadic powers OK, max relative Plancherel error {worst:.2g}")
    print(f"Ball convolution diagnostics, sqrt(m) times nth root in [{min(scaled):.4f}, {max(scaled):.4f}]")


def product(n, count):
    # K = B^m x B^m. Fold t=|u'|^2 about 1/2 and use block symmetry.
    m = n//2
    t, dt = interval(0.5, 1, count)
    a = m/2
    w = 2*dt*np.exp((a-1)*np.log(t*(1-t)) - sp.betaln(a, a))
    close(w.sum(), 1)
    raw = t**(-0.5)
    moment = np.dot(w, raw**n)
    prev = np.dot(w, raw**(n-1))
    close(moment / math.exp(2*logvol(m) - logvol(n)), 1)
    s = prev/moment
    rho = s*raw
    G = raw**(n-1)/prev
    mu = G*w
    close([mu.sum(), np.dot(mu, rho)], 1)
    close(np.dot(w, rho**n), np.dot(w, rho**(n-1)))
    # The volume law weights directions by rho. The covariance on
    # scaling X by sqrt(n) also follows from independent ball moments.
    close(np.dot(mu, rho**3)*n/(n+2), n*s*s/(m+2))

    def sections(t):
        # Independently convolve two one-dimensional projection densities.
        x, dx = interval(0, 1, 160)
        h = (1-t)/t
        f = ((1-x*x)*(1-h[:, None]*x*x))**((m-1)/2)
        return 2*ratio(m)**2*np.dot(f, dx)/(s*ratio(n)*np.sqrt(t))

    rg = sections(t)
    close(np.dot(w, rg), 1)
    test = np.array([0.5, 0.63, 0.8, 1.0])
    values = s*(np.sqrt(test)+np.sqrt(1-test))*sections(test)
    require(values.max() > 1, n, values)
    # Thus these products do not meet the reverse hypothesis.
    e = rg-1
    close(np.dot(mu, 1/rg-rho), np.dot(mu, -e+e*e/rg))
    residual = e.copy()
    for j in range(1, 7):
        if j % 2:   # antisymmetric under exchange of the blocks
            continue
        h = sp.eval_jacobi(j, a-1, a-1, 2*t-1)
        h /= sqrt(np.dot(w, h*h))
        coeff = float(eigen(n, 2*j))*np.dot(mu, h)
        close(np.dot(w, h*e), coeff)
        residual -= coeff*h
    # Scale before raising to power 64 to avoid losing the entire norm.
    largest = np.max(abs(residual))
    norm = largest * np.dot(mu, (residual/largest)**64)**(1/64)
    return np.array([values.max(), n**3*norm])


def products():
    print("Two equal balls: n, witnessed normalized product, n^3 times weighted residual")
    for n in (32, 64, 128, 256):
        coarse, fine = product(n, 192), product(n, 320)
        close(coarse, fine, 2e-5)
        value, residual = fine
        print(f"  {n:3d}  {value:.8f}  {residual:.6g}")
        if n >= 128:
            require(residual < 1, n, residual)


def sixth_degree():
    # A smooth radial density isolates the negative sixth multiplier.
    # Direct equator quadrature checks it before testing the reciprocal.
    for n in (8, 12, 16, 32):
        t, w = coordinate(n)
        v, dv = coordinate(n-1)
        h = zonal(n, 6, t)
        transformed = np.dot(zonal(n, 6, np.sqrt(1-t[:, None]**2)*v), dv)
        close(transformed, float(eigen(n, 6))*h, 5e-14)
        G = 1 + 0.1*h
        mu = w*G
        close([mu.sum(), np.dot(mu, t*t)*n], 1)
        rho = G**(1/(n-1))
        rho /= np.dot(mu, rho)
        e = 0.1*transformed
        delta = 1/(1+e) - rho
        signed = 0.01*float(eigen(n, 6))/dim(n, 6)
        close(np.dot(mu, e)/signed, 1, 1e-6)
        close(np.dot(mu, delta), -signed+np.dot(mu, e*e/(1+e)), 2e-14)
        require(np.dot(mu, delta) > 0 and delta.min() < 0, n)
    print("Pure degree six: positive mean deficit and negative pointwise minimum OK")


def cap_tests():
    minimum = math.inf
    for n in (8, 16, 32, 64, 128, 256, 512):
        a = (n-1)/2
        b = sp.beta(a, 0.5)
        d = 0.25*n**(-1.5)
        for p in (math.exp(-n), math.exp(-sqrt(n)), 0.01, 0.25, 0.5, 0.8, 1-1e-8):
            # Compute small complementary masses directly.
            theta = math.asin(sqrt(sp.betaincinv(a, 0.5, 2*min(p, 1-p))))
            if p > 0.5:
                theta = pi-theta
            s = 0.5*sp.betainc(a, 0.5, math.sin(theta+d)**2)
            gain = s-p if theta+d <= pi/2 else (1-p)-s
            profile = math.sin(theta)**(n-2)/b
            require(profile >= 2*min(p, 1-p)/b*(1-1e-11), n, p)
            if p <= 0.25:
                chord = math.log(0.5/p)/(pi/2-theta)
                require(profile/p >= chord*(1-1e-11), n, p)
                require(gain >= d*profile*(1-1e-9), n, p)
            scale = p*sqrt(1-math.log(p)) if p <= 0.5 else 1-p
            minimum = min(minimum, n*gain/scale)
    require(minimum > 0.1, minimum)
    print(f"Cap increments, minimum scaled gain {minimum:.5f} for beta=1/4")


def relative_tail():
    max_ratio = 0.0
    for n in (8, 16, 32, 64, 128, 256):
        # R^2 has a latitude exponent lower by 1/2.
        a = (n-1)/2
        normalizer = sp.beta(0.5, a)/sp.beta(0.5, a-0.5)
        kmoment = normalizer**(n/2)*sp.beta(0.5, n/4-0.5)/sp.beta(0.5, a)
        require(normalizer <= 1 and 1 <= kmoment <= 2, n, kmoment)
        t, w = coordinate(n-1)
        for k in range(0, 13, 2):
            close(np.dot(w, zonal(n, k, t)), float(eigen(n, k))**2)
        # Test Holder's bound for symmetric pairs of caps E={|v_1|>=h}.
        for h in (0.5/sqrt(n), 1/sqrt(n), 2/sqrt(n), 0.6):
            z = sp.betainc(a, 0.5, 1-h*h)
            t, dt = interval(0, sqrt(1-h*h), 240)
            image = sp.betainc(a-0.5, 0.5, np.maximum(0, 1-h*h/(1-t*t)))
            dw = 2*dt*(1-t*t)**(a-1)/sp.beta(0.5, a)
            close(np.dot(dw, image)/z, 1, 1e-8)
            quotient = np.dot(dw, image**2)/(kmoment**(2/n)*z**(2-2/n))
            max_ratio = max(max_ratio, quotient)
            require(quotient <= 1+1e-10, n, h, quotient)
    # Illustrate the g -> 0 comparison without rounding small masses to zero.
    # C=10 is a test value only. This makes no claim about the proof's C.
    for n in (64, 256, 1000):
        for log_g in (-4*math.log(n), -n, -n*n):
            log_bound = n*(math.log(10*n)+log_g/2)
            require(log_bound <= log_g-6*math.log(n), n, log_g)
    print(f"R^2 kernel, cap pairs and relative exponents OK, max Holder ratio {max_ratio:.6f}")


if __name__ == "__main__":
    start = time.perf_counter()
    for test in (harmonics, kernels, tensor_centering, ellipsoids, fourier, products,
                 sixth_degree, cap_tests, relative_tail):
        test()
    print(f"All checks passed in {time.perf_counter()-start:.2f} s excluding imports.")
