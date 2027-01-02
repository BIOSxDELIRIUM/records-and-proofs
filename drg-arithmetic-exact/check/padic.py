"""p-adic square classes, Hilbert symbols and exact linear algebra (from the program of the companion note on covers)."""

from fractions import Fraction as Fr



def primes_of(x):
    x, out, q = abs(x), [], 2
    while q * q <= x:
        if x % q == 0:
            out.append(q)
            while x % q == 0:
                x //= q
        q += 1
    if x > 1:
        out.append(x)
    return out



def vp(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v



def code(x, p):
    x = Fr(x)
    y = x.numerator * x.denominator
    v = 0
    while y % p == 0:
        y //= p
        v += 1
    if p == 2:
        u = y % 8
        return (v & 1) | ((u in (3, 7)) << 1) | ((u in (3, 5)) << 2)
    return (v & 1) | ((pow(y, (p - 1) // 2, p) != 1) << 1)



def hil(x, y, p):
    if p == 2:
        return ((x >> 1) & (y >> 1) & 1) ^ ((x & 1) & (y >> 2)) ^ ((y & 1) & (x >> 2))
    return (x & y & 1 & (p >> 1)) ^ ((x & 1) & (y >> 1)) ^ ((y & 1) & (x >> 1))



def add(x, y, p):
    return x ^ y ^ (hil(x & 7, y & 7, p) << 3)



def nonres(p):
    z = 2
    while pow(z, (p - 1) // 2, p) == 1:
        z += 1
    return z



def mul(A, B):
    Bt = list(zip(*B))
    return [[sum(x * y for x, y in zip(row, col) if x and y) for col in Bt] for row in A]



def inv_det(M):
    n = len(M)
    A = [list(map(Fr, row)) + [Fr(i == j) for j in range(n)] for i, row in enumerate(M)]
    det = Fr(1)
    for i in range(n):
        s = next(k for k in range(i, n) if A[k][i])
        if s != i:
            A[i], A[s] = A[s], A[i]
            det = -det
        det *= A[i][i]
        iv = 1 / A[i][i]
        A[i] = [x * iv for x in A[i]]
        for k in range(n):
            if k != i and A[k][i]:
                f = A[k][i]
                A[k] = [x - f * y for x, y in zip(A[k], A[i])]
    return [row[n:] for row in A], det



def legendre(u, p):
    return 1 if pow(u, (p - 1) // 2, p) == 1 else -1



def hilbert(a, b, p):
    """Символ Гильберта по формуле Серра, на самих числах."""
    a, b = Fr(a), Fr(b)
    a, b = a.numerator * a.denominator, b.numerator * b.denominator
    al, be = vp(a, p), vp(b, p)
    u, v = a // p ** al, b // p ** be
    if p == 2:
        e = (u - 1) // 2 * ((v - 1) // 2) + al * ((v * v - 1) // 8) + be * ((u * u - 1) // 8)
        return -1 if e % 2 else 1
    s = -1 if al * be * ((p - 1) // 2) % 2 else 1
    if be % 2:
        s *= legendre(u, p)
    if al % 2:
        s *= legendre(v, p)
    return s



def local_square(x, p):
    x = Fr(x)
    y = x.numerator * x.denominator
    v = vp(y, p)
    u = y // p ** v
    return v % 2 == 0 and (u % 8 == 1 if p == 2 else legendre(u, p) == 1)



def hasse(entries, p):
    s, d = 1, Fr(1)
    for z in entries:
        s *= hilbert(d, z, p)
        d *= z
    return s, d

