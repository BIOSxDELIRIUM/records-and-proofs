#!/usr/bin/env python3
"""Turns a numerical packing into a certificate for Lean.

    python3 tools/generate.py ../orthoplex/points/R9-n4-N50.json OrthoplexPackings/Cert9

The input is a packing with 50 decimals and its groups. It is refined by Newton steps and rounded to the denominator D,
and all inequalities of `Cert.Valid` are checked in exact integer arithmetic. Then the program writes three tables

    centre.txt    N * n lines of m integers: row a of X i is line n * i + a
    jacobian.txt  2 * k lines of n * m integers: gl e is line 2 * e, gr e is line 2 * e + 1
    inverse.txt   k lines: the lower triangle of the symmetric matrix S

and the Lean files in which the kernel checks the same inequalities again. So nothing here has to be trusted.

The subspaces are renumbered so that every group is an interval whose last member is the extra one. The equations are
the pairs i < j from different groups, not both extra, in lexicographic order. Needs numpy; floating point is used only
to guess the Newton steps and the matrix S."""
import json
import os
import sys
import numpy as np

# The denominator of the centre. It is odd for a technical reason: Lean's kernel remembers numbers by their last 64
# binary digits, and with the denominator 2^224 many intermediate results would agree there.
D = 2**224 - 1
B = 36                                      # the Jacobian is rounded to multiples of 2^-B; a third argument changes B
P = 400                                     # working precision of the refinement, in bits


# ------------------------------------------------------------------------------------------------ the packing

def load(path):
    """The centre as integers over 2^P, group by group with the extra member last, and the sizes of the groups."""
    with open(path) as f:
        cert = json.load(f)
    groups = [c['basis'] + [c['extra']] for c in cert['components']]
    ten = 10**cert['centre_digits']
    centre = [[[(x << P) // ten for x in row] for row in cert['centre'][i]] for g in groups for i in g]
    return np.array(centre, dtype=object), [len(g) for g in groups]


def pairs(sizes):
    """The group of every subspace, and the equations."""
    group = [g for g, size in enumerate(sizes) for _ in range(size)]
    extra = {sum(sizes[:g + 1]) - 1 for g in range(len(sizes))}
    return group, [(i, j) for i in range(len(group)) for j in range(i + 1, len(group))
                   if group[i] != group[j] and not (i in extra and j in extra)]


def gradient(a, b):
    """The derivative of tr(proj A proj B) in A for matrices with orthonormal rows, in floating point."""
    u = a @ b.T
    return 2 * u @ (b - u.T @ a)


def grad5(a, b):
    """D^5 times the derivative, the integer matrix `Cert.grad5`."""
    u = a @ b.T
    return 2 * u @ (D * D * b - u.T @ a)


def residuals(X, one, E):
    """m tr4(i, j) - n^2 one^4 for all pairs, exact; X has the denominator `one`."""
    n, m = X.shape[1:]
    return [m * int(((X[i] @ X[j].T)**2).sum()) - n * n * one**4 for i, j in E]


def jacobian(blocks, E, N):
    q = blocks[0].size
    J = np.zeros((len(E), N * q))
    for e, (i, j) in enumerate(E):
        J[e, i * q:i * q + q], J[e, j * q:j * q + q] = blocks[2 * e].ravel(), blocks[2 * e + 1].ravel()
    return J


def refine(Y, E):
    """Newton steps with a fixed approximate inverse, until the residual is below 2^-260."""
    N, n, m = Y.shape
    one = 1 << P
    A = (Y / one).astype(float)
    J = jacobian([g for i, j in E for g in (gradient(A[i], A[j]), gradient(A[j], A[i]))], E, N)
    step = -J.T @ np.linalg.inv(J @ J.T)
    for count in range(12):
        for i in range(N):                  # rows orthonormal up to the square of the present error
            gram = Y[i] @ Y[i].T - np.diag([one * one] * n)
            Y[i] -= (gram @ Y[i]) >> (2 * P + 1)
        F = residuals(Y, one, E)
        largest = max(abs(x) for x in F)
        print('  Newton step %d: largest residual %.1e' % (count, largest / one**4 / m))
        if largest << 260 < m * one**4:
            return Y
        delta = step @ np.array([x / largest for x in F])
        factor = (largest << 60) // (m * one**3)
        Y += np.array([int(x * 2.0**60) * factor >> 120 for x in delta], dtype=object).reshape(Y.shape)
    raise SystemExit('the refinement does not converge')


# ------------------------------------------------------------------------------------------------ the certificate

def gram(E, G):
    """The rows of K = J J^T as dictionaries without the zeros, exact."""
    touching = {}
    for e, ends in enumerate(E):
        for side, i in enumerate(ends):
            touching.setdefault(i, []).append((e, G[2 * e + side].ravel()))
    K = [{} for _ in E]
    for blocks in touching.values():
        for e, g in blocks:
            for f, h in blocks:
                K[e][f] = K[e].get(f, 0) + int(g @ h)
    return K


def defect(K, S, unit):
    """The largest entry of |K S - unit|, exact."""
    largest = 0
    for e, row in enumerate(K):             # K is cut into pieces of 26 bits, so that 64 bits suffice
        cols, vals = list(row), list(row.values())
        parts = [np.array(x, dtype=np.int64) @ S[cols]
                 for x in ([v % 2**26 for v in vals], [(v >> 26) % 2**26 for v in vals], [v >> 52 for v in vals])]
        total = parts[0].astype(object) + (parts[1].astype(object) << 26) + (parts[2].astype(object) << 52)
        total[e] -= unit
        largest = max(largest, int(abs(total).max()))
    return largest


def need(name, left, right):
    print('  %-12s %.3g of the allowed size' % (name, left / right))
    if left > right:
        raise SystemExit(name + ' fails')


def main():
    global B
    source, target = sys.argv[1:3]
    B = int(sys.argv[3]) if len(sys.argv) > 3 else B
    Y, sizes = load(source)
    N, n, m = Y.shape
    group, E = pairs(sizes)
    k = len(E)
    print('N n m k = %d %d %d %d, groups %s' % (N, n, m, k, '+'.join(map(str, sizes))))
    X = (2 * D * refine(Y, E) + (1 << P)) >> (P + 1)
    exact = [g for i, j in E for g in (grad5(X[i], X[j]), grad5(X[j], X[i]))]
    G = [((g << (B + 1)) + D**5) // (2 * D**5) for g in exact]
    J = jacobian([g.astype(float) / 2.0**B for g in G], E, N)
    K = gram(E, G)
    inverse = np.linalg.inv(J @ J.T)
    for s in range(12, 40):                 # the smallest precision of S that satisfies `small_inv`
        S = np.rint((inverse + inverse.T) * 2.0**(s - 1)).astype(np.int64)
        smax, unit, rmax = int(abs(S).max()), 1 << (2 * B + s), defect(K, S, 1 << (2 * B + s))
        u = smax.bit_length() + 1           # |S| < 2^(u - 1)
        t = (rmax - 1).bit_length()         # rmax <= 2^t
        if 4 * k << t <= unit:
            break
    l1 = max(sum(map(abs, row.values())) for row in K)
    W = ((l1 << u) + unit + (2 << t) - 1).bit_length() + 1      # `hbig` of Packed.lean

    need('entry', max(map(abs, X.ravel())), D)
    need('gram', max(abs(x) for y in X for x in (y @ y.T - np.diag([D * D] * n)).ravel()) << 200, D**2)
    need('resid', max(map(abs, residuals(X, D, E))) << 200, D**4)
    need('grad', max(abs(x) for g, h in zip(G, exact) for x in (g * D**5 - (h << B)).ravel()), D**5)
    need('gl_le gr_le', max(abs(x) for g in G for x in g.ravel()), (1 << B) - 1)
    need('S_le', smax, (1 << (u - 1)) - 1)
    need('inv', rmax, 1 << t)
    need('small_inv', 4 * k << t, unit)
    need('small_round', 16 * n * m * k * k << (u - 1), 1 << (B + s))
    need('small_step', k * k << (u - 1), 1 << (27 + s))
    inside = residuals(X, D, [(i, j) for i in range(N) for j in range(i) if group[i] == group[j]])
    need('hinside', m * D**4, -2**11 * max(inside))
    assert 0 < n <= 8 and 0 < m <= 16 and N == (m - 1) * (m + 2) // 2 + len(sizes)

    os.makedirs(target, exist_ok=True)
    for name, table in (('centre', X.reshape(N * n, m)), ('jacobian', [g.ravel() for g in G]),
                        ('inverse', [S[j, :j + 1] for j in range(k)])):
        write(target, name + '.txt', ''.join(' '.join(map(str, row)) + '\n' for row in table))
    write_lean(target, sizes, dict(N=N, n=n, m=m, k=k, b=B, s=s, W=W, u=u, t=t))


# ------------------------------------------------------------------------------------------------ the Lean files

def write(folder, name, text):
    with open(os.path.join(folder, name), 'w', encoding='utf-8') as f:
        f.write(text)


def write_lean(target, sizes, c):
    """The equations and the rows of J J^T S are checked in blocks of 55, two blocks of each in one file."""
    folder, name = os.path.split(os.path.normpath(target))
    c = dict(c, name=name, cert=name[0].lower() + name[1:], sizes=sizes, blocks=-(-c['k'] // 55),
             title='%d subspaces of dimension %d in `ℝ ^ %d`' % (c['N'], c['n'], c['m']))
    parts = range(-(-c['blocks'] // 2))
    write(target, 'Data.lean', DATA % c)
    write(target, 'Centre.lean', CENTRE % c)
    for part in parts:
        write(target, 'Part%d.lean' % part, PART % dict(c, theorems='\n'.join(
            BLOCK % dict(c, i=i) for i in (2 * part, 2 * part + 1) if i < c['blocks'])))
    for kind in ('equations', 'rows'):
        names = [kind + str(i) for i in range(c['blocks'])]
        c[kind] = ',\n    '.join(', '.join(names[i:i + 8]) for i in range(0, len(names), 8))
    c['imports'] = '\n'.join('import OrthoplexPackings.%s.Part%d' % (name, part) for part in parts)
    write(folder, name + '.lean', CERT % c)


DATA = '''import OrthoplexPackings.Check
import OrthoplexPackings.Table

/-! # %(title)s: the data

The text files and the other files of this certificate were written by `tools/generate.py`. -/

namespace Orthoplex.%(name)s

open Lean (RArray)

/-- The sizes of the groups. -/
def sizes : List ℕ := %(sizes)s

/-- Equation `e` is about the subspaces `fst e < snd e`. -/
noncomputable def fst : RArray ℕ := eval%% table ((equations sizes).map Prod.fst)
noncomputable def snd : RArray ℕ := eval%% table ((equations sizes).map Prod.snd)

/-- The number of the equation for the subspaces `i < j` is in place `%(N)d * i + j`. -/
noncomputable def index : RArray ℕ := eval%% table (equationIndex sizes)

noncomputable def centre : RArray ℕ := eval%% table ((lines (include_str "centre.txt")).map (packRow 224))
noncomputable def jacobian : RArray ℕ := eval%% table ((lines (include_str "jacobian.txt")).map (packRow %(b)d))
noncomputable def inverse : RArray ℕ :=
  eval%% table ((symmetric (lines (include_str "inverse.txt"))).map (pack %(W)d (2 ^ (%(u)d - 1))))

noncomputable def data : PackedCert %(N)d %(n)d %(m)d %(k)d where
  D := 2 ^ 224 - 1
  h := 224
  X := centre.get
  p := fst.get
  q := snd.get
  lt := by decide +kernel
  b := %(b)d
  J := jacobian.get
  s := %(s)d
  u := %(u)d
  W := %(W)d
  T := inverse.get
  t := %(t)d

end Orthoplex.%(name)s
'''

CENTRE = '''import OrthoplexPackings.%(name)s.Data

/-! # %(title)s: the centre and the groups -/

namespace Orthoplex.%(name)s

theorem centre_isRow : ∀ i < %(N)d * %(n)d, isRow data.h %(m)d (data.X i) = true := by decide +kernel

theorem jacobian_isRow : ∀ i < 2 * %(k)d, isRow data.b (%(n)d * %(m)d) (data.J i) = true := by decide +kernel

theorem inverse_small : allTo %(k)d (fun j => smallDigits data.W %(k)d data.u (data.T j)) = true := by decide +kernel

theorem le_D : ∀ i < %(N)d, ∀ a < %(n)d, ∀ c < %(m)d, (data.x i a c).natAbs ≤ data.D := by decide +kernel

theorem gram : ∀ i < %(N)d, ∀ a < %(n)d, ∀ b < %(n)d,
    (data.ip i i a b - if a = b then (data.D : ℤ) ^ 2 else 0).natAbs * 2 ^ 200 ≤ data.D ^ 2 := by decide +kernel

theorem groups : data.Groups sizes fun i j => index.get (%(N)d * i + j) where
  count := by decide +kernel
  group_lt := by decide +kernel
  last := by decide +kernel
  cover := by decide +kernel
  inside := by decide +kernel

end Orthoplex.%(name)s
'''

BLOCK = '''theorem equations%(i)d : ∀ j < 55, 55 * %(i)d + j < %(k)d → data.Equation (55 * %(i)d + j) := by decide +kernel
theorem rows%(i)d : ∀ j < 55, 55 * %(i)d + j < %(k)d → data.row (55 * %(i)d + j) = true := by decide +kernel'''

PART = '''import OrthoplexPackings.%(name)s.Data

namespace Orthoplex.%(name)s

%(theorems)s

end Orthoplex.%(name)s
'''

CERT = '''import OrthoplexPackings.Soundness
import OrthoplexPackings.%(name)s.Centre
%(imports)s

/-! # %(title)s: the certificate is valid -/

namespace Orthoplex

namespace %(name)s

theorem equation : ∀ e < %(k)d, data.Equation e := by
  refine forall_of_blocks 55 %(blocks)d (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [%(equations)s]

theorem row : ∀ e < %(k)d, data.row e = true := by
  refine forall_of_blocks 55 %(blocks)d (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [%(rows)s]

theorem checks : data.Checks where
  n_pos := by decide
  n_le := by decide
  m_pos := by decide
  m_le := by decide
  D_pos := by decide +kernel
  centre := centre_isRow
  jacobian := jacobian_isRow
  inverse := inverse_small
  digits := by decide +kernel
  le_D := le_D
  gram := gram
  equation := equation
  row := row
  small_inv := by decide +kernel
  small_round := by decide +kernel
  small_step := by decide +kernel

end %(name)s

/-- The certificate: integer data for %(title)s. -/
noncomputable def %(cert)s : Cert %(N)d %(n)d %(m)d %(k)d := %(name)s.data.toCert

theorem %(cert)s_valid : %(cert)s.Valid := %(name)s.checks.valid

end Orthoplex
'''


if __name__ == '__main__':
    main()
