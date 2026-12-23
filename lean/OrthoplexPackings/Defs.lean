import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic

/-!
# Definitions

`IsProj n P`: the real `m × m` matrix `P` is the orthogonal projection onto an `n`-dimensional subspace of `ℝ^m`.
The squared chordal distance of two such subspaces is `n - tr (P Q)`.

`Cert` is the integer data of a Newton-Kantorovich certificate, and `Cert.Valid` lists the finitely many integer
inequalities that the kernel checks. Everything after that is proved for every valid certificate.
-/

namespace Orthoplex

open Matrix

/-- `P` is the orthogonal projection of `ℝ^m` onto an `n`-dimensional subspace. -/
structure IsProj {m : ℕ} (n : ℕ) (P : Matrix (Fin m) (Fin m) ℝ) : Prop where
  symm : Pᵀ = P
  idem : P * P = P
  rank : P.trace = n

/-- The squared chordal distance of the `n`-dimensional subspaces with projections `P` and `Q`. -/
def chordalSq {m : ℕ} (n : ℕ) (P Q : Matrix (Fin m) (Fin m) ℝ) : ℝ := n - (P * Q).trace

/-- The dimension of the space of symmetric `m × m` matrices with trace zero. -/
def dimS (m : ℕ) : ℕ := (m - 1) * (m + 2) / 2

/-- The projection onto the row space of `Y`, when the rows are independent. -/
noncomputable def proj {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Yᵀ * (Y * Yᵀ)⁻¹ * Y

/-- The derivative of `tr (proj A * proj B)` in `A`, when the rows of `A` and of `B` are orthonormal. -/
def grad {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  (2 : ℝ) • (A * Bᵀ * B * (1 - Aᵀ * A))

/-- Integer data of a certificate: `N` subspaces of dimension `n` in `ℝ^m`, `k` equations. -/
structure Cert (N n m k : ℕ) where
  /-- the common denominator of the centre -/
  D : ℕ
  /-- `X i / D` is a matrix with nearly orthonormal rows that span the `i`-th approximate subspace -/
  X : Fin N → Matrix (Fin n) (Fin m) ℤ
  /-- equation `e` says `tr (P (fst e) * P (snd e)) = n ^ 2 / m` -/
  fst : Fin k → Fin N
  snd : Fin k → Fin N
  /-- `gl e / 2 ^ b` and `gr e / 2 ^ b` are the two nonzero blocks of row `e` of the rounded Jacobian -/
  b : ℕ
  gl : Fin k → Matrix (Fin n) (Fin m) ℤ
  gr : Fin k → Matrix (Fin n) (Fin m) ℤ
  /-- `S / 2 ^ s` is an approximate inverse of `J Jᵀ`, with entries at most `smax / 2 ^ s` -/
  s : ℕ
  S : Matrix (Fin k) (Fin k) ℤ
  smax : ℕ
  /-- a bound for the entries of the defect `J Jᵀ S - 1`, in units of `2 ^ -(2 b + s)` -/
  rmax : ℕ

namespace Cert

variable {N n m k : ℕ} (C : Cert N n m k)

/-- `D ^ 4 * tr (Xᵢᵀ Xᵢ Xⱼᵀ Xⱼ)` as an integer. -/
def tr4 (i j : Fin N) : ℤ := ∑ a, ∑ b, ((C.X i * (C.X j)ᵀ) a b) ^ 2

/-- `D ^ 5` times the derivative `grad (Xᵢ / D) (Xⱼ / D)`. -/
def grad5 (i j : Fin N) : Matrix (Fin n) (Fin m) ℤ :=
  (2 : ℤ) • (C.X i * (C.X j)ᵀ * C.X j * (((C.D : ℤ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℤ) - (C.X i)ᵀ * C.X i))

/-- Block `i` of row `e` of the rounded Jacobian. -/
def G (e : Fin k) (i : Fin N) : Matrix (Fin n) (Fin m) ℤ :=
  (if C.fst e = i then C.gl e else 0) + (if C.snd e = i then C.gr e else 0)

/-- `J Jᵀ` for the rounded Jacobian `J`, in units of `2 ^ -(2 b)`. -/
def K : Matrix (Fin k) (Fin k) ℤ := fun e e' => ∑ i, ∑ a, ∑ c, C.G e i a c * C.G e' i a c

/-- The finitely many integer inequalities that make a certificate valid. -/
structure Valid : Prop where
  n_le : n ≤ 8
  m_pos : 0 < m
  m_le : m ≤ 16
  D_pos : 0 < C.D
  ne : ∀ e, C.fst e ≠ C.snd e
  entry : ∀ i a c, |C.X i a c| ≤ C.D
  gram : ∀ i a b, |(C.X i * (C.X i)ᵀ - ((C.D : ℤ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ)) a b| * 2 ^ 200 ≤ (C.D : ℤ) ^ 2
  resid : ∀ e, |(m : ℤ) * C.tr4 (C.fst e) (C.snd e) - (n : ℤ) ^ 2 * (C.D : ℤ) ^ 4| * 2 ^ 200 ≤ (C.D : ℤ) ^ 4
  gradl : ∀ e a c, |C.gl e a c * (C.D : ℤ) ^ 5 - 2 ^ C.b * C.grad5 (C.fst e) (C.snd e) a c| ≤ (C.D : ℤ) ^ 5
  gradr : ∀ e a c, |C.gr e a c * (C.D : ℤ) ^ 5 - 2 ^ C.b * C.grad5 (C.snd e) (C.fst e) a c| ≤ (C.D : ℤ) ^ 5
  gl_le : ∀ e a c, |C.gl e a c| ≤ 2 ^ C.b
  gr_le : ∀ e a c, |C.gr e a c| ≤ 2 ^ C.b
  S_le : ∀ e l, |C.S e l| ≤ C.smax
  inv : ∀ e l, |(C.K * C.S) e l - (if e = l then 2 ^ (2 * C.b + C.s) else 0)| ≤ C.rmax
  small_inv : 4 * k * C.rmax ≤ 2 ^ (2 * C.b + C.s)
  small_round : 16 * n * m * k * k * C.smax ≤ 2 ^ (C.b + C.s)
  small_step : k * k * C.smax ≤ 2 ^ (27 + C.s)

end Cert

/-- The `l`-th digit of `x` in base `2 ^ W`, written so that the kernel evaluates it with two fast operations. -/
def dig (W x l : ℕ) : ℕ := (x >>> (W * l)) % 2 ^ W

/-- `∑_{j < k} f j` by plain recursion, which the kernel evaluates well. -/
def sumTo (k : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun j acc => acc + f j) k

/-- `1 + 2 ^ W + 2 ^ (2 W) + ...`, `k` terms. -/
def ones (W k : ℕ) : ℕ := (2 ^ (W * k) - 1) / (2 ^ W - 1)

/-- All `k` digits of `x` in base `2 ^ W` are below `2 ^ u`, and there are no further digits. -/
def smallDigits (W k u x : ℕ) : Bool :=
  Nat.beq (x >>> (W * k)) 0 && Nat.beq (x &&& (ones W k * (2 ^ W - 2 ^ u))) 0

end Orthoplex
