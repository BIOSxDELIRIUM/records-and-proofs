import OrthoplexPackings.Packed

/-! # What the kernel computes

The kernel computes fast with natural numbers, however long they are, and slowly with everything else. So the data of a
certificate are given as a few long natural numbers, a `PackedCert`. The definition `toCert` says what they mean, and
`Checks` lists what the kernel has to compute. `Soundness.lean` shows that this implies `Cert.Valid`. -/

namespace Orthoplex

/-! ### Rows of integers in one natural number

A row of `q ≤ 128` integers of size less than `2 ^ h` is stored as one natural number: its digits in base
`2 ^ (2 h + 10)` are the integers, increased by `2 ^ h - 1`. Then the inner product of two rows takes one
multiplication. Indeed, view the two numbers as values of polynomials at the base, and reverse the digits of the second
one. The inner product of the digits is the middle coefficient of the product of the polynomials, and there are no
carries, because the base is so large.

(The shift is odd for a technical reason. The kernel remembers the numbers it has seen by their last 64 binary digits,
so it slows down when many numbers are multiples of a large power of two.) -/

/-- The number at place `l` of the row `x`. -/
def entry (h x l : ℕ) : ℤ := (dig (2 * h + 10) x l : ℤ) - (2 ^ h - 1)

/-- `x` is a row of `q` numbers. -/
def isRow (h q x : ℕ) : Bool := smallDigits (2 * h + 10) q (h + 1) x

/-- The number with the first `q` digits of `y` in reversed order. -/
def reversed (w q y : ℕ) : ℕ := Nat.rec 0 (fun i acc => acc <<< w + dig w y i) q

/-- The sum of the first `q` digits. -/
def digSum (w q x : ℕ) : ℕ := Nat.rec 0 (fun i acc => acc + dig w x i) q

/-- The inner product of the rows `x` and `y`. -/
def rowDot (h q x y : ℕ) : ℤ :=
  (dig (2 * h + 10) (x * reversed (2 * h + 10) q y) (q - 1) : ℤ) + q * (2 ^ h - 1) ^ 2 -
    (2 ^ h - 1) * (digSum (2 * h + 10) q x + digSum (2 * h + 10) q y : ℕ)

/-! ### Groups

The subspaces are numbered so that every group is an interval; its last member is the extra one. -/

/-- The group that contains `i`, for consecutive groups of the given sizes. -/
def groupOf : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: l, i => if i < s then 0 else groupOf l (i - s) + 1

/-- The last member of group `c`. -/
def lastOf : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: _, 0 => s - 1
  | s :: l, c + 1 => s + lastOf l c

/-! ### The numbers of a certificate -/

/-- A certificate whose data are long natural numbers; `toCert` explains them. The small numbers `h`, `b`, `s`, `t`, `u`
and `W` are exponents of 2 that describe sizes and precisions. -/
structure PackedCert (N n m k : ℕ) where
  /-- the denominator of the centre, less than `2 ^ h` -/
  D : ℕ
  h : ℕ
  /-- `X (n * i + a)` is row `a` of the matrix that spans subspace `i`, times `D`: `m` integers of size less than
  `2 ^ h`, stored as explained above -/
  X : ℕ → ℕ
  /-- equation `e` joins the subspaces `p e < q e` -/
  p : ℕ → ℕ
  q : ℕ → ℕ
  lt : ∀ e < k, p e < q e ∧ q e < N
  /-- the Jacobian is rounded to multiples of `2 ^ -b` -/
  b : ℕ
  /-- `J (2 * e)` and `J (2 * e + 1)` are the two blocks of row `e` of the Jacobian, times `2 ^ b`, each written as one
  row of `n * m` integers of size less than `2 ^ b` -/
  J : ℕ → ℕ
  /-- the approximate inverse `S` of `J Jᵀ` is rounded to multiples of `2 ^ -s` -/
  s : ℕ
  u : ℕ
  W : ℕ
  /-- `T j` is row `j` of `S`, times `2 ^ s`: its digits in base `2 ^ W` are the `k` entries, which are at most
  `2 ^ (u - 1)`, increased by `2 ^ (u - 1)` -/
  T : ℕ → ℕ
  /-- the entries of the defect `J Jᵀ S - 1` are at most `2 ^ t`, in units of `2 ^ -(2 b + s)` -/
  t : ℕ

namespace PackedCert

variable {N n m k : ℕ} (d : PackedCert N n m k)

/-- The entries of the centre, times `D`. -/
def x (i a c : ℕ) : ℤ := entry d.h (d.X (n * i + a)) c

/-- The entries of the Jacobian, times `2 ^ b`. -/
def g (i l : ℕ) : ℤ := entry d.b (d.J i) l

/-- The certificate that is given by the numbers `d`. -/
def toCert : Cert N n m k where
  D := d.D
  X i := fun a c => d.x i a c
  fst e := ⟨d.p e, (d.lt e e.2).1.trans (d.lt e e.2).2⟩
  snd e := ⟨d.q e, (d.lt e e.2).2⟩
  b := d.b
  gl e := fun a c => d.g (2 * e) (m * a + c)
  gr e := fun a c => d.g (2 * e + 1) (m * a + c)
  s := d.s
  S := fun j l => (dig d.W (d.T j) l : ℤ) - 2 ^ (d.u - 1)
  smax := 2 ^ (d.u - 1)
  rmax := 2 ^ d.t

/-! ### What the kernel has to compute -/

/-- The entries of `U = Xᵢ Xⱼᵀ`. -/
def ip (i j a b : ℕ) : ℤ := rowDot d.h m (d.X (n * i + a)) (d.X (n * j + b))

/-- `Cert.tr4`, the sum of the squares of the entries of `U`. -/
def tr4 (i j : ℕ) : ℤ := sumTo n fun a => sumTo n fun b => d.ip i j a b * d.ip i j a b

/-- The entries of `Z = D² Xⱼ - Uᵀ Xᵢ`. -/
def z (i j b c : ℕ) : ℤ := (d.D : ℤ) ^ 2 * d.x j b c - sumTo n fun a => d.ip i j a b * d.x i a c

/-- `Cert.grad5`, which is `2 U Z`. -/
def grad5 (i j a c : ℕ) : ℤ := 2 * sumTo n fun b => d.ip i j a b * d.z i j b c

/-- Equation `e` nearly holds at the centre, and its derivatives are rounded correctly. -/
def Equation (e : ℕ) : Prop :=
  (m * d.tr4 (d.p e) (d.q e) - n ^ 2 * d.D ^ 4 : ℤ).natAbs * 2 ^ 200 ≤ d.D ^ 4 ∧ ∀ a < n, ∀ c < m,
    (d.g (2 * e) (m * a + c) * d.D ^ 5 - 2 ^ d.b * d.grad5 (d.p e) (d.q e) a c : ℤ).natAbs ≤ d.D ^ 5 ∧
    (d.g (2 * e + 1) (m * a + c) * d.D ^ 5 - 2 ^ d.b * d.grad5 (d.q e) (d.p e) a c : ℤ).natAbs ≤ d.D ^ 5

instance (e : ℕ) : Decidable (d.Equation e) := instDecidableAnd

/-- The inner product of two blocks of the Jacobian. -/
def dot (i j : ℕ) : ℤ := rowDot d.b (n * m) (d.J i) (d.J j)

/-- Entry `e, j` of `K = J Jᵀ`: only blocks for the same subspace contribute. -/
def kEntry (e j : ℕ) : ℤ :=
  (bif Nat.beq (d.p e) (d.p j) then d.dot (2 * e) (2 * j) else 0) +
      (bif Nat.beq (d.p e) (d.q j) then d.dot (2 * e) (2 * j + 1) else 0) +
    ((bif Nat.beq (d.q e) (d.p j) then d.dot (2 * e + 1) (2 * j) else 0) +
      (bif Nat.beq (d.q e) (d.q j) then d.dot (2 * e + 1) (2 * j + 1) else 0))

/-- Row `e` of `J Jᵀ S` is close to row `e` of the identity matrix. -/
def row (e : ℕ) : Bool :=
  rowCheck (indices k (share d.p d.q e)) d.W k d.u d.t e d.T (d.kEntry e) (2 ^ (2 * d.b + d.s))

/-- The computations that make `d` a valid certificate. -/
structure Checks : Prop where
  n_pos : 0 < n
  n_le : n ≤ 8
  m_pos : 0 < m
  m_le : m ≤ 16
  D_pos : 0 < d.D
  /-- the numbers `X`, `J` and `T` really are rows of small integers -/
  centre : ∀ i < N * n, isRow d.h m (d.X i) = true
  jacobian : ∀ i < 2 * k, isRow d.b (n * m) (d.J i) = true
  inverse : allTo k (fun j => smallDigits d.W k d.u (d.T j)) = true
  digits : 0 < d.u ∧ d.u ≤ d.W ∧ d.t + 1 ≤ d.W
  /-- the entries of the centre are at most 1, and its rows are nearly orthonormal -/
  le_D : ∀ i < N, ∀ a < n, ∀ c < m, (d.x i a c).natAbs ≤ d.D
  gram : ∀ i < N, ∀ a < n, ∀ b < n, (d.ip i i a b - if a = b then (d.D : ℤ) ^ 2 else 0).natAbs * 2 ^ 200 ≤ d.D ^ 2
  equation : ∀ e < k, d.Equation e
  row : ∀ e < k, d.row e = true
  small_inv : 4 * k * 2 ^ d.t ≤ 2 ^ (2 * d.b + d.s)
  small_round : 16 * n * m * k * k * 2 ^ (d.u - 1) ≤ 2 ^ (d.b + d.s)
  small_step : k * k * 2 ^ (d.u - 1) ≤ 2 ^ (27 + d.s)

/-- The computations about the groups. Here `idx i j` is the number of the equation for the subspaces `i < j`. -/
structure Groups (sizes : List ℕ) (idx : ℕ → ℕ → ℕ) : Prop where
  count : dimS m + sizes.length ≤ N
  group_lt : ∀ i < N, groupOf sizes i < sizes.length
  last : ∀ c < sizes.length, lastOf sizes c < N ∧ groupOf sizes (lastOf sizes c) = c
  cover : ∀ j < N, ∀ i < j, groupOf sizes i ≠ groupOf sizes j ∧
    (i ≠ lastOf sizes (groupOf sizes i) ∨ j ≠ lastOf sizes (groupOf sizes j)) →
      idx i j < k ∧ d.p (idx i j) = i ∧ d.q (idx i j) = j
  inside : ∀ i < N, ∀ j < i, groupOf sizes i = groupOf sizes j →
    2 ^ 11 * (m * d.tr4 i j) + m * d.D ^ 4 ≤ 2 ^ 11 * (n ^ 2 * d.D ^ 4)

end PackedCert

end Orthoplex
