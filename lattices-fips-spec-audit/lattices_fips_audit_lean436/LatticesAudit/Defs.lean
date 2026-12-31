/-!
# Core Definitions for the `anthropics/formal-math/lattices/` FIPS 203/204 Specification-Drift & Schur–Weyl Audit

Zero-Mathlib, pure Lean 4.36.0 kernel definitions mirroring:
- `lattices/PaperDefs/P01/Cases.lean` (`negacyclic`, `compress`, `decompressBit`, `t₁` / `Power2Round` with `d = 13`),
- `lattices/proof/QLStatement/P01/Keys/{MLKEM,MLDSA}.lean` (`roundErr`, `3076`/`1281` moments, `5620369/2`, `8430561/10`),
- `lattices/proof/QL/P01/Weyl/Dim.lean` (`g * (δ - g)`, `δ * (δ - 1) / 2`) vs `ToldDegree.lean:35,50`.
-/

namespace LatticesAudit

/-- Exact FIPS 204 `Power2Round` with frozen `d = 13`, matching `Cases.lean:376`:
`t₁ = (t + 2^12 - 1) / 2^13`, `t₀ = t - 2^13 * t₁` so `t = 2^13 * t₁ + t₀` and `-2^12 < t₀ ≤ 2^12`. -/
def power2Round13 (t : Int) : Int × Int :=
  let t1 := (t + 4095) / 8192
  (t1, t - 8192 * t1)

/-- Half-up rational rounding `⌈a / b⌋` for `b > 0`: `⌊(2a + b) / (2b)⌋`. -/
def roundHalfUp (a : Int) (b : Nat) : Int :=
  (2 * a + (b : Int)) / (2 * (b : Int))

/-- Exact FIPS 203 `Compress_d(x) = ⌈(2^d / q) * x⌋ mod 2^d`, matching `Cases.lean:274`. -/
def fipsCompress (q d : Nat) (x : Int) : Int :=
  (roundHalfUp (((2 ^ d : Nat) : Int) * x) q) % ((2 ^ d : Nat) : Int)

/-- Exact FIPS 203 `Decompress_d(y) = ⌈(q / 2^d) * y⌋`. -/
def fipsDecompress (q d : Nat) (y : Int) : Int :=
  roundHalfUp ((q : Int) * y) (2 ^ d)

/-- Exact FIPS 203 `Decompress_1(bit) = 0` or `⌈q / 2⌋`, matching `Cases.lean:277`. -/
def fipsDecompressBit (q : Nat) (bit : Bool) : Int :=
  if bit then roundHalfUp (q : Int) 2 else 0

/-- Centered representative `v mod± q` in `(-q/2, q/2]`. -/
def centeredMod (v : Int) (q : Nat) : Int :=
  let r := v % (q : Int)
  if 2 * r > (q : Int) then r - (q : Int) else r

/-- Exact FIPS 203 compression/decompression rounding error `Decompress_d(Compress_d(x)) - x mod± q`. -/
def fipsRoundErr (q d : Nat) (x : Int) : Int :=
  centeredMod (fipsDecompress q d (fipsCompress q d x) - x) q

/-- Sum of `f 0 + f 1 + ... + f (k - 1)` for `Int`-valued functions on `Nat`. -/
def sumNat (k : Nat) (f : Nat → Int) : Int :=
  match k with
  | 0 => 0
  | k' + 1 => sumNat k' f + f k'

/-- Balanced binary-tree sum of `f lo + ... + f (lo + 2^depth - 1)` (recursion depth = `depth`). -/
def sumTree (lo : Nat) (depth : Nat) (f : Nat → Int) : Int :=
  match depth with
  | 0 => f lo
  | d + 1 => sumTree lo d f + sumTree (lo + 2 ^ d) d f

/-- Balanced binary-tree maximum of `f lo, ..., f (lo + 2^depth - 1)` (recursion depth = `depth`). -/
def maxTree (lo : Nat) (depth : Nat) (f : Nat → Nat) : Nat :=
  match depth with
  | 0 => f lo
  | d + 1 => Nat.max (maxTree lo d f) (maxTree (lo + 2 ^ d) d f)

/-- Exact `negacyclic` product in `ℤ[X]/(X^n + 1)` matching `Cases.lean:59-60`. -/
def negacyclicTerm {n : Nat} (f g : Fin n → Int) (t i : Fin n) : Int :=
  if h : i.val ≤ t.val then
    f i * g ⟨t.val - i.val, by omega⟩
  else
    -(f i * g ⟨n + t.val - i.val, by omega⟩)

def negacyclicPrefix {n : Nat} (f g : Fin n → Int) (t : Fin n) : (k : Nat) → k ≤ n → Int
  | 0, _ => 0
  | k + 1, hk =>
    negacyclicPrefix f g t k (by omega) + negacyclicTerm f g t ⟨k, hk⟩

def negacyclic {n : Nat} (f g : Fin n → Int) (t : Fin n) : Int :=
  negacyclicPrefix f g t n (Nat.le_refl n)

/-- Basis monomial `X^j` in `ℤ[X]/(X^n + 1)`. -/
def monomial (n : Nat) (j : Fin n) : Fin n → Int :=
  fun i => if i = j then 1 else 0

/-- 4-coefficient polynomial helper (zero-Mathlib). -/
def vec4 (c0 c1 c2 c3 : Int) : Fin 4 → Int
  | ⟨0, _⟩ => c0
  | ⟨1, _⟩ => c1
  | ⟨2, _⟩ => c2
  | ⟨3, _⟩ => c3

/-- Exact discrete sum of squares `∑_{v = -4095}^{4096} v^2` (`2^13 = 8192` terms, depth 13). -/
def t0SqSum : Int :=
  sumTree 0 13 (fun i => let v : Int := (i : Int) - 4095; v * v)

/-- Exact discrete sum of squares `∑_{x = 0}^{3328} roundErr_d(x)^2` (`3329 < 2^12 = 4096`, depth 12). -/
def fips203ErrSqSum (d : Nat) : Int :=
  sumTree 0 12 (fun x => if x < 3329 then let e := fipsRoundErr 3329 d (x : Int); e * e else 0)

/-- Exact maximum `max_{x < 3329} |roundErr_d(x)|` (`3329 < 2^12 = 4096`, depth 12). -/
def fips203ErrMax (d : Nat) : Nat :=
  maxTree 0 12 (fun x => if x < 3329 then (fipsRoundErr 3329 d (x : Int)).natAbs else 0)

theorem maxTree_ge_elem (lo depth : Nat) (f : Nat → Nat) :
    ∀ x : Nat, x < 2 ^ depth → f (lo + x) ≤ maxTree lo depth f := by
  induction depth generalizing lo with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0
    simp [maxTree]
  | succ d ih =>
    intro x hx
    simp only [maxTree]
    by_cases hlt : x < 2 ^ d
    · exact Nat.le_trans (ih lo x hlt) (Nat.le_max_left _ _)
    · have hsub : x - 2 ^ d < 2 ^ d := by
        rw [Nat.pow_succ] at hx
        omega
      have hidx : lo + x = (lo + 2 ^ d) + (x - 2 ^ d) := by omega
      rw [hidx]
      exact Nat.le_trans (ih (lo + 2 ^ d) (x - 2 ^ d) hsub) (Nat.le_max_right _ _)

end LatticesAudit
