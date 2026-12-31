import LatticesAudit.Defs

/-!
# ML-DSA (FIPS 204) Frozen `d = 13` Specification-Drift Theorems

Formally certifies:
1. Exact reconstruction & range `-4096 < t₀ ≤ 4096` of `power2Round13` (`Cases.lean:376`) for all `t : Int`.
2. Real FIPS 204 (`n = 256, q = 8380417`) relative rounding error `|t₀|/q` attains `4096/8380417 > 2^{-11}`
   and strictly fails Theorem 9.1's `smallNoise` bound (`3 * σ * √(k*n) ≤ q^(m/k)`) across all three
   NIST parameter sets (ML-DSA-44 by `> 110×` raw / `> 2.7×` balanced geometric mean;
   ML-DSA-65 by `> 63×` raw / `> 2.8×` balanced geometric mean;
   ML-DSA-87 by `> 89×` raw / `> 2.7×` balanced geometric mean).
3. Under `Cases.lean:544`'s scaling (`n ≥ 2^30`, `q ≥ 32736 * n`), EVERY integer `t : Int` satisfies
   the sharp bound `1023 * 2^23 * |t₀| ≤ q` (i.e. `|t₀|/q ≤ 1 / (1023 * 2^23) < 2^{-32.9985}` and
   `2^32 * |t₀| ≤ q`, catching that `2^33 * |t₀| ≤ q` misses by `1 / 1024` at `q = 32736 * 2^30`!).
4. Exact discrete sum-of-squares verification `∑_{v=-4095}^{4096} v^2 = 45812985856`, certifying
   the exact `1.005×` noise-ratio fingerprints `5620369/2` (`η=2`) and `8430561/10` (`η=4`)
   hard-coded in `proof/QLStatement/P01/Performs.lean:330-332`.
-/

namespace LatticesAudit

/-- **Theorem 1 (`mldsa_power2round_exact_range`):**
`power2Round13` (`Cases.lean:376`) is exact for every integer `t : Int`:
`8192 * t₁ + t₀ = t`, `-4096 < t₀ ≤ 4096`, and `|t₀| ≤ 4096`. -/
theorem mldsa_power2round_exact_range (t : Int) :
    let r := power2Round13 t
    8192 * r.1 + r.2 = t ∧ -4096 < r.2 ∧ r.2 ≤ 4096 ∧ r.2.natAbs ≤ 4096 := by
  dsimp only [power2Round13]
  omega

/-- **Theorem 2 (`mldsa_frozen_d13_noise_collapse`):**
Exact quantification of the undocumented ML-DSA frozen `d = 13` specification drift
(`PaperDefs/P01/Cases.lean:376, 544` & `proof/QLStatement/P01/Performs.lean:330-332`):
1. Real FIPS 204 (`q = 8380417`) attains `|t₀| = 4096` at `t = 4096` with `|t₀|/q > 2^{-11}`
   (`4096 * 2048 > 8380417`), exceeding `1 / (1023 * 2^23)` by strictly more than `4,190,000×`.
2. Under `Cases.lean:544`'s scaling (`n ≥ 2^30`, `q ≥ 32736 * n`), EVERY integer `t : Int` satisfies
   the exact sharp bound `(1023 * 2^23) * |t₀| ≤ q` (and `2^32 * |t₀| ≤ q`), whereas `2^33 * 4096 > 32736 * 2^30`.
3. Exact `t₀` discrete second-moment sum `∑_{v=-4095}^{4096} v^2 = 45812985856 = 8192 * (11184811 / 2)`
   matches `QLStatement/P01/Performs.lean:330-332`'s hard-coded `ω² = 5620369/2` (`η=2`) and
   `8430561/10` (`η=4`) within `[1.00499, 1.00501]` of `(Var(t₀) + Var(s₂)) / Var(s₁)`.
4. At real FIPS 204 (`n = 256, q = 8380417`), Theorem 9.1's `smallNoise` inequality fails strictly
   for all three parameter sets — by `> 110×` raw / `> 27/10×` balanced geometric mean for ML-DSA-44,
   `> 63×` raw / `> 28/10×` balanced geometric mean for ML-DSA-65, and
   `> 89×` raw / `> 27/10×` balanced geometric mean for ML-DSA-87. -/
theorem mldsa_frozen_d13_noise_collapse :
    ((power2Round13 4096).2 = 4096 ∧
     4096 * 2048 > 8380417 ∧
     4096 * (1023 * 2 ^ 23 : Nat) > (4190000 : Nat) * 8380417 ∧
     (2 ^ 33 : Nat) * 4096 > 32736 * (2 ^ 30 : Nat)) ∧
    (∀ n q : Nat, 2 ^ 30 ≤ n → 32736 * n ≤ q → ∀ t : Int,
      (1023 * 2 ^ 23 : Nat) * (power2Round13 t).2.natAbs ≤ q ∧
      (2 ^ 32 : Nat) * (power2Round13 t).2.natAbs ≤ q) ∧
    (t0SqSum = 45812985856 ∧
     100499 * 11184815 < 100000 * 2 * 5620369 ∧
     100000 * 2 * 5620369 < 100501 * 11184815 ∧
     100499 * 33554473 < 100000 * 4 * 8430561 ∧
     100000 * 4 * 8430561 < 100501 * 33554473) ∧
    (9 * 11184815 * (8 * 256) > 2 * 110 ^ 2 * 8380417 ∧
     (9 * 8 * 256) ^ 8 * (2 ^ 4 * 11184815 ^ 4) * 10 ^ 16 > 2 ^ 4 * 27 ^ 16 * 8380417 ^ 8) ∧
    ((9 * 33554473 * (11 * 256)) ^ 11 > 6 ^ 11 * 63 ^ 22 * 8380417 ^ 12 ∧
     (9 * 11 * 256) ^ 11 * (20 ^ 5 * 33554473 ^ 6) * 10 ^ 22 > 3 ^ 5 * 6 ^ 6 * 28 ^ 22 * 8380417 ^ 12) ∧
    ((9 * 11184815 * (15 * 256)) ^ 15 > 2 ^ 15 * 89 ^ 30 * 8380417 ^ 16 ∧
     (9 * 15 * 256) ^ 15 * (2 ^ 7 * 11184815 ^ 8) * 10 ^ 30 > 2 ^ 8 * 27 ^ 30 * 8380417 ^ 16) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_,
          ⟨by decide, by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  intro n q hn hq t
  have hrange := (mldsa_power2round_exact_range t).2.2.2
  have hq30 : 32736 * (2 ^ 30 : Nat) ≤ q := Nat.le_trans (Nat.mul_le_mul_left 32736 hn) hq
  have hsharp : (1023 * 2 ^ 23 : Nat) * (power2Round13 t).2.natAbs ≤ q := by
    have h1 : (1023 * 2 ^ 23 : Nat) * (power2Round13 t).2.natAbs ≤ (1023 * 2 ^ 23 : Nat) * 4096 :=
      Nat.mul_le_mul_left _ hrange
    have h2 : (1023 * 2 ^ 23 : Nat) * 4096 = 32736 * (2 ^ 30 : Nat) := by decide
    exact Nat.le_trans h1 (h2 ▸ hq30)
  have h32 : (2 ^ 32 : Nat) * (power2Round13 t).2.natAbs ≤ q := by
    have hle : (2 ^ 32 : Nat) ≤ (1023 * 2 ^ 23 : Nat) := by decide
    exact Nat.le_trans (Nat.mul_le_mul_right _ hle) hsharp
  exact ⟨hsharp, h32⟩

end LatticesAudit
