import LatticesAudit.Defs

/-!
# ML-KEM (FIPS 203) Growing `uBits` & Exact Rounding-Moment Theorems

Formally certifies:
1. Under `Cases.lean:526`'s hypothesis `q ≥ 13 * n` (`n = 2^a`) and `2^du * q ≤ 3329 * 2^uBits`:
   - For `d_u = 10` (ML-KEM-512, ML-KEM-768), `uBits ≥ a + 2` UNIVERSALLY for all `a : Nat`
     (in particular `uBits ≥ 32` for `n ≥ 2^30`, vs fixed `d_u = 10` in FIPS 203!).
   - For `d_u = 11` (ML-KEM-1024), `uBits ≥ a + 3` UNIVERSALLY for all `a : Nat`
     (in particular `uBits ≥ 33` for `n ≥ 2^30`, vs fixed `d_u = 11` in FIPS 203!).
   - At the upper modulus boundary `q = 2^n`, `uBits ≥ n - 1` (`d_u = 10`) and `uBits ≥ n` (`d_u = 11`).
2. Exact FIPS 203 (`q = 3329`) rounding error moments over ALL `3329` residues `x ∈ [0, 3328]`:
   - `d_u = 10`: `∀ x < 3329, |fipsRoundErr 3329 10 x| ≤ 2` and `∑_{x=0}^{3328} (fipsRoundErr 3329 10 x)^2 = 3076`.
   - `d_u = 11`: `∀ x < 3329, |fipsRoundErr 3329 11 x| ≤ 1` and `∑_{x=0}^{3328} (fipsRoundErr 3329 11 x)^2 = 1281`.
   - Exact `Decompress_1` values: `fipsDecompressBit 3329 false = 0` and `fipsDecompressBit 3329 true = 1665`.
-/

namespace LatticesAudit

private theorem pow2_le_of_lt {x y : Nat} (h : x < y) : 2 ^ x * 2 ≤ 2 ^ y := by
  have h1 : x + 1 ≤ y := h
  have h2 : 2 ^ (x + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by decide) h1
  rw [Nat.pow_succ] at h2
  exact h2

/-- **Theorem 3 (`mlkem_ubits_forced_growth`):**
Exact universal lower bounds on `uBits` forced by `PaperDefs/P01/Cases.lean:526`
(`2^du * q ≤ 3329 * 2^uBits` with `q ≥ 13 * 2^a`), proving linear bit-width growth with `log₂ n`
(vs fixed `d_u ∈ {10, 11}` in NIST FIPS 203). -/
theorem mlkem_ubits_forced_growth :
    (∀ a q uBits : Nat, 13 * (2 ^ a) ≤ q →
      (2 ^ 10 * q ≤ 3329 * 2 ^ uBits → a + 2 ≤ uBits) ∧
      (2 ^ 11 * q ≤ 3329 * 2 ^ uBits → a + 3 ≤ uBits)) ∧
    (∀ n q uBits : Nat, 2 ^ 30 ≤ n → 13 * n ≤ q →
      (2 ^ 10 * q ≤ 3329 * 2 ^ uBits → 32 ≤ uBits) ∧
      (2 ^ 11 * q ≤ 3329 * 2 ^ uBits → 33 ≤ uBits)) ∧
    (∀ n uBits : Nat, 1 ≤ n →
      (2 ^ 10 * 2 ^ n ≤ 3329 * 2 ^ uBits → n - 1 ≤ uBits) ∧
      (2 ^ 11 * 2 ^ n ≤ 3329 * 2 ^ uBits → n ≤ uBits)) := by
  have hgen : ∀ a q uBits : Nat, 13 * (2 ^ a) ≤ q →
      (2 ^ 10 * q ≤ 3329 * 2 ^ uBits → a + 2 ≤ uBits) ∧
      (2 ^ 11 * q ≤ 3329 * 2 ^ uBits → a + 3 ≤ uBits) := by
    intro a q uBits hq
    constructor
    · intro hcmp
      by_cases h : a + 2 ≤ uBits
      · exact h
      · have hlt : uBits ≤ a + 1 := by omega
        have hpow : 2 ^ uBits ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) hlt
        have hlow : 2 ^ 10 * (13 * 2 ^ a) ≤ 2 ^ 10 * q := Nat.mul_le_mul_left _ hq
        have hupp : 3329 * 2 ^ uBits ≤ 3329 * 2 ^ (a + 1) := Nat.mul_le_mul_left _ hpow
        have hchain : 2 ^ 10 * (13 * 2 ^ a) ≤ 3329 * 2 ^ (a + 1) :=
          Nat.le_trans hlow (Nat.le_trans hcmp hupp)
        have hlhs : 2 ^ 10 * (13 * 2 ^ a) = 13312 * 2 ^ a := by
          rw [← Nat.mul_assoc]
        have hrhs : 3329 * 2 ^ (a + 1) = 6658 * 2 ^ a := by
          rw [Nat.pow_succ]; omega
        have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
        rw [hlhs, hrhs] at hchain
        have h13 : 13312 ≤ 6658 := Nat.le_of_mul_le_mul_right hchain hpos
        omega
    · intro hcmp
      by_cases h : a + 3 ≤ uBits
      · exact h
      · have hlt : uBits ≤ a + 2 := by omega
        have hpow : 2 ^ uBits ≤ 2 ^ (a + 2) := Nat.pow_le_pow_right (by decide) hlt
        have hlow : 2 ^ 11 * (13 * 2 ^ a) ≤ 2 ^ 11 * q := Nat.mul_le_mul_left _ hq
        have hupp : 3329 * 2 ^ uBits ≤ 3329 * 2 ^ (a + 2) := Nat.mul_le_mul_left _ hpow
        have hchain : 2 ^ 11 * (13 * 2 ^ a) ≤ 3329 * 2 ^ (a + 2) :=
          Nat.le_trans hlow (Nat.le_trans hcmp hupp)
        have hlhs : 2 ^ 11 * (13 * 2 ^ a) = 26624 * 2 ^ a := by
          rw [← Nat.mul_assoc]
        have hrhs : 3329 * 2 ^ (a + 2) = 13316 * 2 ^ a := by
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
        rw [hlhs, hrhs] at hchain
        have h26 : 26624 ≤ 13316 := Nat.le_of_mul_le_mul_right hchain hpos
        omega
  refine ⟨hgen, ?_, ?_⟩
  · intro n q uBits hn hq
    exact hgen 30 q uBits (Nat.le_trans (Nat.mul_le_mul_left 13 hn) hq)
  · intro n uBits hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    constructor
    · intro hcmp
      by_cases h : m ≤ uBits
      · omega
      · have hpow : 2 ^ uBits * 2 ≤ 2 ^ m := pow2_le_of_lt (by omega)
        have h1 : 2 ^ 10 * 2 ^ (m + 1) = 2048 * 2 ^ m := by rw [Nat.pow_succ]; omega
        have h2 : 3329 * 2 ^ uBits * 2 ≤ 3329 * 2 ^ m := by
          have := Nat.mul_le_mul_left 3329 hpow
          omega
        rw [h1] at hcmp
        have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
        have h3 : 4096 * 2 ^ m ≤ 3329 * 2 ^ m := by omega
        have h4 : 4096 ≤ 3329 := Nat.le_of_mul_le_mul_right h3 hpos
        omega
    · intro hcmp
      by_cases h : m + 1 ≤ uBits
      · exact h
      · have hlt : uBits ≤ m := by omega
        have hpow : 2 ^ uBits ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hlt
        have h1 : 2 ^ 11 * 2 ^ (m + 1) = 4096 * 2 ^ m := by rw [Nat.pow_succ]; omega
        have h2 : 3329 * 2 ^ uBits ≤ 3329 * 2 ^ m := Nat.mul_le_mul_left 3329 hpow
        rw [h1] at hcmp
        have hpos : 0 < 2 ^ m := Nat.pow_pos (by decide)
        have h3 : 4096 * 2 ^ m ≤ 3329 * 2 ^ m := Nat.le_trans hcmp h2
        have h4 : 4096 ≤ 3329 := Nat.le_of_mul_le_mul_right h3 hpos
        omega

/-- **Theorem 4 (`mlkem_fips203_exact_rounding_moments`):**
Exact verification over ALL `3329` residues of NIST FIPS 203 (`q = 3329`) matching
`proof/QLStatement/P01/Keys/MLKEM.lean:186-190`:
1. `d_u = 10`: `max |roundErr| = 2`, `∀ x < 3329, |roundErr| ≤ 2`, and `∑_{x=0}^{3328} roundErr(x)^2 = 3076`.
2. `d_u = 11`: `max |roundErr| = 1`, `∀ x < 3329, |roundErr| ≤ 1`, and `∑_{x=0}^{3328} roundErr(x)^2 = 1281`.
3. `Decompress_1(0) = 0` and `Decompress_1(1) = 1665 = ⌈3329 / 2⌋`. -/
theorem mlkem_fips203_exact_rounding_moments :
    (fips203ErrMax 10 = 2 ∧
     (∀ x : Nat, x < 3329 → (fipsRoundErr 3329 10 (x : Int)).natAbs ≤ 2) ∧
     fips203ErrSqSum 10 = 3076) ∧
    (fips203ErrMax 11 = 1 ∧
     (∀ x : Nat, x < 3329 → (fipsRoundErr 3329 11 (x : Int)).natAbs ≤ 1) ∧
     fips203ErrSqSum 11 = 1281) ∧
    (fipsDecompressBit 3329 false = 0 ∧ fipsDecompressBit 3329 true = 1665) := by
  have hmax10 : fips203ErrMax 10 = 2 := by decide
  have hmax11 : fips203ErrMax 11 = 1 := by decide
  refine ⟨⟨hmax10, ?_, by decide⟩, ⟨hmax11, ?_, by decide⟩, ⟨by decide, by decide⟩⟩
  · intro x hx
    have hle := maxTree_ge_elem 0 12 (fun i => if i < 3329 then (fipsRoundErr 3329 10 (i : Int)).natAbs else 0) x (by omega)
    simp only [Nat.zero_add, hx, ite_true] at hle
    exact Nat.le_trans hle (Nat.le_of_eq hmax10)
  · intro x hx
    have hle := maxTree_ge_elem 0 12 (fun i => if i < 3329 then (fipsRoundErr 3329 11 (i : Int)).natAbs else 0) x (by omega)
    simp only [Nat.zero_add, hx, ite_true] at hle
    exact Nat.le_trans hle (Nat.le_of_eq hmax11)

end LatticesAudit
