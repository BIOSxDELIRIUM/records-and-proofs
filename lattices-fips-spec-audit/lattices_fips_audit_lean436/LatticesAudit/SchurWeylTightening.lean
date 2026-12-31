import LatticesAudit.Defs

/-!
# Schur–Weyl Dimension Tightening & `ToldDegree.lean` Exponent Collapse

Formally certifies the exact algebraic exponent tightenings reflecting:
- `proof/QL/P01/Weyl/Dim.lean:671` (`dimV_smul_ω_le`: exponent `g * (δ - g) ≤ δ^2 / 4`)
- `proof/QL/P01/Weyl/Dim.lean:691` (`dimV_le`: exponent `δ * (δ - 1) / 2 < δ^2 / 2`)
vs. the unpropagated `δ^2` / `δ^4` / `s^8` slacks in:
- `proof/QL/P01/MaxSlope/Exist.lean:231, 250, 267` (`(2 + dualityExponent)^(δ^2)`)
- `PaperDefs/P01/PartThree.lean:144` (`rankBound`)
- `proof/QL/Minimal/ToldDegree.lean:35, 50` (`shape_pow`, `levelAll_shape_le`, and `ad3002` `#70`).
-/

namespace LatticesAudit

/-- Exact triangular Weyl dimension exponent `w(δ) = δ * (δ - 1) / 2` from `Weyl/Dim.lean:691`. -/
def weylExp (δ : Nat) : Nat := δ * (δ - 1) / 2

private theorem two_mul_weylExp (δ : Nat) : 2 * weylExp δ = δ * (δ - 1) := by
  dsimp only [weylExp]
  have heven : 2 ∣ δ * (δ - 1) := by
    cases δ with
    | zero => exact ⟨0, rfl⟩
    | succ k =>
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · refine ⟨(k + 1) * (k / 2), ?_⟩
        have hk : k = 2 * (k / 2) := by omega
        grind
      · refine ⟨((k + 1) / 2) * k, ?_⟩
        have hk : k + 1 = 2 * ((k + 1) / 2) := by omega
        grind
  exact Nat.mul_div_cancel' heven

/-- **Theorem 5 (`schur_weyl_exponent_tightening`):**
Universal algebraic inequalities certifying the exact Schur–Weyl tightening gaps:
1. Fundamental-weight `4×` tightening (`Weyl/Dim.lean:671` vs `Exist.lean:231`):
   `∀ δ g, g ≤ δ → 4 * (g * (δ - g)) ≤ δ * δ`, and for odd `δ = 2*t + 1`, `4 * (g * (δ - g)) + 1 ≤ δ * δ`.
   Consequently, `((m + 1)^(g * (δ - g)))^4 ≤ (m + 1)^(δ * δ)` for all `m, δ, g` (`g ≤ δ`).
2. General-shape `> 2×` tightening (`Weyl/Dim.lean:691`):
   `∀ δ ≥ 2, 2 * weylExp δ = δ * (δ - 1) ∧ 2 * weylExp δ < δ * δ`.
3. `ToldDegree.lean:35` `shape_pow` exponent collapse:
   replacing `s^2` by `weylExp s` strictly reduces the squared exponent by:
   - `> 4×` for all `s ≥ 2, a ≥ 1`: `4 * (weylExp s * a + (weylExp s) ^ 2) ^ 2 < (s ^ 2 * a + s ^ 4) ^ 2`,
   - `> 64/9×` (`> 7.11×`) whenever `a ≤ s^2`: `64 * (weylExp s * a + (weylExp s) ^ 2) ^ 2 < 9 * (s ^ 2 * a + s ^ 4) ^ 2`,
   - `> 9×` whenever `2 * a ≤ s^2`: `9 * (weylExp s * a + (weylExp s) ^ 2) ^ 2 < (s ^ 2 * a + s ^ 4) ^ 2`.
4. `ToldDegree.lean:50` (`ad3002` `#70`) exact `rank^8` blowup mechanism:
   `∀ s ≥ 1, ∀ a ≥ 1, s ^ 2 * a + s ^ 4 ≤ 2 * s ^ 4 * a ∧ (s ^ 2 * a + s ^ 4) ^ 2 ≤ 4 * s ^ 8 * a ^ 2`. -/
theorem schur_weyl_exponent_tightening :
    (∀ δ g : Nat, g ≤ δ → 4 * (g * (δ - g)) ≤ δ * δ) ∧
    (∀ t g : Nat, g ≤ 2 * t + 1 → 4 * (g * (2 * t + 1 - g)) + 1 ≤ (2 * t + 1) * (2 * t + 1)) ∧
    (∀ m δ g : Nat, g ≤ δ → ((m + 1) ^ (g * (δ - g))) ^ 4 ≤ (m + 1) ^ (δ * δ)) ∧
    (∀ δ : Nat, 2 ≤ δ → 2 * weylExp δ = δ * (δ - 1) ∧ 2 * weylExp δ < δ * δ) ∧
    (∀ s a : Nat, 2 ≤ s → 1 ≤ a →
      4 * (weylExp s * a + (weylExp s) ^ 2) ^ 2 < (s ^ 2 * a + s ^ 4) ^ 2) ∧
    (∀ s a : Nat, 2 ≤ s → 1 ≤ a → a ≤ s ^ 2 →
      64 * (weylExp s * a + (weylExp s) ^ 2) ^ 2 < 9 * (s ^ 2 * a + s ^ 4) ^ 2) ∧
    (∀ s a : Nat, 2 ≤ s → 1 ≤ a → 2 * a ≤ s ^ 2 →
      9 * (weylExp s * a + (weylExp s) ^ 2) ^ 2 < (s ^ 2 * a + s ^ 4) ^ 2) ∧
    (∀ s a : Nat, 1 ≤ s → 1 ≤ a →
      s ^ 2 * a + s ^ 4 ≤ 2 * s ^ 4 * a ∧ (s ^ 2 * a + s ^ 4) ^ 2 ≤ 4 * s ^ 8 * a ^ 2) := by
  have hfund : ∀ δ g : Nat, g ≤ δ → 4 * (g * (δ - g)) ≤ δ * δ := by
    intro δ g hg
    obtain ⟨k, rfl⟩ : ∃ k, δ = g + k := ⟨δ - g, by omega⟩
    have hsub : g + k - g = k := by omega
    rw [hsub]
    have hsq : 0 ≤ ((g : Int) - (k : Int)) * ((g : Int) - (k : Int)) := by
      cases Int.le_total (k : Int) (g : Int) with
      | inl h => exact Int.mul_nonneg (by omega) (by omega)
      | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hint : ((4 * (g * k) : Nat) : Int) ≤ (((g + k) * (g + k) : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_add]
      grind
    exact Int.ofNat_le.mp hint
  have hweyl_lt : ∀ s : Nat, 2 ≤ s → 2 * weylExp s < s ^ 2 := by
    intro s hs
    have heq := two_mul_weylExp s
    rw [heq]
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    grind
  refine ⟨hfund, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t g hg
    obtain ⟨k, hk⟩ : ∃ k, 2 * t + 1 = g + k := ⟨2 * t + 1 - g, by omega⟩
    have hsub : 2 * t + 1 - g = k := by omega
    rw [hsub, hk]
    have hdiff : 1 ≤ ((g : Int) - (k : Int)) * ((g : Int) - (k : Int)) := by
      cases Int.le_total (k : Int) (g : Int) with
      | inl h =>
        have hpos : (1 : Int) ≤ (g : Int) - (k : Int) := by omega
        exact Int.mul_le_mul hpos hpos (by decide) (by omega)
      | inr h =>
        have hneg : (1 : Int) ≤ (k : Int) - (g : Int) := by omega
        have hmul := Int.mul_le_mul hneg hneg (by decide) (by omega)
        grind
    have hint : ((4 * (g * k) + 1 : Nat) : Int) ≤ (((g + k) * (g + k) : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_add]
      grind
    exact Int.ofNat_le.mp hint
  · intro m δ g hg
    rw [← Nat.pow_mul, Nat.mul_comm (g * (δ - g)) 4]
    exact Nat.pow_le_pow_right (Nat.succ_pos m) (hfund δ g hg)
  · intro δ hδ
    have heq := two_mul_weylExp δ
    have hlt := hweyl_lt δ hδ
    refine ⟨heq, ?_⟩
    grind
  · intro s a hs ha
    have hlt := hweyl_lt s hs
    have h1 : 2 * (weylExp s * a) < s ^ 2 * a := by
      have := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < a)
      grind
    have h2 : 4 * (weylExp s) ^ 2 < s ^ 4 := by
      have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      grind
    have hsum : 2 * (weylExp s * a + (weylExp s) ^ 2) < s ^ 2 * a + s ^ 4 := by omega
    have hsq := Nat.mul_lt_mul_of_lt_of_lt hsum hsum
    grind
  · intro s a hs ha ha_le
    have hlt := hweyl_lt s hs
    have h1 : 8 * (weylExp s * a) < 4 * (s ^ 2 * a) := by
      have := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < a)
      grind
    have h2 : 8 * (weylExp s) ^ 2 < 2 * s ^ 4 := by
      have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      grind
    have h3 : s ^ 2 * a ≤ s ^ 4 := by
      have := Nat.mul_le_mul_left (s ^ 2) ha_le
      grind
    have hsum : 8 * (weylExp s * a + (weylExp s) ^ 2) < 3 * (s ^ 2 * a + s ^ 4) := by omega
    have hsq := Nat.mul_lt_mul_of_lt_of_lt hsum hsum
    grind
  · intro s a hs ha ha_le
    have hlt := hweyl_lt s hs
    have h1 : 6 * (weylExp s * a) < 3 * (s ^ 2 * a) := by
      have := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < a)
      grind
    have h2' : 12 * (weylExp s) ^ 2 < 3 * s ^ 4 := by
      have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      grind
    have h3 : 2 * (s ^ 2 * a) ≤ s ^ 4 := by
      have := Nat.mul_le_mul_left (s ^ 2) ha_le
      grind
    have hsum : 3 * (weylExp s * a + (weylExp s) ^ 2) < s ^ 2 * a + s ^ 4 := by omega
    have hsq := Nat.mul_lt_mul_of_lt_of_lt hsum hsum
    grind
  · intro s a hs ha
    have hs2 : s ^ 2 ≤ s ^ 4 := by
      have h1 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s (by omega)
      have h2 := Nat.mul_le_mul_left (s ^ 2) h1
      grind
    have h1 : s ^ 2 * a ≤ s ^ 4 * a := Nat.mul_le_mul_right a hs2
    have h2 : s ^ 4 ≤ s ^ 4 * a := Nat.le_mul_of_pos_right (s ^ 4) (by omega)
    have hsum : s ^ 2 * a + s ^ 4 ≤ 2 * s ^ 4 * a := by
      rw [Nat.mul_assoc]
      omega
    refine ⟨hsum, ?_⟩
    have hsq := Nat.mul_le_mul hsum hsum
    grind

end LatticesAudit
