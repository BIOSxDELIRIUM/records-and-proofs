import OrthoplexPackings.Cert10n3.Data

/-! # 57 subspaces of dimension 3 in `ℝ ^ 10`: the centre and the groups -/

namespace Orthoplex.Cert10n3

theorem centre_isRow : ∀ i < 57 * 3, isRow data.h 10 (data.X i) = true := by decide +kernel

theorem jacobian_isRow : ∀ i < 2 * 533, isRow data.b (3 * 10) (data.J i) = true := by decide +kernel

theorem inverse_small : allTo 533 (fun j => smallDigits data.W 533 data.u (data.T j)) = true := by decide +kernel

theorem le_D : ∀ i < 57, ∀ a < 3, ∀ c < 10, (data.x i a c).natAbs ≤ data.D := by decide +kernel

theorem gram : ∀ i < 57, ∀ a < 3, ∀ b < 3,
    (data.ip i i a b - if a = b then (data.D : ℤ) ^ 2 else 0).natAbs * 2 ^ 200 ≤ data.D ^ 2 := by decide +kernel

theorem groups : data.Groups sizes fun i j => index.get (57 * i + j) where
  count := by decide +kernel
  group_lt := by decide +kernel
  last := by decide +kernel
  cover := by decide +kernel
  inside := by decide +kernel

end Orthoplex.Cert10n3
