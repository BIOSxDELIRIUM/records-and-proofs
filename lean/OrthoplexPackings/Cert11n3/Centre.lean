import OrthoplexPackings.Cert11n3.Data

/-! # 67 subspaces of dimension 3 in `ℝ ^ 11`: the centre and the groups -/

namespace Orthoplex.Cert11n3

theorem centre_isRow : ∀ i < 67 * 3, isRow data.h 11 (data.X i) = true := by decide +kernel

theorem jacobian_isRow : ∀ i < 2 * 471, isRow data.b (3 * 11) (data.J i) = true := by decide +kernel

theorem inverse_small : allTo 471 (fun j => smallDigits data.W 471 data.u (data.T j)) = true := by decide +kernel

theorem le_D : ∀ i < 67, ∀ a < 3, ∀ c < 11, (data.x i a c).natAbs ≤ data.D := by decide +kernel

theorem gram : ∀ i < 67, ∀ a < 3, ∀ b < 3,
    (data.ip i i a b - if a = b then (data.D : ℤ) ^ 2 else 0).natAbs * 2 ^ 200 ≤ data.D ^ 2 := by decide +kernel

theorem groups : data.Groups sizes fun i j => index.get (67 * i + j) where
  count := by decide +kernel
  group_lt := by decide +kernel
  last := by decide +kernel
  cover := by decide +kernel
  inside := by decide +kernel

end Orthoplex.Cert11n3
