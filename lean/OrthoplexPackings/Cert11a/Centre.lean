import OrthoplexPackings.Cert11a.Data

/-! # 70 subspaces of dimension 4 in `ℝ ^ 11`: the centre and the groups -/

namespace Orthoplex.Cert11a

theorem centre_isRow : ∀ i < 70 * 4, isRow data.h 11 (data.X i) = true := by decide +kernel

theorem jacobian_isRow : ∀ i < 2 * 1268, isRow data.b (4 * 11) (data.J i) = true := by decide +kernel

theorem inverse_small : allTo 1268 (fun j => smallDigits data.W 1268 data.u (data.T j)) = true := by decide +kernel

theorem le_D : ∀ i < 70, ∀ a < 4, ∀ c < 11, (data.x i a c).natAbs ≤ data.D := by decide +kernel

theorem gram : ∀ i < 70, ∀ a < 4, ∀ b < 4,
    (data.ip i i a b - if a = b then (data.D : ℤ) ^ 2 else 0).natAbs * 2 ^ 200 ≤ data.D ^ 2 := by decide +kernel

theorem groups : data.Groups sizes fun i j => index.get (70 * i + j) where
  count := by decide +kernel
  group_lt := by decide +kernel
  last := by decide +kernel
  cover := by decide +kernel
  inside := by decide +kernel

end Orthoplex.Cert11a
