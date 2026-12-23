import OrthoplexPackings.Cert7n2.Data

/-! # 29 subspaces of dimension 2 in `ℝ ^ 7`: the centre and the groups -/

namespace Orthoplex.Cert7n2

theorem centre_isRow : ∀ i < 29 * 2, isRow data.h 7 (data.X i) = true := by decide +kernel

theorem jacobian_isRow : ∀ i < 2 * 167, isRow data.b (2 * 7) (data.J i) = true := by decide +kernel

theorem inverse_small : allTo 167 (fun j => smallDigits data.W 167 data.u (data.T j)) = true := by decide +kernel

theorem le_D : ∀ i < 29, ∀ a < 2, ∀ c < 7, (data.x i a c).natAbs ≤ data.D := by decide +kernel

theorem gram : ∀ i < 29, ∀ a < 2, ∀ b < 2,
    (data.ip i i a b - if a = b then (data.D : ℤ) ^ 2 else 0).natAbs * 2 ^ 200 ≤ data.D ^ 2 := by decide +kernel

theorem groups : data.Groups sizes fun i j => index.get (29 * i + j) where
  count := by decide +kernel
  group_lt := by decide +kernel
  last := by decide +kernel
  cover := by decide +kernel
  inside := by decide +kernel

end Orthoplex.Cert7n2
