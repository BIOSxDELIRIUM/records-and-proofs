import OrthoplexPackings.Cert8n3.Data

/-! # 39 subspaces of dimension 3 in `ℝ ^ 8`: the centre and the groups -/

namespace Orthoplex.Cert8n3

theorem centre_isRow : ∀ i < 39 * 3, isRow data.h 8 (data.X i) = true := by decide +kernel

theorem jacobian_isRow : ∀ i < 2 * 409, isRow data.b (3 * 8) (data.J i) = true := by decide +kernel

theorem inverse_small : allTo 409 (fun j => smallDigits data.W 409 data.u (data.T j)) = true := by decide +kernel

theorem le_D : ∀ i < 39, ∀ a < 3, ∀ c < 8, (data.x i a c).natAbs ≤ data.D := by decide +kernel

theorem gram : ∀ i < 39, ∀ a < 3, ∀ b < 3,
    (data.ip i i a b - if a = b then (data.D : ℤ) ^ 2 else 0).natAbs * 2 ^ 200 ≤ data.D ^ 2 := by decide +kernel

theorem groups : data.Groups sizes fun i j => index.get (39 * i + j) where
  count := by decide +kernel
  group_lt := by decide +kernel
  last := by decide +kernel
  cover := by decide +kernel
  inside := by decide +kernel

end Orthoplex.Cert8n3
