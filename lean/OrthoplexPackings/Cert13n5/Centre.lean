import OrthoplexPackings.Cert13n5.Data

/-! # 92 subspaces of dimension 5 in `ℝ ^ 13`: the centre and the groups -/

namespace Orthoplex.Cert13n5

theorem centre_isRow : ∀ i < 92 * 5, isRow data.h 13 (data.X i) = true := by decide +kernel

theorem jacobian_isRow : ∀ i < 2 * 434, isRow data.b (5 * 13) (data.J i) = true := by decide +kernel

theorem inverse_small : allTo 434 (fun j => smallDigits data.W 434 data.u (data.T j)) = true := by decide +kernel

theorem le_D : ∀ i < 92, ∀ a < 5, ∀ c < 13, (data.x i a c).natAbs ≤ data.D := by decide +kernel

theorem gram : ∀ i < 92, ∀ a < 5, ∀ b < 5,
    (data.ip i i a b - if a = b then (data.D : ℤ) ^ 2 else 0).natAbs * 2 ^ 200 ≤ data.D ^ 2 := by decide +kernel

theorem groups : data.Groups sizes fun i j => index.get (92 * i + j) where
  count := by decide +kernel
  group_lt := by decide +kernel
  last := by decide +kernel
  cover := by decide +kernel
  inside := by decide +kernel

end Orthoplex.Cert13n5
