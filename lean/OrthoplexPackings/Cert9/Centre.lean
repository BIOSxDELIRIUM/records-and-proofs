import OrthoplexPackings.Cert9.Data

/-! # 50 subspaces of dimension 4 in `ℝ ^ 9`: the centre and the groups -/

namespace Orthoplex.Cert9

theorem centre_isRow : ∀ i < 50 * 4, isRow data.h 9 (data.X i) = true := by decide +kernel

theorem jacobian_isRow : ∀ i < 2 * 770, isRow data.b (4 * 9) (data.J i) = true := by decide +kernel

theorem inverse_small : allTo 770 (fun j => smallDigits data.W 770 data.u (data.T j)) = true := by decide +kernel

theorem le_D : ∀ i < 50, ∀ a < 4, ∀ c < 9, (data.x i a c).natAbs ≤ data.D := by decide +kernel

theorem gram : ∀ i < 50, ∀ a < 4, ∀ b < 4,
    (data.ip i i a b - if a = b then (data.D : ℤ) ^ 2 else 0).natAbs * 2 ^ 200 ≤ data.D ^ 2 := by decide +kernel

theorem groups : data.Groups sizes fun i j => index.get (50 * i + j) where
  count := by decide +kernel
  group_lt := by decide +kernel
  last := by decide +kernel
  cover := by decide +kernel
  inside := by decide +kernel

end Orthoplex.Cert9
