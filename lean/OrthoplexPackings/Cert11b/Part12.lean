import OrthoplexPackings.Cert11b.Data

namespace Orthoplex.Cert11b

theorem equations24 : ∀ j < 55, 55 * 24 + j < 1347 → data.Equation (55 * 24 + j) := by decide +kernel
theorem rows24 : ∀ j < 55, 55 * 24 + j < 1347 → data.row (55 * 24 + j) = true := by decide +kernel

end Orthoplex.Cert11b
