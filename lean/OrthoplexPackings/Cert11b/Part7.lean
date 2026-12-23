import OrthoplexPackings.Cert11b.Data

namespace Orthoplex.Cert11b

theorem equations14 : ∀ j < 55, 55 * 14 + j < 1347 → data.Equation (55 * 14 + j) := by decide +kernel
theorem rows14 : ∀ j < 55, 55 * 14 + j < 1347 → data.row (55 * 14 + j) = true := by decide +kernel
theorem equations15 : ∀ j < 55, 55 * 15 + j < 1347 → data.Equation (55 * 15 + j) := by decide +kernel
theorem rows15 : ∀ j < 55, 55 * 15 + j < 1347 → data.row (55 * 15 + j) = true := by decide +kernel

end Orthoplex.Cert11b
