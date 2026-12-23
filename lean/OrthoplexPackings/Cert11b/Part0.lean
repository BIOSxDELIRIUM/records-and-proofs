import OrthoplexPackings.Cert11b.Data

namespace Orthoplex.Cert11b

theorem equations0 : ∀ j < 55, 55 * 0 + j < 1347 → data.Equation (55 * 0 + j) := by decide +kernel
theorem rows0 : ∀ j < 55, 55 * 0 + j < 1347 → data.row (55 * 0 + j) = true := by decide +kernel
theorem equations1 : ∀ j < 55, 55 * 1 + j < 1347 → data.Equation (55 * 1 + j) := by decide +kernel
theorem rows1 : ∀ j < 55, 55 * 1 + j < 1347 → data.row (55 * 1 + j) = true := by decide +kernel

end Orthoplex.Cert11b
