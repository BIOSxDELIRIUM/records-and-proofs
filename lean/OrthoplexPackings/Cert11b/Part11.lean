import OrthoplexPackings.Cert11b.Data

namespace Orthoplex.Cert11b

theorem equations22 : ∀ j < 55, 55 * 22 + j < 1347 → data.Equation (55 * 22 + j) := by decide +kernel
theorem rows22 : ∀ j < 55, 55 * 22 + j < 1347 → data.row (55 * 22 + j) = true := by decide +kernel
theorem equations23 : ∀ j < 55, 55 * 23 + j < 1347 → data.Equation (55 * 23 + j) := by decide +kernel
theorem rows23 : ∀ j < 55, 55 * 23 + j < 1347 → data.row (55 * 23 + j) = true := by decide +kernel

end Orthoplex.Cert11b
