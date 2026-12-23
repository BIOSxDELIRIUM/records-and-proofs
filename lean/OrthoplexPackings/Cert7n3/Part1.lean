import OrthoplexPackings.Cert7n3.Data

namespace Orthoplex.Cert7n3

theorem equations2 : ∀ j < 55, 55 * 2 + j < 284 → data.Equation (55 * 2 + j) := by decide +kernel
theorem rows2 : ∀ j < 55, 55 * 2 + j < 284 → data.row (55 * 2 + j) = true := by decide +kernel
theorem equations3 : ∀ j < 55, 55 * 3 + j < 284 → data.Equation (55 * 3 + j) := by decide +kernel
theorem rows3 : ∀ j < 55, 55 * 3 + j < 284 → data.row (55 * 3 + j) = true := by decide +kernel

end Orthoplex.Cert7n3
