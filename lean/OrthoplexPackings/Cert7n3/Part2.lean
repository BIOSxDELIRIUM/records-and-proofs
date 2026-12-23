import OrthoplexPackings.Cert7n3.Data

namespace Orthoplex.Cert7n3

theorem equations4 : ∀ j < 55, 55 * 4 + j < 284 → data.Equation (55 * 4 + j) := by decide +kernel
theorem rows4 : ∀ j < 55, 55 * 4 + j < 284 → data.row (55 * 4 + j) = true := by decide +kernel
theorem equations5 : ∀ j < 55, 55 * 5 + j < 284 → data.Equation (55 * 5 + j) := by decide +kernel
theorem rows5 : ∀ j < 55, 55 * 5 + j < 284 → data.row (55 * 5 + j) = true := by decide +kernel

end Orthoplex.Cert7n3
