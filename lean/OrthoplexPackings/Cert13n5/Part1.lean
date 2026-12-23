import OrthoplexPackings.Cert13n5.Data

namespace Orthoplex.Cert13n5

theorem equations2 : ∀ j < 55, 55 * 2 + j < 434 → data.Equation (55 * 2 + j) := by decide +kernel
theorem rows2 : ∀ j < 55, 55 * 2 + j < 434 → data.row (55 * 2 + j) = true := by decide +kernel
theorem equations3 : ∀ j < 55, 55 * 3 + j < 434 → data.Equation (55 * 3 + j) := by decide +kernel
theorem rows3 : ∀ j < 55, 55 * 3 + j < 434 → data.row (55 * 3 + j) = true := by decide +kernel

end Orthoplex.Cert13n5
