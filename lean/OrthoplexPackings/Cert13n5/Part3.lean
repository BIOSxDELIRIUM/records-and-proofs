import OrthoplexPackings.Cert13n5.Data

namespace Orthoplex.Cert13n5

theorem equations6 : ∀ j < 55, 55 * 6 + j < 434 → data.Equation (55 * 6 + j) := by decide +kernel
theorem rows6 : ∀ j < 55, 55 * 6 + j < 434 → data.row (55 * 6 + j) = true := by decide +kernel
theorem equations7 : ∀ j < 55, 55 * 7 + j < 434 → data.Equation (55 * 7 + j) := by decide +kernel
theorem rows7 : ∀ j < 55, 55 * 7 + j < 434 → data.row (55 * 7 + j) = true := by decide +kernel

end Orthoplex.Cert13n5
