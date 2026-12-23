import OrthoplexPackings.Cert10n3.Data

namespace Orthoplex.Cert10n3

theorem equations6 : ∀ j < 55, 55 * 6 + j < 533 → data.Equation (55 * 6 + j) := by decide +kernel
theorem rows6 : ∀ j < 55, 55 * 6 + j < 533 → data.row (55 * 6 + j) = true := by decide +kernel
theorem equations7 : ∀ j < 55, 55 * 7 + j < 533 → data.Equation (55 * 7 + j) := by decide +kernel
theorem rows7 : ∀ j < 55, 55 * 7 + j < 533 → data.row (55 * 7 + j) = true := by decide +kernel

end Orthoplex.Cert10n3
