import OrthoplexPackings.Cert10n3.Data

namespace Orthoplex.Cert10n3

theorem equations8 : ∀ j < 55, 55 * 8 + j < 533 → data.Equation (55 * 8 + j) := by decide +kernel
theorem rows8 : ∀ j < 55, 55 * 8 + j < 533 → data.row (55 * 8 + j) = true := by decide +kernel
theorem equations9 : ∀ j < 55, 55 * 9 + j < 533 → data.Equation (55 * 9 + j) := by decide +kernel
theorem rows9 : ∀ j < 55, 55 * 9 + j < 533 → data.row (55 * 9 + j) = true := by decide +kernel

end Orthoplex.Cert10n3
