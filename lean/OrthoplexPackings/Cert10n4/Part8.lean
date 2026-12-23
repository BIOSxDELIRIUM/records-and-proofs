import OrthoplexPackings.Cert10n4.Data

namespace Orthoplex.Cert10n4

theorem equations16 : ∀ j < 55, 55 * 16 + j < 920 → data.Equation (55 * 16 + j) := by decide +kernel
theorem rows16 : ∀ j < 55, 55 * 16 + j < 920 → data.row (55 * 16 + j) = true := by decide +kernel

end Orthoplex.Cert10n4
