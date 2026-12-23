import OrthoplexPackings.Cert11b.Data

namespace Orthoplex.Cert11b

theorem equations16 : ∀ j < 55, 55 * 16 + j < 1347 → data.Equation (55 * 16 + j) := by decide +kernel
theorem rows16 : ∀ j < 55, 55 * 16 + j < 1347 → data.row (55 * 16 + j) = true := by decide +kernel
theorem equations17 : ∀ j < 55, 55 * 17 + j < 1347 → data.Equation (55 * 17 + j) := by decide +kernel
theorem rows17 : ∀ j < 55, 55 * 17 + j < 1347 → data.row (55 * 17 + j) = true := by decide +kernel

end Orthoplex.Cert11b
