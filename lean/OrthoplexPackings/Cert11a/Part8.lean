import OrthoplexPackings.Cert11a.Data

namespace Orthoplex.Cert11a

theorem equations16 : ∀ j < 55, 55 * 16 + j < 1268 → data.Equation (55 * 16 + j) := by decide +kernel
theorem rows16 : ∀ j < 55, 55 * 16 + j < 1268 → data.row (55 * 16 + j) = true := by decide +kernel
theorem equations17 : ∀ j < 55, 55 * 17 + j < 1268 → data.Equation (55 * 17 + j) := by decide +kernel
theorem rows17 : ∀ j < 55, 55 * 17 + j < 1268 → data.row (55 * 17 + j) = true := by decide +kernel

end Orthoplex.Cert11a
