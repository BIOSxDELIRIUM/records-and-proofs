import OrthoplexPackings.Cert11a.Data

namespace Orthoplex.Cert11a

theorem equations8 : ∀ j < 55, 55 * 8 + j < 1268 → data.Equation (55 * 8 + j) := by decide +kernel
theorem rows8 : ∀ j < 55, 55 * 8 + j < 1268 → data.row (55 * 8 + j) = true := by decide +kernel
theorem equations9 : ∀ j < 55, 55 * 9 + j < 1268 → data.Equation (55 * 9 + j) := by decide +kernel
theorem rows9 : ∀ j < 55, 55 * 9 + j < 1268 → data.row (55 * 9 + j) = true := by decide +kernel

end Orthoplex.Cert11a
