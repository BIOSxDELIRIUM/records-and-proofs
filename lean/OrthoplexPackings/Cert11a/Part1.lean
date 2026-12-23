import OrthoplexPackings.Cert11a.Data

namespace Orthoplex.Cert11a

theorem equations2 : ∀ j < 55, 55 * 2 + j < 1268 → data.Equation (55 * 2 + j) := by decide +kernel
theorem rows2 : ∀ j < 55, 55 * 2 + j < 1268 → data.row (55 * 2 + j) = true := by decide +kernel
theorem equations3 : ∀ j < 55, 55 * 3 + j < 1268 → data.Equation (55 * 3 + j) := by decide +kernel
theorem rows3 : ∀ j < 55, 55 * 3 + j < 1268 → data.row (55 * 3 + j) = true := by decide +kernel

end Orthoplex.Cert11a
