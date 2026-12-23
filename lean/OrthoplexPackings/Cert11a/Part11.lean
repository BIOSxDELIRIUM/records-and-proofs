import OrthoplexPackings.Cert11a.Data

namespace Orthoplex.Cert11a

theorem equations22 : ∀ j < 55, 55 * 22 + j < 1268 → data.Equation (55 * 22 + j) := by decide +kernel
theorem rows22 : ∀ j < 55, 55 * 22 + j < 1268 → data.row (55 * 22 + j) = true := by decide +kernel
theorem equations23 : ∀ j < 55, 55 * 23 + j < 1268 → data.Equation (55 * 23 + j) := by decide +kernel
theorem rows23 : ∀ j < 55, 55 * 23 + j < 1268 → data.row (55 * 23 + j) = true := by decide +kernel

end Orthoplex.Cert11a
