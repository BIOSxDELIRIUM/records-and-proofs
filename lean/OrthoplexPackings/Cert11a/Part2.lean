import OrthoplexPackings.Cert11a.Data

namespace Orthoplex.Cert11a

theorem equations4 : ∀ j < 55, 55 * 4 + j < 1268 → data.Equation (55 * 4 + j) := by decide +kernel
theorem rows4 : ∀ j < 55, 55 * 4 + j < 1268 → data.row (55 * 4 + j) = true := by decide +kernel
theorem equations5 : ∀ j < 55, 55 * 5 + j < 1268 → data.Equation (55 * 5 + j) := by decide +kernel
theorem rows5 : ∀ j < 55, 55 * 5 + j < 1268 → data.row (55 * 5 + j) = true := by decide +kernel

end Orthoplex.Cert11a
