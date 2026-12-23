import OrthoplexPackings.Cert11a.Data

namespace Orthoplex.Cert11a

theorem equations20 : ∀ j < 55, 55 * 20 + j < 1268 → data.Equation (55 * 20 + j) := by decide +kernel
theorem rows20 : ∀ j < 55, 55 * 20 + j < 1268 → data.row (55 * 20 + j) = true := by decide +kernel
theorem equations21 : ∀ j < 55, 55 * 21 + j < 1268 → data.Equation (55 * 21 + j) := by decide +kernel
theorem rows21 : ∀ j < 55, 55 * 21 + j < 1268 → data.row (55 * 21 + j) = true := by decide +kernel

end Orthoplex.Cert11a
