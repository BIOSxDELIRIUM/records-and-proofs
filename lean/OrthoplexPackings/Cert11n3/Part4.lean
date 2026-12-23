import OrthoplexPackings.Cert11n3.Data

namespace Orthoplex.Cert11n3

theorem equations8 : ∀ j < 55, 55 * 8 + j < 471 → data.Equation (55 * 8 + j) := by decide +kernel
theorem rows8 : ∀ j < 55, 55 * 8 + j < 471 → data.row (55 * 8 + j) = true := by decide +kernel

end Orthoplex.Cert11n3
