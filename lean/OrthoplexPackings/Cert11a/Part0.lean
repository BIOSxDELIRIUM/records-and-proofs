import OrthoplexPackings.Cert11a.Data

namespace Orthoplex.Cert11a

theorem equations0 : ∀ j < 55, 55 * 0 + j < 1268 → data.Equation (55 * 0 + j) := by decide +kernel
theorem rows0 : ∀ j < 55, 55 * 0 + j < 1268 → data.row (55 * 0 + j) = true := by decide +kernel
theorem equations1 : ∀ j < 55, 55 * 1 + j < 1268 → data.Equation (55 * 1 + j) := by decide +kernel
theorem rows1 : ∀ j < 55, 55 * 1 + j < 1268 → data.row (55 * 1 + j) = true := by decide +kernel

end Orthoplex.Cert11a
