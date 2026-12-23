import OrthoplexPackings.Cert11a.Data

namespace Orthoplex.Cert11a

theorem equations18 : ∀ j < 55, 55 * 18 + j < 1268 → data.Equation (55 * 18 + j) := by decide +kernel
theorem rows18 : ∀ j < 55, 55 * 18 + j < 1268 → data.row (55 * 18 + j) = true := by decide +kernel
theorem equations19 : ∀ j < 55, 55 * 19 + j < 1268 → data.Equation (55 * 19 + j) := by decide +kernel
theorem rows19 : ∀ j < 55, 55 * 19 + j < 1268 → data.row (55 * 19 + j) = true := by decide +kernel

end Orthoplex.Cert11a
