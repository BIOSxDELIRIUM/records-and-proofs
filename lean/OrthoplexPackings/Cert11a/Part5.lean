import OrthoplexPackings.Cert11a.Data

namespace Orthoplex.Cert11a

theorem equations10 : ∀ j < 55, 55 * 10 + j < 1268 → data.Equation (55 * 10 + j) := by decide +kernel
theorem rows10 : ∀ j < 55, 55 * 10 + j < 1268 → data.row (55 * 10 + j) = true := by decide +kernel
theorem equations11 : ∀ j < 55, 55 * 11 + j < 1268 → data.Equation (55 * 11 + j) := by decide +kernel
theorem rows11 : ∀ j < 55, 55 * 11 + j < 1268 → data.row (55 * 11 + j) = true := by decide +kernel

end Orthoplex.Cert11a
