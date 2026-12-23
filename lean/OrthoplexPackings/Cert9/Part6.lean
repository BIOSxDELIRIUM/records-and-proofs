import OrthoplexPackings.Cert9.Data

namespace Orthoplex.Cert9

theorem equations12 : ∀ j < 55, 55 * 12 + j < 770 → data.Equation (55 * 12 + j) := by decide +kernel
theorem rows12 : ∀ j < 55, 55 * 12 + j < 770 → data.row (55 * 12 + j) = true := by decide +kernel
theorem equations13 : ∀ j < 55, 55 * 13 + j < 770 → data.Equation (55 * 13 + j) := by decide +kernel
theorem rows13 : ∀ j < 55, 55 * 13 + j < 770 → data.row (55 * 13 + j) = true := by decide +kernel

end Orthoplex.Cert9
