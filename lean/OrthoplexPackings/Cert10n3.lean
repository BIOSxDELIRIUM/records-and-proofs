import OrthoplexPackings.Soundness
import OrthoplexPackings.Cert10n3.Centre
import OrthoplexPackings.Cert10n3.Part0
import OrthoplexPackings.Cert10n3.Part1
import OrthoplexPackings.Cert10n3.Part2
import OrthoplexPackings.Cert10n3.Part3
import OrthoplexPackings.Cert10n3.Part4

/-! # 57 subspaces of dimension 3 in `ℝ ^ 10`: the certificate is valid -/

namespace Orthoplex

namespace Cert10n3

theorem equation : ∀ e < 533, data.Equation e := by
  refine forall_of_blocks 55 10 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [equations0, equations1, equations2, equations3, equations4, equations5, equations6, equations7,
    equations8, equations9]

theorem row : ∀ e < 533, data.row e = true := by
  refine forall_of_blocks 55 10 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7,
    rows8, rows9]

theorem checks : data.Checks where
  n_pos := by decide
  n_le := by decide
  m_pos := by decide
  m_le := by decide
  D_pos := by decide +kernel
  centre := centre_isRow
  jacobian := jacobian_isRow
  inverse := inverse_small
  digits := by decide +kernel
  le_D := le_D
  gram := gram
  equation := equation
  row := row
  small_inv := by decide +kernel
  small_round := by decide +kernel
  small_step := by decide +kernel

end Cert10n3

/-- The certificate: integer data for 57 subspaces of dimension 3 in `ℝ ^ 10`. -/
noncomputable def cert10n3 : Cert 57 3 10 533 := Cert10n3.data.toCert

theorem cert10n3_valid : cert10n3.Valid := Cert10n3.checks.valid

end Orthoplex
