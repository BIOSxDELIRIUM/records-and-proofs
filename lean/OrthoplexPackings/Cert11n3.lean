import OrthoplexPackings.Soundness
import OrthoplexPackings.Cert11n3.Centre
import OrthoplexPackings.Cert11n3.Part0
import OrthoplexPackings.Cert11n3.Part1
import OrthoplexPackings.Cert11n3.Part2
import OrthoplexPackings.Cert11n3.Part3
import OrthoplexPackings.Cert11n3.Part4

/-! # 67 subspaces of dimension 3 in `ℝ ^ 11`: the certificate is valid -/

namespace Orthoplex

namespace Cert11n3

theorem equation : ∀ e < 471, data.Equation e := by
  refine forall_of_blocks 55 9 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [equations0, equations1, equations2, equations3, equations4, equations5, equations6, equations7,
    equations8]

theorem row : ∀ e < 471, data.row e = true := by
  refine forall_of_blocks 55 9 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7,
    rows8]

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

end Cert11n3

/-- The certificate: integer data for 67 subspaces of dimension 3 in `ℝ ^ 11`. -/
noncomputable def cert11n3 : Cert 67 3 11 471 := Cert11n3.data.toCert

theorem cert11n3_valid : cert11n3.Valid := Cert11n3.checks.valid

end Orthoplex
