import OrthoplexPackings.Soundness
import OrthoplexPackings.Cert7n3.Centre
import OrthoplexPackings.Cert7n3.Part0
import OrthoplexPackings.Cert7n3.Part1
import OrthoplexPackings.Cert7n3.Part2

/-! # 31 subspaces of dimension 3 in `ℝ ^ 7`: the certificate is valid -/

namespace Orthoplex

namespace Cert7n3

theorem equation : ∀ e < 284, data.Equation e := by
  refine forall_of_blocks 55 6 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [equations0, equations1, equations2, equations3, equations4, equations5]

theorem row : ∀ e < 284, data.row e = true := by
  refine forall_of_blocks 55 6 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [rows0, rows1, rows2, rows3, rows4, rows5]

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

end Cert7n3

/-- The certificate: integer data for 31 subspaces of dimension 3 in `ℝ ^ 7`. -/
noncomputable def cert7n3 : Cert 31 3 7 284 := Cert7n3.data.toCert

theorem cert7n3_valid : cert7n3.Valid := Cert7n3.checks.valid

end Orthoplex
