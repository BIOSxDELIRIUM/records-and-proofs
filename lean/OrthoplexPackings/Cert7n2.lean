import OrthoplexPackings.Soundness
import OrthoplexPackings.Cert7n2.Centre
import OrthoplexPackings.Cert7n2.Part0
import OrthoplexPackings.Cert7n2.Part1

/-! # 29 subspaces of dimension 2 in `ℝ ^ 7`: the certificate is valid -/

namespace Orthoplex

namespace Cert7n2

theorem equation : ∀ e < 167, data.Equation e := by
  refine forall_of_blocks 55 4 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [equations0, equations1, equations2, equations3]

theorem row : ∀ e < 167, data.row e = true := by
  refine forall_of_blocks 55 4 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [rows0, rows1, rows2, rows3]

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

end Cert7n2

/-- The certificate: integer data for 29 subspaces of dimension 2 in `ℝ ^ 7`. -/
noncomputable def cert7n2 : Cert 29 2 7 167 := Cert7n2.data.toCert

theorem cert7n2_valid : cert7n2.Valid := Cert7n2.checks.valid

end Orthoplex
