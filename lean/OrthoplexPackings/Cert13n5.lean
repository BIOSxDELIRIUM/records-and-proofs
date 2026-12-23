import OrthoplexPackings.Soundness
import OrthoplexPackings.Cert13n5.Centre
import OrthoplexPackings.Cert13n5.Part0
import OrthoplexPackings.Cert13n5.Part1
import OrthoplexPackings.Cert13n5.Part2
import OrthoplexPackings.Cert13n5.Part3

/-! # 92 subspaces of dimension 5 in `ℝ ^ 13`: the certificate is valid -/

namespace Orthoplex

namespace Cert13n5

theorem equation : ∀ e < 434, data.Equation e := by
  refine forall_of_blocks 55 8 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [equations0, equations1, equations2, equations3, equations4, equations5, equations6, equations7]

theorem row : ∀ e < 434, data.row e = true := by
  refine forall_of_blocks 55 8 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7]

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

end Cert13n5

/-- The certificate: integer data for 92 subspaces of dimension 5 in `ℝ ^ 13`. -/
noncomputable def cert13n5 : Cert 92 5 13 434 := Cert13n5.data.toCert

theorem cert13n5_valid : cert13n5.Valid := Cert13n5.checks.valid

end Orthoplex
