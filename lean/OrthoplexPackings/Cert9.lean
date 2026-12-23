import OrthoplexPackings.Soundness
import OrthoplexPackings.Cert9.Centre
import OrthoplexPackings.Cert9.Part0
import OrthoplexPackings.Cert9.Part1
import OrthoplexPackings.Cert9.Part2
import OrthoplexPackings.Cert9.Part3
import OrthoplexPackings.Cert9.Part4
import OrthoplexPackings.Cert9.Part5
import OrthoplexPackings.Cert9.Part6

/-! # 50 subspaces of dimension 4 in `ℝ ^ 9`: the certificate is valid -/

namespace Orthoplex

namespace Cert9

theorem equation : ∀ e < 770, data.Equation e := by
  refine forall_of_blocks 55 14 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [equations0, equations1, equations2, equations3, equations4, equations5, equations6, equations7,
    equations8, equations9, equations10, equations11, equations12, equations13]

theorem row : ∀ e < 770, data.row e = true := by
  refine forall_of_blocks 55 14 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7,
    rows8, rows9, rows10, rows11, rows12, rows13]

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

end Cert9

/-- The certificate: integer data for 50 subspaces of dimension 4 in `ℝ ^ 9`. -/
noncomputable def cert9 : Cert 50 4 9 770 := Cert9.data.toCert

theorem cert9_valid : cert9.Valid := Cert9.checks.valid

end Orthoplex
