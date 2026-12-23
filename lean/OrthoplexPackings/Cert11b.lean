import OrthoplexPackings.Soundness
import OrthoplexPackings.Cert11b.Centre
import OrthoplexPackings.Cert11b.Part0
import OrthoplexPackings.Cert11b.Part1
import OrthoplexPackings.Cert11b.Part2
import OrthoplexPackings.Cert11b.Part3
import OrthoplexPackings.Cert11b.Part4
import OrthoplexPackings.Cert11b.Part5
import OrthoplexPackings.Cert11b.Part6
import OrthoplexPackings.Cert11b.Part7
import OrthoplexPackings.Cert11b.Part8
import OrthoplexPackings.Cert11b.Part9
import OrthoplexPackings.Cert11b.Part10
import OrthoplexPackings.Cert11b.Part11
import OrthoplexPackings.Cert11b.Part12

/-! # 70 subspaces of dimension 4 in `ℝ ^ 11`: the certificate is valid -/

namespace Orthoplex

namespace Cert11b

theorem equation : ∀ e < 1347, data.Equation e := by
  refine forall_of_blocks 55 25 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [equations0, equations1, equations2, equations3, equations4, equations5, equations6, equations7,
    equations8, equations9, equations10, equations11, equations12, equations13, equations14, equations15,
    equations16, equations17, equations18, equations19, equations20, equations21, equations22, equations23,
    equations24]

theorem row : ∀ e < 1347, data.row e = true := by
  refine forall_of_blocks 55 25 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7,
    rows8, rows9, rows10, rows11, rows12, rows13, rows14, rows15,
    rows16, rows17, rows18, rows19, rows20, rows21, rows22, rows23,
    rows24]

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

end Cert11b

/-- The certificate: integer data for 70 subspaces of dimension 4 in `ℝ ^ 11`. -/
noncomputable def cert11b : Cert 70 4 11 1347 := Cert11b.data.toCert

theorem cert11b_valid : cert11b.Valid := Cert11b.checks.valid

end Orthoplex
