import OrthoplexPackings.Soundness
import OrthoplexPackings.Cert10n4.Centre
import OrthoplexPackings.Cert10n4.Part0
import OrthoplexPackings.Cert10n4.Part1
import OrthoplexPackings.Cert10n4.Part2
import OrthoplexPackings.Cert10n4.Part3
import OrthoplexPackings.Cert10n4.Part4
import OrthoplexPackings.Cert10n4.Part5
import OrthoplexPackings.Cert10n4.Part6
import OrthoplexPackings.Cert10n4.Part7
import OrthoplexPackings.Cert10n4.Part8

/-! # 59 subspaces of dimension 4 in `ℝ ^ 10`: the certificate is valid -/

namespace Orthoplex

namespace Cert10n4

theorem equation : ∀ e < 920, data.Equation e := by
  refine forall_of_blocks 55 17 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [equations0, equations1, equations2, equations3, equations4, equations5, equations6, equations7,
    equations8, equations9, equations10, equations11, equations12, equations13, equations14, equations15,
    equations16]

theorem row : ∀ e < 920, data.row e = true := by
  refine forall_of_blocks 55 17 (by norm_num) fun i hi => ?_
  interval_cases i
  exacts [rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7,
    rows8, rows9, rows10, rows11, rows12, rows13, rows14, rows15,
    rows16]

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

end Cert10n4

/-- The certificate: integer data for 59 subspaces of dimension 4 in `ℝ ^ 10`. -/
noncomputable def cert10n4 : Cert 59 4 10 920 := Cert10n4.data.toCert

theorem cert10n4_valid : cert10n4.Valid := Cert10n4.checks.valid

end Orthoplex
