import OrthoplexPackings.Check
import OrthoplexPackings.Table

/-! # 29 subspaces of dimension 2 in `ℝ ^ 7`: the data

The text files and the other files of this certificate were written by `tools/generate.py`. -/

namespace Orthoplex.Cert7n2

open Lean (RArray)

/-- The sizes of the groups. -/
def sizes : List ℕ := [21, 8]

/-- Equation `e` is about the subspaces `fst e < snd e`. -/
noncomputable def fst : RArray ℕ := eval% table ((equations sizes).map Prod.fst)
noncomputable def snd : RArray ℕ := eval% table ((equations sizes).map Prod.snd)

/-- The number of the equation for the subspaces `i < j` is in place `29 * i + j`. -/
noncomputable def index : RArray ℕ := eval% table (equationIndex sizes)

noncomputable def centre : RArray ℕ := eval% table ((lines (include_str "centre.txt")).map (packRow 224))
noncomputable def jacobian : RArray ℕ := eval% table ((lines (include_str "jacobian.txt")).map (packRow 36))
noncomputable def inverse : RArray ℕ :=
  eval% table ((symmetric (lines (include_str "inverse.txt"))).map (pack 92 (2 ^ (15 - 1))))

noncomputable def data : PackedCert 29 2 7 167 where
  D := 2 ^ 224 - 1
  h := 224
  X := centre.get
  p := fst.get
  q := snd.get
  lt := by decide +kernel
  b := 36
  J := jacobian.get
  s := 12
  u := 15
  W := 92
  T := inverse.get
  t := 74

end Orthoplex.Cert7n2
