import OrthoplexPackings.Check
import OrthoplexPackings.Table

/-! # 70 subspaces of dimension 4 in `ℝ ^ 11`: the data

The text files and the other files of this certificate were written by `tools/generate.py`. -/

namespace Orthoplex.Cert11a

open Lean (RArray)

/-- The sizes of the groups. -/
def sizes : List ℕ := [47, 7, 6, 5, 5]

/-- Equation `e` is about the subspaces `fst e < snd e`. -/
noncomputable def fst : RArray ℕ := eval% table ((equations sizes).map Prod.fst)
noncomputable def snd : RArray ℕ := eval% table ((equations sizes).map Prod.snd)

/-- The number of the equation for the subspaces `i < j` is in place `70 * i + j`. -/
noncomputable def index : RArray ℕ := eval% table (equationIndex sizes)

noncomputable def centre : RArray ℕ := eval% table ((lines (include_str "centre.txt")).map (packRow 224))
noncomputable def jacobian : RArray ℕ := eval% table ((lines (include_str "jacobian.txt")).map (packRow 36))
noncomputable def inverse : RArray ℕ :=
  eval% table ((symmetric (lines (include_str "inverse.txt"))).map (pack 100 (2 ^ (21 - 1))))

noncomputable def data : PackedCert 70 4 11 1268 where
  D := 2 ^ 224 - 1
  h := 224
  X := centre.get
  p := fst.get
  q := snd.get
  lt := by decide +kernel
  b := 36
  J := jacobian.get
  s := 17
  u := 21
  W := 100
  T := inverse.get
  t := 75

end Orthoplex.Cert11a
