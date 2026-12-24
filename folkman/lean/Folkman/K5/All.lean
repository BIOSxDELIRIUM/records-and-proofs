module

public import Folkman.Upper
public import Folkman.K5.Part1
public import Folkman.K5.Part2
public import Folkman.K5.Part3
public import Folkman.K5.Part4
public import Folkman.K5.Part5
public import Folkman.K5.Part6
public import Folkman.K5.Part7
public import Folkman.K5.Part8
public import Folkman.K5.Part9
public import Folkman.K5.Part10
public import Folkman.K5.Part11
public import Folkman.K5.Part12
public import Folkman.K5.Part13
public import Folkman.K5.Part14
public import Folkman.K5.Part15
public import Folkman.K5.Part16
public import Folkman.K5.Part17
public import Folkman.K5.Part18
public import Folkman.K5.Part19
public import Folkman.K5.Part20
public import Folkman.K5.Part21
public import Folkman.K5.Part22
public import Folkman.K5.Part23
public import Folkman.K5.Part24

/-! All choices of the class sizes, up to symmetry -/

@[expose] public section

namespace Folkman.K5

/-- The class sizes. -/
def cases : List (List ℕ) := [
  [5, 0, 0, 0, 0, 0], [4, 1, 0, 0, 0, 0], [4, 0, 1, 0, 0, 0], [4, 0, 0, 1, 0, 0],
  [3, 2, 0, 0, 0, 0], [3, 1, 1, 0, 0, 0], [3, 1, 0, 1, 0, 0], [3, 0, 2, 0, 0, 0],
  [3, 0, 1, 1, 0, 0], [3, 0, 1, 0, 1, 0], [3, 0, 1, 0, 0, 1], [3, 0, 0, 2, 0, 0],
  [3, 0, 0, 1, 0, 1], [2, 3, 0, 0, 0, 0], [2, 2, 1, 0, 0, 0], [2, 2, 0, 1, 0, 0],
  [2, 1, 2, 0, 0, 0], [2, 1, 1, 1, 0, 0], [2, 1, 1, 0, 1, 0], [2, 1, 1, 0, 0, 1],
  [2, 1, 0, 2, 0, 0], [2, 1, 0, 1, 0, 1], [2, 0, 2, 0, 1, 0], [2, 0, 2, 0, 0, 1],
  [2, 0, 1, 2, 0, 0], [2, 0, 1, 1, 1, 0], [2, 0, 1, 1, 0, 1], [2, 0, 1, 0, 0, 2],
  [2, 0, 0, 3, 0, 0], [2, 0, 0, 2, 0, 1], [1, 4, 0, 0, 0, 0], [1, 3, 1, 0, 0, 0],
  [1, 3, 0, 1, 0, 0], [1, 2, 1, 1, 0, 0], [1, 2, 1, 0, 1, 0], [1, 2, 1, 0, 0, 1],
  [1, 2, 0, 2, 0, 0], [1, 2, 0, 1, 0, 1], [1, 1, 1, 1, 1, 0], [1, 1, 1, 1, 0, 1],
  [1, 1, 1, 0, 0, 2], [1, 1, 0, 3, 0, 0], [1, 1, 0, 2, 0, 1], [1, 0, 1, 0, 0, 3],
  [1, 0, 0, 4, 0, 0], [1, 0, 0, 3, 0, 1], [1, 0, 0, 2, 0, 2], [0, 5, 0, 0, 0, 0],
  [0, 4, 0, 1, 0, 0], [0, 3, 0, 2, 0, 0], [0, 3, 0, 1, 0, 1], [0, 2, 0, 2, 0, 1]]

theorem all_cases : ∀ t ∈ cases, ∀ e, ¬ NF ⟨3, 5, 5, 3⟩ t e := by
  unfold cases
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨
    case_5_0_0_0_0_0, case_4_1_0_0_0_0, case_4_0_1_0_0_0, case_4_0_0_1_0_0, case_3_2_0_0_0_0,
    case_3_1_1_0_0_0, case_3_1_0_1_0_0, case_3_0_2_0_0_0, case_3_0_1_1_0_0, case_3_0_1_0_1_0,
    case_3_0_1_0_0_1, case_3_0_0_2_0_0, case_3_0_0_1_0_1, case_2_3_0_0_0_0, case_2_2_1_0_0_0,
    case_2_2_0_1_0_0, case_2_1_2_0_0_0, case_2_1_1_1_0_0, case_2_1_1_0_1_0, case_2_1_1_0_0_1,
    case_2_1_0_2_0_0, case_2_1_0_1_0_1, case_2_0_2_0_1_0, case_2_0_2_0_0_1, case_2_0_1_2_0_0,
    case_2_0_1_1_1_0, case_2_0_1_1_0_1, case_2_0_1_0_0_2, case_2_0_0_3_0_0, case_2_0_0_2_0_1,
    case_1_4_0_0_0_0, case_1_3_1_0_0_0, case_1_3_0_1_0_0, case_1_2_1_1_0_0, case_1_2_1_0_1_0,
    case_1_2_1_0_0_1, case_1_2_0_2_0_0, case_1_2_0_1_0_1, case_1_1_1_1_1_0, case_1_1_1_1_0_1,
    case_1_1_1_0_0_2, case_1_1_0_3_0_0, case_1_1_0_2_0_1, case_1_0_1_0_0_3, case_1_0_0_4_0_0,
    case_1_0_0_3_0_1, case_1_0_0_2_0_2, case_0_5_0_0_0_0, case_0_4_0_1_0_0, case_0_3_0_2_0_0,
    case_0_3_0_1_0_1, case_0_2_0_2_0_1⟩

end Folkman.K5
