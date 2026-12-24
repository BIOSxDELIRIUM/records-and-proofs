module

public import Folkman.K8.All
public import Folkman.K12.All

/-!
# `K_8 + C_5 + C_5 → (3, 5)` and `K_12 + C_5 + C_5 → (4, 4)`
-/

public section

namespace Folkman

/-- `K_8 + C_5 + C_5 → (3, 5)`. -/
theorem arrows_K8 : Arrows (pentagonJoin 8 2) 3 5 :=
  arrows₂ (a := 2) (b := 4) (fl := false) (by norm_num) (ram_two 5) ram_34 rfl (by simp)
    K8.all_cases (by decide +kernel)

/-- `K_12 + C_5 + C_5 → (4, 4)`. -/
theorem arrows_K12 : Arrows (pentagonJoin 12 2) 4 4 :=
  arrows₂ (a := 3) (b := 3) (fl := true) (by norm_num) ram_34 ram_34.symm rfl (by simp)
    K12.all_cases (by decide +kernel)

end Folkman
