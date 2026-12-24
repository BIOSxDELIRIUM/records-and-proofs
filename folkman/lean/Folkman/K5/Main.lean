module

public import Folkman.K5.All

/-!
# `K_5 + C_5 + C_5 + C_5 → (3, 5)`
-/

public section

namespace Folkman

/-- `K_5 + C_5 + C_5 + C_5 → (3, 5)`. -/
theorem arrows_K5 : Arrows (pentagonJoin 5 3) 3 5 :=
  arrows₃ (a := 2) (b := 4) (by norm_num) (ram_two 5) ram_34 rfl K5.all_cases (by decide +kernel)

end Folkman
