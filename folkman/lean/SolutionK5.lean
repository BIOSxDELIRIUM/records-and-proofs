module

public import Folkman.K5.Main

/-!
# Proofs of the statements in `ChallengeK5.lean`

The definitions are in `Folkman/Defs.lean`.
-/

public section

namespace Folkman

/-- `K_5 + C_5 + C_5 + C_5 → (3, 5)`; this answers a question of N. D. Nenov (2010). -/
theorem arrows_K5_C5_C5_C5 : Arrows (pentagonJoin 5 3) 3 5 :=
  arrows_K5

/-- The edge Folkman number `F_e(3, 5; 12)` is at most 20. (It is 20: the lower bound is a theorem
of N. D. Nenov, 1983, which is not part of this formalisation.) -/
theorem edgeFolkman_3_5_12_le : edgeFolkman 3 5 12 ≤ 20 :=
  edgeFolkman_le (card_pentagonJoin 5 3) (cliqueFree_pentagonJoin 5 3) arrows_K5

end Folkman
