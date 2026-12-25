module

public import Folkman.Main
public import Folkman.Control

/-!
# Proofs of the statements in `Challenge.lean`

The definitions are in `Folkman/Defs.lean`.
-/

public section

namespace Folkman

/-- `K_8 + C_5 + C_5 → (3, 5)`. N. Kolev wrote in 2008 that nobody had been able to check this;
C. A. Wood did it in 2013 with a SAT solver. -/
theorem arrows_K8_C5_C5 : Arrows (pentagonJoin 8 2) 3 5 :=
  arrows_K8

/-- `K_12 + C_5 + C_5 → (4, 4)`. -/
theorem arrows_K12_C5_C5 : Arrows (pentagonJoin 12 2) 4 4 :=
  arrows_K12

/-- The edge Folkman number `F_e(3, 5; 13)` is 18. -/
theorem edgeFolkman_3_5_13 : edgeFolkman 3 5 13 = 18 :=
  edgeFolkman_eq (card_pentagonJoin 8 2) (cliqueFree_pentagonJoin 8 2) arrows_K8 good_13

/-- The edge Folkman number `F_e(4, 4; 17)` is 22. -/
theorem edgeFolkman_4_4_17 : edgeFolkman 4 4 17 = 22 :=
  edgeFolkman_eq (card_pentagonJoin 12 2) (cliqueFree_pentagonJoin 12 2) arrows_K12 good_17

/-- `K_7 + Q` does not arrow `(3, 5)`; this answers a question of N. D. Nenov (2010). -/
theorem not_arrows_K7_Q : ¬ Arrows (joinComplete 7 graphQ) 3 5 :=
  not_arrows_of_good good_Q

end Folkman
