import RamseyExamples
import RamseyFirstFamily
import RamseyDeficit

/-! Exact pairs, the exceptional degree, and a stopping test for constructive search. -/
open SimpleGraph

theorem ramsey57_search_equivalence :
    (∃ G : SimpleGraph (Fin 3250), ∃ _ : DecidableRel G.Adj,
       MooreRepair.Admissible G 57 ∧ 92597 ≤ G.edgeFinset.card) ↔
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) = 3251 ∧
     graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3082)) = 3251) := by
  rw [MooreRepair.threshold_57,graphRamsey_C4_K3_3081,graphRamsey_C4_K3_3082,and_self]

theorem exact_pair_8 : (ramseyC4K3 43,ramseyC4K3 44) = (64,65) :=
  prime_power_neighbours 8 (by decide) (Nat.prime_two.isPrimePow.pow (k:=3) (by decide))

theorem exact_pair_9 : (ramseyC4K3 57,ramseyC4K3 58) = (81,82) :=
  prime_power_neighbours 9 (by decide) (Nat.prime_three.isPrimePow.pow (k:=2) (by decide))

theorem exact_pair_11 : (ramseyC4K3 91,ramseyC4K3 92) = (121,122) :=
  prime_power_neighbours 11 (by decide) (Nat.Prime.isPrimePow (by norm_num))

theorem exact_pair_13 : (ramseyC4K3 133,ramseyC4K3 134) = (169,170) :=
  prime_power_neighbours 13 (by decide) (Nat.Prime.isPrimePow (by norm_num))

#print axioms ramsey57_search_equivalence
#print axioms exact_pair_8
#print axioms exact_pair_9
#print axioms exact_pair_11
#print axioms exact_pair_13
