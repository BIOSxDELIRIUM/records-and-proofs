import RamseySecondGraph
import RamseyWitness14

/-! The small endpoint now follows from a single witness and the general upper bound. -/
open SimpleGraph

theorem graphRamsey_C4_K3_14 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 14)) = 26 := by
  rw [← ramseyC4K3_eq_graphRamsey]
  have up : Arrows 26 14 := by
    by_contra h
    have no : ¬ MooreExists 5 := by
      intro hm
      rcases mooreExists_iff_degree.mp hm with h|h|h|h|h|⟨h,-⟩ <;> omega
    exact no (NearMoore.of_not_arrows 5 (by decide) h)
  exact ramseyC4K3_eq up not_arrows_25_14

theorem ramsey_22_le37 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 22)) ≤ 37 :=
  graphRamsey_second_bound 6 (by decide) (by decide) (by decide)

theorem second_7_positive :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 32)) = 51 :=
  (graphRamsey_second_moore 7 (by decide)).1.mpr mooreExists_seven

theorem exclude_3250_for_first :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) ≠ 3250 := by
  by_cases h : MooreExists 57
  · rw [graphRamsey_C4_K3_3081.mpr h]
    decide
  · have := (double_moore_57.2 h).1
    omega

#print axioms graphRamsey_C4_K3_14
#print axioms ramsey_22_le37
#print axioms second_7_positive
#print axioms exclude_3250_for_first
