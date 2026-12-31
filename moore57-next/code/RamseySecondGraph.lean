import RamseySecondMoore
import RamseyEndpoint

/-! Mathlib statements for the second threshold and the two adjacent exceptional values. -/
open SimpleGraph

theorem good_iff_moore_minus_at_most_one_edge (k : ℕ) (hk : 5 ≤ k)
    (G : SimpleGraph (Fin (k^2+1))) :
    (¬ cycleGraph 4 ⊑ G ∧ ¬ completeBipartiteGraph (Fin 3) (Fin (k^2-3*k+4)) ⊑ Gᶜ) ↔
    ∃ M : SimpleGraph (Fin (k^2+1)), IsMoore k M ∧ NearMoore.OneAway G.Adj M := by
  rw [contains_C4_iff,contains_K3_compl_iff,show k^2-3*k+4 = k*k-3*k+4 by rw [sq]]
  exact NearMoore.classify k hk G.Adj (fun _ _ h => h.symm) (fun _ => G.irrefl)

theorem graphRamsey_second_moore (k : ℕ) (hk : 5 ≤ k) :
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin (k^2-3*k+4))) =
      k^2+2 ↔ MooreExists k) ∧
    (¬MooreExists k →
      graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin (k^2-3*k+4))) ≤
      k^2+1) := by
  rw [← ramseyC4K3_eq_graphRamsey,sq]
  exact NearMoore.second k hk

theorem graphRamsey_second_bound (k : ℕ) (hk : 5 ≤ k) (h₁ : k ≠ 7) (h₂ : k ≠ 57) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin (k^2-3*k+4))) ≤
      k^2+1 := by
  apply (graphRamsey_second_moore k hk).2
  intro hm
  rcases mooreExists_iff_degree.mp hm with h|h|h|h|h|⟨h,-⟩ <;> omega

theorem graphRamsey_C4_K3_3082 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3082)) = 3251 ↔
      MooreExists 57 :=
  (graphRamsey_second_moore 57 (by decide)).1

theorem double_moore_57 :
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) = 3251 ↔
      graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3082)) = 3251) ∧
    (¬MooreExists 57 →
      graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3081)) ≤ 3249 ∧
      graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 3082)) ≤ 3250) := by
  refine ⟨graphRamsey_C4_K3_3081.trans graphRamsey_C4_K3_3082.symm,fun h => ⟨?_,?_⟩⟩
  · rw [← ramseyC4K3_eq_graphRamsey]
    exact ramsey_le_of_no_moore 56 (by omega) h
  · exact (graphRamsey_second_moore 57 (by decide)).2 h

theorem ramsey_44_le65 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 44)) ≤ 65 :=
  graphRamsey_second_bound 8 (by decide) (by decide) (by decide)

theorem ramsey_58_le82 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 58)) ≤ 82 :=
  graphRamsey_second_bound 9 (by decide) (by decide) (by decide)

theorem ramsey_74_le101 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 74)) ≤ 101 :=
  graphRamsey_second_bound 10 (by decide) (by decide) (by decide)

#print axioms good_iff_moore_minus_at_most_one_edge
#print axioms graphRamsey_second_moore
#print axioms graphRamsey_second_bound
#print axioms graphRamsey_C4_K3_3082
#print axioms double_moore_57
#print axioms ramsey_44_le65
#print axioms ramsey_58_le82
#print axioms ramsey_74_le101
