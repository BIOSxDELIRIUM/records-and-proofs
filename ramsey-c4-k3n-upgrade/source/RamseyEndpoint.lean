import RamseyC4K3_Graph

/-! The parity-free endpoint of Theorem A and its first unresolved binary choice. -/
open SimpleGraph

theorem simpleGraph_good_iff_regular_all (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p)
    (G : SimpleGraph (Fin (p ^ 2 + p + 2 + s))) :
    (¬ cycleGraph 4 ⊑ G ∧ ¬ completeBipartiteGraph (Fin 3) (Fin ((p - 1) ^ 2 + s)) ⊑ Gᶜ) ↔
      IsRegularGirth5 (p + 1) G := by
  rw [contains_C4_iff, contains_K3_compl_iff]
  exact good_iff_regular_all p s hp hs G

theorem graphRamsey_eq_HM_iff_all (p s : ℕ) (hp : 2 ≤ p) (hs : s + 1 ≤ 2 * p) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin ((p - 1) ^ 2 + s))) =
      p ^ 2 + p + 3 + s ↔ RegularGirth5 (p + 1) (p ^ 2 + p + 2 + s) := by
  rw [← ramseyC4K3_eq_graphRamsey]
  exact ramsey_eq_HM_iff_all p s hp hs

/-- Also holds when q is even or is not a prime power. -/
theorem endpoint_regular_iff (q : ℕ) (hq : 3 ≤ q) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin ((q - 1) ^ 2))) =
      q ^ 2 + q ↔ RegularGirth5 q (q ^ 2 + q - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
  have e := graphRamsey_eq_HM_iff_all (r+2) (2*r+3) (by omega) (by omega)
  rw [show (r + 2 - 1) ^ 2 + (2 * r + 3) = (r + 3 - 1) ^ 2 by
        rw [show r+2-1 = r+1 by omega, show r+3-1 = r+2 by omega]; ring,
      show (r + 2)^2 + (r+2) + 3 + (2*r+3) = (r+3)^2 + (r+3) by ring,
      show (r + 2)^2 + (r+2) + 2 + (2*r+3) = (r+3)^2 + (r+3) - 1 by
        rw [show (r + 3)^2 + (r + 3) = (r + 2)^2 + (r+2) + 2 + (2*r+3) + 1 by ring]
        omega] at e
  exact e

theorem ramsey49_hi_iff :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 49)) = 72 ↔
      RegularGirth5 8 71 :=
  endpoint_regular_iff 8 (by decide)

theorem ramsey49_lo_iff :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 49)) = 71 ↔
      ¬ RegularGirth5 8 71 := by
  rw [← ramsey49_hi_iff]
  have hp : IsPrimePow 8 := by
    exact ⟨2, 3, Nat.prime_iff.mp Nat.prime_two, by decide, by decide⟩
  have h := graphRamsey_C4_K3_even 8 hp (by decide)
  change graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 49)) = 71 ∨
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin 49)) = 72 at h
  omega

#print axioms simpleGraph_good_iff_regular_all
#print axioms graphRamsey_eq_HM_iff_all
#print axioms endpoint_regular_iff
#print axioms ramsey49_hi_iff
#print axioms ramsey49_lo_iff
#print axioms graphRamsey_C4_K3_3081
