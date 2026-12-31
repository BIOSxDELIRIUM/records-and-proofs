import RamseyExcessOne

/-! Uniform upper bound and the exact remaining implication at the second Moore parameter. -/

/-- The large side of the bipartite graph is one above the first Moore threshold.
A witness at order k²+2 would be a regular graph of excess one. -/
theorem arrows_excess_one (k : ℕ) (hk : 5 ≤ k) :
    Arrows (k*k+2) (k*k-3*k+4) := by
  by_contra h
  apply no_excess_one_of_five k hk
  obtain ⟨r, rfl⟩ : ∃ r, k = r+2 := ⟨k-2, by omega⟩
  have hiff := not_arrows_iff_regular_all (r+1) (r+2) (by omega) (by omega)
  rw [show (r+1)^2 + (r+1) + 2 + (r+2) = (r+2)*(r+2)+2 by ring,
      show (r+1-1)^2 + (r+2) = (r+2)*(r+2)-3*(r+2)+4 by
        rw [Nat.add_sub_cancel]
        have : (r+2)*(r+2) = r^2 + 4*r + 4 := by ring
        omega] at hiff
  exact hiff.mp h

/-- A Moore graph itself is a valid witness one below the bound. -/
theorem moore_second_lower (k : ℕ) (hk : 5 ≤ k) (hm : MooreExists k) :
    ¬ Arrows (k*k+1) (k*k-3*k+4) := by
  have hs : 3*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
  have hreg : RegularGirth5 k (k*k+1) := by
    rw [← sq]
    exact (mooreExists_iff_regularGirth5 k).mp hm
  obtain ⟨r, rfl⟩ : ∃ r, k = r+1 := ⟨k-1, by omega⟩
  exact not_arrows_of_regular (p:=r) hreg (by omega)

/-- Reduces the Ramsey equivalence to one implication on graphs of order k²+1. -/
theorem second_moore_transfer (k : ℕ) (hk : 5 ≤ k)
    (hc : ¬ Arrows (k*k+1) (k*k-3*k+4) → MooreExists k) :
    (ramseyC4K3 (k*k-3*k+4) = k*k+2 ↔ MooreExists k) ∧
    (¬ MooreExists k → ramseyC4K3 (k*k-3*k+4) ≤ k*k+1) := by
  have low : ¬ MooreExists k → ramseyC4K3 (k*k-3*k+4) ≤ k*k+1 := by
    intro hn
    apply Nat.sInf_le
    exact Classical.byContradiction (fun h => hn (hc h))
  refine ⟨⟨?_, fun hm => ramseyC4K3_eq (arrows_excess_one k hk) (moore_second_lower k hk hm)⟩, low⟩
  intro heq
  by_contra hn
  specialize low hn
  omega
