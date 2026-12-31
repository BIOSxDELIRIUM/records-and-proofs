import RamseyPolarStrip
import RamseySecondGraph

/-! Exact values at the second threshold for prime powers. -/
open SimpleGraph

lemma fifty_seven_not_prime_power : ¬IsPrimePow 57 := by
  intro h
  obtain ⟨p,i,hp,_,e⟩ := (isPrimePow_nat_iff 57).mp h
  have h19 : Nat.Prime 19 := by norm_num
  have d₁ := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p ^ i by rw [e]; decide)
  have d₂ := h19.dvd_of_dvd_pow (show 19 ∣ p ^ i by rw [e]; decide)
  have := (Nat.dvd_prime hp).mp d₁
  have := (Nat.dvd_prime hp).mp d₂
  omega

/-- A complete classification at k²−3k+4 for prime powers k≥5. -/
theorem graphRamsey_second_prime_power (k : ℕ) (hk : 5 ≤ k) (hq : IsPrimePow k) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin (k^2-3*k+4))) =
      if k = 7 then 51 else k^2+1 := by
  by_cases he : k=7
  · subst k
    rw [ite_eq_left (show (7:ℕ)=7 from rfl)]
    exact (graphRamsey_second_moore 7 (by decide)).1.mpr mooreExists_seven
  rw [ite_eq_right he,← ramseyC4K3_eq_graphRamsey,sq]
  have ne : k ≠ 57 := by rintro rfl; exact fifty_seven_not_prime_power hq
  apply ramseyC4K3_eq _ (PolarStrip.lower_next k hk hq)
  by_contra h
  obtain h0|h1|h2|h3|h7|h57 := (NearMoore.of_not_arrows k hk h).degree
  all_goals omega

/-- The explicit family of lower witnesses over the field of order 59. -/
theorem lower_around_moore (r : ℕ) (hr : r ≤ 59) :
    3242+r ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 3) (Fin (3080+r))) := by
  rw [← ramseyC4K3_eq_graphRamsey]
  have hN : ∃ N, Arrows N (3080+r) := by
    by_cases le : r ≤ 56
    · have hu := arrows_HM 56 (55+r) (by omega) (by omega)
      rw [show (56-1)^2+(55+r)=3080+r by norm_num; omega] at hu
      exact ⟨_,hu⟩
    · have hu := arrows_HM 57 (r-56) (by omega) (by omega)
      rw [show (57-1)^2+(r-56)=3080+r by norm_num; omega] at hu
      exact ⟨_,hu⟩
  have hu : Arrows (ramseyC4K3 (3080+r)) (3080+r) :=
    Nat.sInf_mem (s := {N | Arrows N (3080+r)}) hN
  by_contra h
  exact PolarStrip.strip59 r hr (hu.mono (by omega))

theorem tight_alternatives_57 :
    (MooreExists 57 ∧ ramseyC4K3 3081 = 3251 ∧ ramseyC4K3 3082 = 3251) ∨
    (¬ MooreExists 57 ∧ 3243 ≤ ramseyC4K3 3081 ∧ ramseyC4K3 3081 ≤ 3249 ∧
          3244 ≤ ramseyC4K3 3082 ∧ ramseyC4K3 3082 ≤ 3250) := by
  by_cases h : MooreExists 57
  · exact Or.inl ⟨h,ramsey_3081_iff.mpr h,NearMoore.second_57.1.mpr h⟩
  · have e₁ := lower_around_moore 1 (by decide)
    have e₂ := lower_around_moore 2 (by decide)
    rw [← ramseyC4K3_eq_graphRamsey] at e₁ e₂
    exact Or.inr ⟨h,e₁,ramsey_le_of_no_moore 56 (by decide) h,e₂,NearMoore.second_57.2 h⟩

theorem ramsey_C4_K3_44_exact : ramseyC4K3 44 = 65 := by
  rw [ramseyC4K3_eq_graphRamsey]
  exact graphRamsey_second_prime_power 8 (by decide)
    (Nat.prime_two.isPrimePow.pow (k:=3) (by decide))

theorem ramsey_C4_K3_58_exact : ramseyC4K3 58 = 82 := by
  rw [ramseyC4K3_eq_graphRamsey]
  exact graphRamsey_second_prime_power 9 (by decide)
    (Nat.prime_three.isPrimePow.pow (k:=2) (by decide))

#print axioms graphRamsey_second_prime_power
#print axioms lower_around_moore
#print axioms tight_alternatives_57
#print axioms ramsey_C4_K3_44_exact
#print axioms ramsey_C4_K3_58_exact
