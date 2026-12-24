import RamseyC4K3_KmnUpper
import RamseyC4K3_K4Main

/-!
# `R(C₄, K_{m,n}) = q² + q + 2` for `n = q² - (m-1) q + (m-1)(m-2)/2 + 1` and large prime powers `q`

For every `m ≥ 2` the lower bound (21) of Harborth and Mengersen (Australas. J. Combin. 13 (1996), Theorem 4)
is the exact value if `q ≥ 200 m³`.  The upper bound holds for all integers `q ≥ 200 m³`.
-/

open SimpleGraph

/-- **Upper bound.**  Let `m ≥ 2`, `q ≥ 200 m³` and `n = q² - (m-1) q + (m-1)(m-2)/2 + 1`.  Every graph on
`q² + q + 2` vertices contains a `C₄` or has a `K_{m,n}` in its complement. -/
theorem forces_C4_Kmn (m q n : ℕ) (hm : 2 ≤ m) (hq : 200 * m ^ 3 ≤ q)
    (hn : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1) :
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) (q ^ 2 + q + 2) := by
  classical
  intro G
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [contains_C4_iff] at h1
  rw [contains_Kmn_compl_iff] at h2
  have H : Km.Hyp G.Adj m q := by
    refine ⟨⟨fun x y h => h.symm, fun x => G.irrefl, ?_⟩, by rw [Fintype.card_fin], hm, hq, ?_⟩
    · intro a b c d hac hbd hab hbc hcd hda
      exact h1 ⟨a, b, c, d, hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne, hab, hbc, hcd, hda⟩
    · intro T hT hgood
      have h3 := Finset.card_compl_add_card (Km.cov G.Adj T)
      rw [Fintype.card_fin] at h3
      have h4 : n ≤ (Km.cov G.Adj T)ᶜ.card := by
        obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel] at hn
        have e1 : 2 * p.choose 2 = p * (p - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd
        have e2 : (2 : ℤ) * p.choose 2 = p * (p - 1) := by
          rcases Nat.eq_zero_or_pos p with h | h
          · subst h
            simp
          · have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
            rw [← this]
            exact_mod_cast e1
        unfold Km.Gd at hgood
        rw [hT] at hgood
        have e3 : (n : ℤ) + p * q = (q : ℤ) ^ 2 + p.choose 2 + 1 := by exact_mod_cast hn
        have e4 : ((Km.cov G.Adj T)ᶜ.card : ℤ) + (Km.cov G.Adj T).card = (q : ℤ) ^ 2 + q + 2 := by
          exact_mod_cast h3
        push_cast at hgood
        have e5 : (n : ℤ) ≤ (Km.cov G.Adj T)ᶜ.card := by linarith
        exact_mod_cast e5
      obtain ⟨S, hS, hS'⟩ := Finset.exists_subset_card_eq h4
      refine h2 ⟨T, S, hT, hS', fun t ht x hx => ?_⟩
      have h5 : x ∉ K4.cl G.Adj t := fun h =>
        Finset.mem_compl.mp (hS hx) (Finset.mem_biUnion.mpr ⟨t, ht, h⟩)
      rw [K4.mem_cl] at h5
      push Not at h5
      exact h5
  exact H.false

/-- **Theorem E.**  Let `m ≥ 2`, let `q ≥ 200 m³` be a prime power and
`n = q² - (m-1) q + (m-1)(m-2)/2 + 1`.  Then `R(C₄, K_{m,n}) = q² + q + 2`. -/
theorem graphRamsey_C4_Kmn (m q n : ℕ) (hm : 2 ≤ m) (hpp : IsPrimePow q) (hq : 200 * m ^ 3 ≤ q)
    (hn : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) = q ^ 2 + q + 2 := by
  refine graphRamsey_eq_succ (forces_C4_Kmn m q n hm hq hn) (not_forces_C4_Kmn q m n hpp ?_)
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hn
  have e1 : (p + 1).choose 2 = p + p.choose 2 := by
    rw [Nat.choose_succ_succ' p 1, Nat.choose_one_right]
  have e2 : (p + 1) * (q + 1) = p * q + p + q + 1 := by ring
  rw [e1, e2]
  omega

/-- The same with `n` written out. -/
theorem graphRamsey_C4_Kmn_explicit (m q : ℕ) (hm : 2 ≤ m) (hpp : IsPrimePow q) (hq : 200 * m ^ 3 ≤ q) :
    graphRamsey (cycleGraph 4)
      (completeBipartiteGraph (Fin m) (Fin (q ^ 2 - (m - 1) * q + (m - 1).choose 2 + 1))) =
      q ^ 2 + q + 2 := by
  refine graphRamsey_C4_Kmn m q _ hm hpp hq ?_
  have h1 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  have h2 : (m - 1) * q ≤ q ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  omega
