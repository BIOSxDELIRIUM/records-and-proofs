import RamseyC4K3_ConstAverage

/-!
# Theorem G, Step 1: all degrees are `√N + O(1)`

If every `m`-set covers more than `m √N - C` vertices, then `|d(v) - √N| ≤ C + 2m + 2` and
`|nc v| ≤ (2 (C + 2m + 2) + 1) √N` for every vertex `v`, as soon as `√N ≥ (C + 2m + 4)²`.
-/

open Finset LocalCount K4 Km

namespace KG

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- **Step 1.** -/
theorem deg_bounds (H : C4Free adj) {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 0 ≤ C)
    (hcov : ∀ T : Finset V, T.card = m → (m : ℝ) * √(Fintype.card V) - C < (cov adj T).card)
    (hx : (C + 2 * m + 4) ^ 2 ≤ √(Fintype.card V)) (v : V) :
    |((nb adj v).card : ℝ) - √(Fintype.card V)| ≤ C + 2 * m + 2 ∧
      ((nc adj v).card : ℝ) ≤ (2 * (C + 2 * m + 2) + 1) * √(Fintype.card V) := by
  have hx2 : √(Fintype.card V : ℝ) ^ 2 = Fintype.card V := Real.sq_sqrt (Nat.cast_nonneg _)
  have hx0 : 0 ≤ √(Fintype.card V : ℝ) := Real.sqrt_nonneg _
  set x := √(Fintype.card V : ℝ) with hxdef
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hxbig : C + 2 * m + 4 ≤ x := by nlinarith
  have hN1 : 1 ≤ Fintype.card V := by
    have h : (1 : ℝ) ≤ Fintype.card V := by rw [← hx2]; nlinarith
    exact_mod_cast h
  -- (a) at least `m` vertices have degree at most `x + 1`
  set A := univ.filter (fun u : V => ((nb adj u).card : ℝ) ≤ x + 1) with hA
  have hAm : m ≤ A.card := by
    by_contra hlt
    push_neg at hlt
    have hs := sum_deg_lt H hN1
    rw [← hxdef] at hs
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun u : V => ((nb adj u).card : ℝ) ≤ x + 1)
    rw [card_univ] at h3
    have h2 : ∑ u ∈ univ.filter (fun u : V => ¬ ((nb adj u).card : ℝ) ≤ x + 1), (x + 1) ≤
        ∑ u ∈ univ.filter (fun u : V => ¬ ((nb adj u).card : ℝ) ≤ x + 1), ((nb adj u).card : ℝ) := by
      refine sum_le_sum (fun u hu => ?_)
      rw [mem_filter] at hu
      push_neg at hu
      exact hu.2.le
    rw [sum_const, nsmul_eq_mul] at h2
    have h4 : (0 : ℝ) ≤ ∑ u ∈ A, ((nb adj u).card : ℝ) := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have h5 := sum_filter_add_sum_filter_not univ (fun u : V => ((nb adj u).card : ℝ) ≤ x + 1)
      (fun u => ((nb adj u).card : ℝ))
    have h6 : ((univ.filter (fun u : V => ¬ ((nb adj u).card : ℝ) ≤ x + 1)).card : ℝ) =
        Fintype.card V - A.card := by
      rw [← h3]
      push_cast
      ring
    rw [h6] at h2
    have hA1 : (A.card : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    have h7 : ((Fintype.card V : ℝ) - m + 1) * (x + 1) ≤ ((Fintype.card V : ℝ) - A.card) * (x + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rw [← hx2] at h2 h7 hs
    nlinarith [mul_le_mul_of_nonneg_left hxbig hx0, mul_nonneg hC hx0]
  -- (b) every degree is larger than `x - C - 2m + 1`
  have hlow : ∀ u : V, x - C - 2 * m + 1 < ((nb adj u).card : ℝ) := by
    intro u
    obtain ⟨T, hTA, hTc⟩ := exists_subset_card_eq (s := A.erase u) (n := m - 1) (by
      have := pred_card_le_card_erase (s := A) (a := u)
      omega)
    have huT : u ∉ T := fun h => by simpa using hTA h
    have hcard : (insert u T).card = m := by
      rw [card_insert_of_notMem huT, hTc]
      omega
    have h1 := hcov _ hcard
    have h3 := card_union_le (cl adj u) (cov adj T)
    rw [← cov_insert, card_cl H] at h3
    have h4 : (cov adj T).card ≤ ∑ t ∈ T, (cl adj t).card := card_biUnion_le
    have h5 : ∀ t ∈ T, ((cl adj t).card : ℝ) ≤ x + 2 := by
      intro t ht
      have h := hTA ht
      rw [mem_erase, mem_filter] at h
      rw [card_cl H]
      push_cast
      linarith [h.2.2]
    have h6 : ∑ t ∈ T, ((cl adj t).card : ℝ) ≤ T.card * (x + 2) := by
      have h := sum_le_sum h5
      rwa [sum_const, nsmul_eq_mul] at h
    have hT' : (T.card : ℝ) = m - 1 := by
      rw [hTc, Nat.cast_sub hm]
      push_cast
      ring
    have h7 : ((cov adj (insert u T)).card : ℝ) ≤ ((nb adj u).card + 1) + ∑ t ∈ T, ((cl adj t).card : ℝ) := by
      have h8 : ((cov adj T).card : ℝ) ≤ ∑ t ∈ T, ((cl adj t).card : ℝ) := by exact_mod_cast h4
      have h9 : ((cov adj (insert u T)).card : ℝ) ≤ ((nb adj u).card + 1 : ℕ) + (cov adj T).card := by
        exact_mod_cast h3
      push_cast at h9
      linarith
    rw [hT'] at h6
    nlinarith
  -- (c) every degree is at most `x + C + 2m + 1`
  have hsum : ∀ u : V, ∑ w ∈ nb adj u, (((nb adj w).card : ℝ) - 1) + (nc adj u).card + 1 = x ^ 2 := by
    intro u
    rw [hx2]
    exact_mod_cast sum_deg_nb H u
  have hge : ∀ u : V, ((nb adj u).card : ℝ) * (x - C - 2 * m) ≤
      ∑ w ∈ nb adj u, (((nb adj w).card : ℝ) - 1) := by
    intro u
    have h := sum_le_sum (fun w (_ : w ∈ nb adj u) =>
      (by linarith [hlow w] : x - C - 2 * m ≤ ((nb adj w).card : ℝ) - 1))
    rw [sum_const, nsmul_eq_mul] at h
    exact h
  have hup : ∀ u : V, ((nb adj u).card : ℝ) ≤ x + C + 2 * m + 1 := by
    intro u
    have h1 := hsum u
    have h2 := hge u
    have h4 : (0 : ℝ) ≤ (nc adj u).card := Nat.cast_nonneg _
    by_contra hcon
    push_neg at hcon
    have h5 : (x + C + 2 * m + 1) * (x - C - 2 * m) < ((nb adj u).card : ℝ) * (x - C - 2 * m) :=
      mul_lt_mul_of_pos_right hcon (by linarith)
    nlinarith
  refine ⟨abs_le.mpr ⟨by linarith [hlow v], by linarith [hup v]⟩, ?_⟩
  have h1 := hsum v
  have h2 := hge v
  have h3 : (x - C - 2 * m + 1) * (x - C - 2 * m) ≤ ((nb adj v).card : ℝ) * (x - C - 2 * m) :=
    mul_le_mul_of_nonneg_right (hlow v).le (by linarith)
  nlinarith [sq_nonneg (C + 2 * m - 1)]

end KG
