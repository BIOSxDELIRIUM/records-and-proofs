import RamseyC4K3_ConstBasic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Theorem G, Step 3: every set has many inside darts

In a `C₄`-free graph with all degrees `√N ± K`, every set `L` spans at least
`|L|² / √N - R` darts, as soon as `(3K + 1) N^{5/2} ≤ R²`.
-/

open Finset LocalCount K4 Km

namespace KG

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- the inside darts are counted by their first end -/
lemma card_inside_nat (L : Finset V) :
    (inside adj L).card = ∑ v ∈ L, (L.filter (adj v)).card := by
  have h : inside adj L = (L ×ˢ L).filter (fun p => adj p.1 p.2) := by
    ext p
    simp only [mem_inside, mem_filter, mem_product]
    tauto
  rw [h, card_filter, sum_product]
  refine sum_congr rfl (fun v _ => ?_)
  rw [card_filter]

/-- double counting: `∑_v |N(v) ∩ L| = ∑_{y ∈ L} d(y)` -/
lemma sum_filter_adj_nat (H : C4Free adj) (L : Finset V) :
    ∑ v, (L.filter (adj v)).card = ∑ y ∈ L, (nb adj y).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  calc ∑ v, (if adj v y then 1 else 0)
      = (univ.filter (fun v => adj v y)).card := (card_filter _ _).symm
    _ = (nb adj y).card := by
      congr 1
      ext v
      simp only [mem_nb, mem_filter, mem_univ, true_and]
      exact ⟨H.symm _ _, H.symm _ _⟩

/-- `∑_v |N(v) ∩ L|² ≤ ∑_v |N(v) ∩ L| + |L|²` (no `C₄`: a pair has at most one common neighbour) -/
lemma sum_sq_nat (H : C4Free adj) (L : Finset V) :
    ∑ v, (L.filter (adj v)).card ^ 2 ≤ ∑ v, (L.filter (adj v)).card + L.card ^ 2 := by
  have h1 : ∀ v, (L.filter (adj v)).card ^ 2 =
      (L.filter (adj v)).card + (L.filter (adj v)).offDiag.card := by
    intro v
    rw [offDiag_card, sq]
    exact (Nat.add_sub_of_le (Nat.le_mul_self _)).symm
  have h2 : ∑ v, (L.filter (adj v)).offDiag.card ≤ L.offDiag.card := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun s => s.2) ?_ ?_
    · intro s hs
      simp only [mem_coe, mem_sigma, mem_univ, true_and, mem_offDiag, mem_filter] at hs ⊢
      exact ⟨hs.1.1, hs.2.1.1, hs.2.2⟩
    · rintro ⟨v, q⟩ hs ⟨v', q'⟩ hs' h
      simp only [mem_coe, mem_sigma, mem_univ, true_and, mem_offDiag, mem_filter] at hs hs'
      have hq : q = q' := h
      subst hq
      have hv : v = v' := H.common_uniq hs.2.2 (H.symm _ _ hs.1.2) (H.symm _ _ hs.2.1.2)
        (H.symm _ _ hs'.1.2) (H.symm _ _ hs'.2.1.2)
      subst hv
      rfl
  have h3 : L.offDiag.card ≤ L.card ^ 2 := by
    rw [offDiag_card, sq]
    exact Nat.sub_le _ _
  rw [sum_congr rfl (fun v _ => h1 v), sum_add_distrib]
  exact Nat.add_le_add_left (h2.trans h3) _

/-- the real-number core of Step 3 -/
lemma inside_core {ι : Type*} [Fintype ι] (L : Finset ι) (a d : ι → ℝ) {x K R I : ℝ}
    (hx2 : x ^ 2 = Fintype.card ι) (hx1 : 1 ≤ x) (hK : 0 ≤ K) (hd : ∀ y, |d y - x| ≤ K)
    (hR : 0 ≤ R) (hR2 : (3 * K + 1) * x ^ 5 ≤ R ^ 2) (hI : I = ∑ v ∈ L, a v)
    (hS : ∑ v, a v = ∑ y ∈ L, d y) (hQ : ∑ v, a v ^ 2 ≤ ∑ v, a v + (L.card : ℝ) ^ 2) :
    (L.card : ℝ) ^ 2 / x - R ≤ I := by
  have hx0 : 0 < x := by linarith
  have hnN : (L.card : ℝ) ≤ x ^ 2 := by rw [hx2]; exact_mod_cast card_le_univ L
  have hSup : ∑ v, a v ≤ (L.card : ℝ) * (x + K) := by
    rw [hS]
    calc ∑ y ∈ L, d y ≤ ∑ y ∈ L, (x + K) :=
          sum_le_sum (fun y _ => by linarith [(abs_le.mp (hd y)).2])
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hSlo : (L.card : ℝ) * (x - K) ≤ ∑ v, a v := by
    rw [hS]
    calc (L.card : ℝ) * (x - K) = ∑ y ∈ L, (x - K) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ L, d y := sum_le_sum (fun y _ => by linarith [(abs_le.mp (hd y)).1])
  have hc0 : (∑ v ∈ L, ((L.card : ℝ) / x - a v)) ^ 2 ≤
      (L.card : ℝ) * ∑ v ∈ L, ((L.card : ℝ) / x - a v) ^ 2 := sq_sum_le_card_mul_sum_sq
  have hY0 : ∑ v ∈ L, ((L.card : ℝ) / x - a v) = (L.card : ℝ) * ((L.card : ℝ) / x) - I := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hI]
  have hsub : ∑ v ∈ L, ((L.card : ℝ) / x - a v) ^ 2 ≤ ∑ v, ((L.card : ℝ) / x - a v) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun _ _ _ => sq_nonneg _)
  have hT0 : 0 ≤ ∑ v ∈ L, ((L.card : ℝ) / x - a v) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hexp : ∑ v, ((L.card : ℝ) / x - a v) ^ 2 = (Fintype.card ι : ℝ) * ((L.card : ℝ) / x) ^ 2
      - 2 * ((L.card : ℝ) / x) * ∑ v, a v + ∑ v, a v ^ 2 := by
    calc ∑ v, ((L.card : ℝ) / x - a v) ^ 2
        = ∑ v, (((L.card : ℝ) / x) ^ 2 - 2 * ((L.card : ℝ) / x) * a v + a v ^ 2) :=
          sum_congr rfl (fun v _ => by ring)
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
          ← mul_sum]
  have hgoal : (L.card : ℝ) ^ 2 / x = (L.card : ℝ) * ((L.card : ℝ) / x) := by ring
  have hn0 : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
  rw [hgoal]
  rw [hY0] at hc0
  generalize hμ : (L.card : ℝ) / x = μ at hc0 hsub hT0 hexp ⊢
  generalize hn : (L.card : ℝ) = n at hc0 hsub hT0 hexp hμ hnN hSup hSlo hQ hn0 ⊢
  generalize hSd : ∑ v, a v = S at hexp hSup hSlo hQ
  generalize hQd : ∑ v, a v ^ 2 = Q at hexp hQ
  generalize hTd : ∑ v ∈ L, (μ - a v) ^ 2 = T at hc0 hsub hT0
  have hμx : μ * x = n := by rw [← hμ]; exact div_mul_cancel₀ n hx0.ne'
  have hμ0 : 0 ≤ μ := by rw [← hμ]; exact div_nonneg hn0 hx0.le
  have hμle : μ ≤ x := by
    by_contra h
    push_neg at h
    linarith [mul_lt_mul_of_pos_right h hx0]
  have hNμ : (Fintype.card ι : ℝ) * μ ^ 2 = n ^ 2 := by rw [← hx2, ← hμx]; ring
  have hT : T ≤ (3 * K + 1) * x ^ 3 := by
    refine hsub.trans ?_
    rw [hexp, hNμ]
    have h1 : 2 * μ * (n * (x - K)) ≤ 2 * μ * S := mul_le_mul_of_nonneg_left hSlo (by linarith)
    have h2 : n * (x + K) ≤ x ^ 2 * (x + K) := mul_le_mul_of_nonneg_right hnN (by linarith)
    have h3 : K * x ^ 2 ≤ K * x ^ 3 := by
      refine mul_le_mul_of_nonneg_left ?_ hK
      linarith [mul_le_mul_of_nonneg_left hx1 (sq_nonneg x)]
    have h4 : μ * n ≤ x * x ^ 2 := mul_le_mul hμle hnN hn0 hx0.le
    have h5 : 2 * μ * (n * (x - K)) = 2 * n ^ 2 - 2 * K * (μ * n) := by rw [← hμx]; ring
    have h6 : K * (μ * n) ≤ K * (x * x ^ 2) := mul_le_mul_of_nonneg_left h4 hK
    linarith
  have hK1 : (0 : ℝ) ≤ 3 * K + 1 := by linarith
  have hx3 : (0 : ℝ) ≤ x ^ 3 := pow_nonneg hx0.le 3
  have hBn : (0 : ℝ) ≤ x ^ 2 * ((3 * K + 1) * x ^ 3) :=
    mul_nonneg (sq_nonneg x) (mul_nonneg hK1 hx3)
  have hB : n * T ≤ x ^ 2 * ((3 * K + 1) * x ^ 3) := by
    have hB1 : n * T ≤ x ^ 2 * T := mul_le_mul_of_nonneg_right hnN hT0
    have hB2 : x ^ 2 * T ≤ x ^ 2 * ((3 * K + 1) * x ^ 3) :=
      mul_le_mul_of_nonneg_left hT (sq_nonneg x)
    exact hB1.trans hB2
  have hYR : (n * μ - I) ^ 2 ≤ R ^ 2 := by linarith
  by_contra h
  push_neg at h
  have h' : R < n * μ - I := by linarith
  linarith [mul_self_lt_mul_self hR h']

/-- **Step 3.** every set `L` has at least `|L|²/√N - R` darts inside -/
theorem inside_ge (H : C4Free adj) {K x R : ℝ} (hx : x = √(Fintype.card V)) (hx1 : 1 ≤ x)
    (hK : 0 ≤ K) (hdeg : ∀ v, |((nb adj v).card : ℝ) - x| ≤ K) (hR : 0 ≤ R)
    (hR2 : (3 * K + 1) * x ^ 5 ≤ R ^ 2) (L : Finset V) :
    (L.card : ℝ) ^ 2 / x - R ≤ (inside adj L).card := by
  have hx2 : x ^ 2 = (Fintype.card V : ℝ) := by
    rw [hx]; exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hI : ((inside adj L).card : ℝ) = ∑ v ∈ L, ((L.filter (adj v)).card : ℝ) := by
    exact_mod_cast card_inside_nat L
  have hS : ∑ v, ((L.filter (adj v)).card : ℝ) = ∑ y ∈ L, ((nb adj y).card : ℝ) := by
    exact_mod_cast sum_filter_adj_nat H L
  have hQ : ∑ v, ((L.filter (adj v)).card : ℝ) ^ 2 ≤
      ∑ v, ((L.filter (adj v)).card : ℝ) + (L.card : ℝ) ^ 2 := by
    exact_mod_cast sum_sq_nat H L
  exact inside_core L (fun v => ((L.filter (adj v)).card : ℝ)) (fun y => ((nb adj y).card : ℝ))
    hx2 hx1 hK hdeg hR hR2 hI hS hQ

end KG
