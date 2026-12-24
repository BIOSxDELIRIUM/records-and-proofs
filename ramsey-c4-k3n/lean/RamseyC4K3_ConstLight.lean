import RamseyC4K3_ConstEdges
import RamseyC4K3_ConstAverage

/-!
# Theorem G, Step 5: many light edges

With `c = η² / (128 (K + 3)²)`, at least `c N^{3/2}` darts `(a, b)` satisfy
`|N[a] ∪ N[b]| ≤ 2 √N + η`.
-/

open Finset LocalCount K4 Km

namespace KG

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- the arithmetic of Step 5 when `W` is even -/
lemma light_arith {x K η c κ s T2 nE PI l p : ℝ} (hK : 0 ≤ K) (hη : 0 < η)
    (hκ : κ * (K + 3) = η / 8) (hκ0 : 0 ≤ κ) (hc0 : 0 < c) (hc8 : c ≤ η / 8)
    (hx : 2 / η + 2 ≤ x)
    (hl0 : 0 ≤ l) (hl : l < κ * x ^ 2) (hp0 : 0 ≤ p) (hlp : l + p ≤ x ^ 2)
    (hs : x ^ 2 * (x + η / 2) + p - l * (K + 2) ≤ s)
    (hG4 : s ^ 2 ≤ x ^ 2 * (x ^ 2 * (x ^ 2 - 1) + T2))
    (hT2 : T2 ≤ nE + s - PI) (hnE : nE < c * x ^ 3)
    (hPI : (x ^ 2 - l - p) ^ 2 / x - c * x ^ 3 ≤ PI) : False := by
  have hη2 : 0 < 2 / η := by positivity
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx2p : 0 < x ^ 2 := by positivity
  have hx4p : 0 < x ^ 4 := by positivity
  have hx5p : 0 < x ^ 5 := by positivity
  have hκK : κ * (K + 2) ≤ η / 8 := by linarith
  have hlK : l * (K + 2) ≤ κ * x ^ 2 * (K + 2) := mul_le_mul_of_nonneg_right hl.le (by linarith)
  set u1 := x ^ 2 * (η / 2) + p - κ * x ^ 2 * (K + 2) with hu1
  have hu10 : 0 ≤ u1 := by
    have e1 : x ^ 2 * (κ * (K + 2)) ≤ x ^ 2 * (η / 8) := mul_le_mul_of_nonneg_left hκK hx2p.le
    have e2 : 0 ≤ x ^ 2 * η := by positivity
    linarith
  have hsu : x ^ 3 + u1 ≤ s := by linarith
  have h2x : 0 ≤ 2 * x ^ 3 - x ^ 2 := by
    have : 0 ≤ x ^ 2 * (2 * x - 1) := mul_nonneg hx2p.le (by linarith)
    linarith
  have hS : x ^ 6 - x ^ 5 + u1 * (2 * x ^ 3 - x ^ 2) ≤ s ^ 2 - x ^ 2 * s := by
    have e1 : 0 ≤ (s - x ^ 3 - u1) * (2 * x ^ 3 - x ^ 2) := mul_nonneg (by linarith) h2x
    have e2 : 0 ≤ (s - x ^ 3) ^ 2 := sq_nonneg _
    linarith
  have hA : (x ^ 2 - p) ^ 2 - 2 * (κ * x ^ 4) ≤ (x ^ 2 - l - p) ^ 2 := by
    have e1 : l * (x ^ 2 - p) ≤ l * x ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hl0
    have e2 : l * x ^ 2 ≤ κ * x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right hl.le hx2p.le
    have e3 : 0 ≤ l ^ 2 := sq_nonneg l
    linarith
  have hxPI : (x ^ 2 - l - p) ^ 2 - c * x ^ 4 ≤ x * PI := by
    have h := mul_le_mul_of_nonneg_left hPI hx0.le
    have e : x * ((x ^ 2 - l - p) ^ 2 / x - c * x ^ 3) = (x ^ 2 - l - p) ^ 2 - c * x ^ 4 := by
      field_simp
    linarith
  have h1 : x ^ 2 * T2 ≤ x ^ 2 * (nE + s - PI) := mul_le_mul_of_nonneg_left hT2 hx2p.le
  have h2 : x ^ 2 * nE < x ^ 2 * (c * x ^ 3) := mul_lt_mul_of_pos_left hnE hx2p
  have h3 : x * ((x ^ 2 - l - p) ^ 2 - c * x ^ 4) ≤ x * (x * PI) :=
    mul_le_mul_of_nonneg_left hxPI hx0.le
  have h4 : x * ((x ^ 2 - p) ^ 2 - 2 * (κ * x ^ 4)) ≤ x * (x ^ 2 - l - p) ^ 2 :=
    mul_le_mul_of_nonneg_left hA hx0.le
  have h5 : s ^ 2 - x ^ 2 * s <
      x ^ 6 - x ^ 4 + 2 * c * x ^ 5 - x * (x ^ 2 - p) ^ 2 + 2 * κ * x ^ 5 := by
    linarith
  have h6 : p * x ^ 2 ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hx2p.le
  have h7 : 0 ≤ p ^ 2 * x := by positivity
  have h8a : 0 ≤ κ * K * x ^ 4 := by positivity
  have h8b : 0 ≤ κ * x ^ 4 := by positivity
  have h8 : x ^ 5 * (η / 2) < x ^ 4 * (η / 2 + 1) := by
    have e1 : x ^ 5 * (η / 2) ≤ x ^ 5 * (η - 2 * (κ * (K + 3)) - 2 * c) :=
      mul_le_mul_of_nonneg_left (by linarith) hx5p.le
    rw [hu1] at hS
    linarith
  have h9 : x ^ 4 * (x * (η / 2)) < x ^ 4 * (η / 2 + 1) := by linarith
  have h10 : x * (η / 2) < η / 2 + 1 := lt_of_mul_lt_mul_left h9 hx4p.le
  have h11 : 2 + 2 * η ≤ x * η := by
    have := mul_le_mul_of_nonneg_right hx hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne'] at this
  linarith

/-- **Step 5.** -/
theorem light_edges (H : C4Free adj) {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1)
    (hdeg : ∀ v, |((nb adj v).card : ℝ) - √(Fintype.card V)| ≤ K)
    (hx1 : 2 / η + 2 ≤ √(Fintype.card V))
    (hx2 : (3 * K + 1) / (η ^ 2 / (128 * (K + 3) ^ 2)) ^ 2 ≤ √(Fintype.card V)) :
    η ^ 2 / (128 * (K + 3) ^ 2) * √(Fintype.card V) ^ 3 ≤
      (((darts adj).filter (fun p => ((cov adj {p.1, p.2}).card : ℝ) ≤
        2 * √(Fintype.card V) + η)).card : ℝ) := by
  have hxx : √(Fintype.card V : ℝ) ^ 2 = Fintype.card V := Real.sq_sqrt (Nat.cast_nonneg _)
  have hη2 : 0 < 2 / η := by positivity
  have hN1 : 1 ≤ Fintype.card V := by
    have h : (1 : ℝ) ≤ Fintype.card V := by rw [← hxx]; nlinarith
    exact_mod_cast h
  have hs1 := sum_deg_lt H hN1
  have hs2 := sq_sum_deg_le H
  have hdarts := card_darts (adj := adj)
  set x := √(Fintype.card V : ℝ) with hxdef
  set c := η ^ 2 / (128 * (K + 3) ^ 2) with hcdef
  set κ := η / (8 * (K + 3)) with hκdef
  rw [← hxx] at hs1 hs2
  have hx0 : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith
  have hx2p : 0 < x ^ 2 := by positivity
  have hK3 : 0 < K + 3 := by linarith
  have hc0 : 0 < c := by positivity
  have hκ0 : 0 < κ := by positivity
  have hκK : κ * (K + 3) = η / 8 := by
    rw [hκdef]
    field_simp
  have hc2 : 2 * c = κ ^ 2 := by
    rw [hcdef, hκdef]
    field_simp
    ring
  have hc8 : c ≤ η / 8 := by
    have e : c * (128 * (K + 3) ^ 2) = η ^ 2 := by
      rw [hcdef]
      field_simp
    have e2 : 0 ≤ c * (128 * ((K + 3) ^ 2 - 1)) :=
      mul_nonneg hc0.le (by nlinarith)
    have e3 : η ^ 2 ≤ η := by nlinarith
    nlinarith
  have hR2 : (3 * K + 1) * x ^ 5 ≤ (c * x ^ 3) ^ 2 := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < c ^ 2)).mp hx2
    have h2 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ x ^ 5)
    nlinarith
  have hE : ∀ L : Finset V, (L.card : ℝ) ^ 2 / x - c * x ^ 3 ≤ (inside adj L).card :=
    fun L => inside_ge H hxdef hx1' hK hdeg (by positivity) hR2 L
  by_contra hcon
  push_neg at hcon
  set LD := (darts adj).filter (fun p => ((cov adj {p.1, p.2}).card : ℝ) ≤ 2 * x + η) with hLD
  set W : ℕ := ⌊2 * x + η⌋₊ + 1 with hW
  have hW1 : 2 * x + η < W := by rw [hW]; push_cast; exact Nat.lt_floor_add_one _
  have hW2 : (W : ℝ) ≤ 2 * x + η + 1 := by
    rw [hW]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ 2 * x + η)]
  set D : ℕ := (W + 1) / 2 with hD
  have hDW : 2 * D ≤ W + 1 := by rw [hD]; omega
  set L := univ.filter (fun v => (nb adj v).card < D) with hL
  set Φ := univ.filter (fun v => (nb adj v).card = D) with hΦ
  set P := univ.filter (fun v => D + 1 ≤ (nb adj v).card) with hP
  have hlight : ∀ q ∈ darts adj, (cov adj {q.1, q.2}).card + 1 ≤ W → q ∈ LD := by
    intro q hq h
    rw [hLD, mem_filter]
    refine ⟨hq, ?_⟩
    have : ((cov adj {q.1, q.2}).card : ℝ) + 1 ≤ W := by exact_mod_cast h
    linarith
  have hinL : inside adj L ⊆ LD := by
    intro q hq
    rw [mem_inside] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    simp only [hL, mem_filter, mem_univ, true_and] at h2 h3
    refine hlight q (mem_darts.mpr h1) ?_
    have e1 := cov_pair_le H h1
    omega
  have hLsmall : (L.card : ℝ) < κ * x ^ 2 := by
    have h1 := hE L
    have h2 : ((inside adj L).card : ℝ) ≤ LD.card := by exact_mod_cast card_le_card hinL
    have h3 : (L.card : ℝ) ^ 2 / x < 2 * c * x ^ 3 := by linarith
    have h4 : (L.card : ℝ) ^ 2 < 2 * c * x ^ 3 * x := (div_lt_iff₀ hx0).mp h3
    have h5 : (L.card : ℝ) ^ 2 < (κ * x ^ 2) ^ 2 := by
      have : (κ * x ^ 2) ^ 2 = 2 * c * x ^ 3 * x := by rw [hc2]; ring
      linarith
    by_contra h6
    push_neg at h6
    have h7 : (κ * x ^ 2) ^ 2 ≤ (L.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
    linarith
  have hD3 : (D : ℝ) ≤ x + 2 := by
    have : (2 * D : ℝ) ≤ W + 1 := by exact_mod_cast hDW
    linarith
  have hvert : ∀ v, (D : ℝ) + (if v ∈ P then 1 else 0) - (if v ∈ L then K + 2 else 0) ≤
      (nb adj v).card := by
    intro v
    have hd := abs_le.mp (hdeg v)
    by_cases hvL : v ∈ L
    · have hvP : v ∉ P := by
        simp only [hL, hP, mem_filter, mem_univ, true_and, not_le] at hvL ⊢
        omega
      rw [if_pos hvL, if_neg hvP]
      linarith [hd.1]
    · rw [if_neg hvL]
      simp only [hL, mem_filter, mem_univ, true_and, not_lt] at hvL
      by_cases hvP : v ∈ P
      · rw [if_pos hvP]
        simp only [hP, mem_filter, mem_univ, true_and] at hvP
        have : ((D + 1 : ℕ) : ℝ) ≤ (nb adj v).card := by exact_mod_cast hvP
        push_cast at this
        linarith
      · rw [if_neg hvP]
        have : (D : ℝ) ≤ (nb adj v).card := by exact_mod_cast hvL
        linarith
  have hsum : x ^ 2 * D + P.card - L.card * (K + 2) ≤ ∑ v, ((nb adj v).card : ℝ) := by
    have h := sum_le_sum (fun v (_ : v ∈ univ) => hvert v)
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hxx] at h
    have e1 : ∑ v : V, (if v ∈ P then (1 : ℝ) else 0) = P.card := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    have e2 : ∑ v : V, (if v ∈ L then K + 2 else 0) = L.card * (K + 2) := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    rw [e1, e2] at h
    exact h
  have hcover : univ ⊆ L ∪ Φ ∪ P := by
    intro v _
    simp only [hL, hΦ, hP, mem_union, mem_filter, mem_univ, true_and]
    omega
  have hdisj : L ∩ P = ∅ := by
    ext v
    simp only [hL, hP, mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    omega
  have hN : x ^ 2 ≤ L.card + Φ.card + P.card := by
    have h1 := card_le_card hcover
    rw [card_univ] at h1
    have h2 := card_union_le (L ∪ Φ) P
    have h3 := card_union_le L Φ
    rw [hxx]
    exact_mod_cast h1.trans (h2.trans (Nat.add_le_add_right h3 _))
  have hLP : (L.card : ℝ) + P.card ≤ x ^ 2 := by
    have h1 := card_union_add_card_inter L P
    rw [hdisj, card_empty, add_zero] at h1
    have h2 := card_le_univ (L ∪ P)
    have h3 : L.card + P.card ≤ Fintype.card V := by rw [← h1]; exact h2
    rw [hxx]
    exact_mod_cast h3
  rcases Nat.even_or_odd W with hWe | hWo
  · have h2D : 2 * D = W := by
      rw [hD]
      obtain ⟨k, hk⟩ := hWe
      omega
    have hDx : x + η / 2 < D := by
      have : (2 * D : ℝ) = W := by exact_mod_cast h2D
      linarith
    have hT2 : ((triDarts adj).card : ℝ) ≤ LD.card + ((darts adj).card - (inside adj Φ).card) := by
      have h1 : triDarts adj ⊆ LD ∪ (darts adj \ inside adj Φ) := by
        intro q hq
        rw [mem_triDarts] at hq
        obtain ⟨h1, c, h2, h3⟩ := hq
        rw [mem_union, mem_sdiff]
        by_cases hin : q ∈ inside adj Φ
        · left
          rw [mem_inside] at hin
          obtain ⟨_, ha, hb⟩ := hin
          simp only [hΦ, mem_filter, mem_univ, true_and] at ha hb
          refine hlight q (mem_darts.mpr h1) ?_
          have e := cov_pair_le_of_tri H h1 h2 h3
          omega
        · right
          exact ⟨mem_darts.mpr h1, hin⟩
      have h2 := card_le_card h1
      have h3 := card_union_le LD (darts adj \ inside adj Φ)
      have h4 := card_sdiff_add_card_eq_card (show inside adj Φ ⊆ darts adj from filter_subset _ _)
      have h5 : ((darts adj \ inside adj Φ).card : ℝ) + (inside adj Φ).card = (darts adj).card := by
        exact_mod_cast h4
      have h6 : ((triDarts adj).card : ℝ) ≤ LD.card + (darts adj \ inside adj Φ).card := by
        exact_mod_cast h2.trans h3
      linarith
    have hΦ1 : (x ^ 2 - L.card - P.card : ℝ) ≤ Φ.card := by linarith
    have hΦ0 : (0 : ℝ) ≤ x ^ 2 - L.card - P.card := by linarith
    have hPI : (x ^ 2 - L.card - P.card) ^ 2 / x - c * x ^ 3 ≤ (inside adj Φ).card := by
      have h1 := hE Φ
      have h2 : (x ^ 2 - L.card - P.card) ^ 2 ≤ (Φ.card : ℝ) ^ 2 := pow_le_pow_left₀ hΦ0 hΦ1 2
      have h3 : (x ^ 2 - L.card - P.card) ^ 2 / x ≤ (Φ.card : ℝ) ^ 2 / x :=
        div_le_div_of_nonneg_right h2 hx0.le
      linarith
    have e1 : x ^ 2 * (x + η / 2) ≤ x ^ 2 * D := mul_le_mul_of_nonneg_left hDx.le hx2p.le
    exact light_arith (x := x) (K := K) (η := η) (c := c) (κ := κ)
      (s := ∑ v, ((nb adj v).card : ℝ)) (T2 := (triDarts adj).card) (nE := LD.card)
      (PI := (inside adj Φ).card) (l := L.card) (p := P.card)
      hK hη hκK hκ0.le hc0 hc8 hx1 (Nat.cast_nonneg _) hLsmall (Nat.cast_nonneg _) hLP
      (by linarith) hs2 (by linarith) hcon hPI
  · have h2D : 2 * D = W + 1 := by
      rw [hD]
      obtain ⟨k, hk⟩ := hWo
      omega
    have hDx : x + 1 / 2 + η / 2 < D := by
      have : (2 * D : ℝ) = W + 1 := by exact_mod_cast h2D
      linarith
    have e1 : x ^ 2 * (x + 1 / 2 + η / 2) ≤ x ^ 2 * D := mul_le_mul_of_nonneg_left hDx.le hx2p.le
    have e2 : (L.card : ℝ) * (K + 2) ≤ κ * x ^ 2 * (K + 2) :=
      mul_le_mul_of_nonneg_right hLsmall.le (by linarith)
    have e3 : x ^ 2 * (κ * (K + 2)) ≤ x ^ 2 * (η / 8) :=
      mul_le_mul_of_nonneg_left (by linarith) hx2p.le
    have e4 : 0 < x ^ 2 * η := mul_pos hx2p hη
    have e5 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    linarith

end KG
