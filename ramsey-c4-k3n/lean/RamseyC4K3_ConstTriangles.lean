import RamseyC4K3_ConstAverage

/-!
# Theorem G, Step 7: many light vertices or many light triangles

With `c = η / (2 (3K + 13))`: at least `c N` vertices have `d(v) ≤ √N + η`, or at least `c N^{3/2}`
ordered triangles have `d(x) + d(y) + d(z) ≤ 3 √N + 2 + η`.
-/

open Finset LocalCount K4 Km

namespace KG

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

lemma card_tri_fst_le (H : C4Free adj) (v : V) :
    ((tri adj).filter (fun t => t.1 = v)).card ≤ (nb adj v).card := by
  refine le_trans ?_ (pairs_nb_le H v)
  refine card_le_card_of_injOn (fun t => (t.2.1, t.2.2)) ?_ ?_
  · intro t ht
    simp only [mem_coe, mem_filter, mem_tri] at ht
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ht
    simp only [mem_coe, mem_filter, mem_product, mem_nb]
    rw [← h4]
    exact ⟨⟨h1, h3⟩, h2⟩
  · intro t ht t' ht' h
    simp only [mem_coe, mem_filter] at ht ht'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (ht.2.trans ht'.2.symm) (Prod.ext h.1 h.2)

lemma card_tri_snd_le (H : C4Free adj) (v : V) :
    ((tri adj).filter (fun t => t.2.1 = v)).card ≤ (nb adj v).card := by
  refine le_trans ?_ (pairs_nb_le H v)
  refine card_le_card_of_injOn (fun t => (t.1, t.2.2)) ?_ ?_
  · intro t ht
    simp only [mem_coe, mem_filter, mem_tri] at ht
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ht
    simp only [mem_coe, mem_filter, mem_product, mem_nb]
    rw [← h4]
    exact ⟨⟨H.symm _ _ h1, h2⟩, h3⟩
  · intro t ht t' ht' h
    simp only [mem_coe, mem_filter] at ht ht'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (ht.2.trans ht'.2.symm) h.2)

lemma card_tri_thd_le (H : C4Free adj) (v : V) :
    ((tri adj).filter (fun t => t.2.2 = v)).card ≤ (nb adj v).card := by
  refine le_trans ?_ (pairs_nb_le H v)
  refine card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
  · intro t ht
    simp only [mem_coe, mem_filter, mem_tri] at ht
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ht
    simp only [mem_coe, mem_filter, mem_product, mem_nb]
    rw [← h4]
    exact ⟨⟨H.symm _ _ h3, H.symm _ _ h2⟩, h1⟩
  · intro t ht t' ht' h
    simp only [mem_coe, mem_filter] at ht ht'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2 (ht.2.trans ht'.2.symm))

/-- `Σ_{t} (f(t₁) + f(t₂) + f(t₃)) ≤ 3 Σ_v f(v) d(v)` for `f ≥ 0` -/
lemma sum_tri_le (H : C4Free adj) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ t ∈ tri adj, (f t.1 + f t.2.1 + f t.2.2) ≤ 3 * ∑ v, f v * (nb adj v).card := by
  have key : ∀ g : V × V × V → V, (∀ v, ((tri adj).filter (fun t => g t = v)).card ≤ (nb adj v).card) →
      ∑ t ∈ tri adj, f (g t) ≤ ∑ v, f v * (nb adj v).card := by
    intro g hg
    rw [← sum_fiberwise (tri adj) g (fun t => f (g t))]
    refine sum_le_sum (fun v _ => ?_)
    have e : ∑ t ∈ (tri adj).filter (fun t => g t = v), f (g t) =
        ∑ t ∈ (tri adj).filter (fun t => g t = v), f v :=
      sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2])
    rw [e, sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hg v) (hf v)
  have h1 := key (fun t => t.1) (card_tri_fst_le H)
  have h2 := key (fun t => t.2.1) (card_tri_snd_le H)
  have h3 := key (fun t => t.2.2) (card_tri_thd_le H)
  rw [sum_add_distrib, sum_add_distrib]
  linarith

/-- the ordered triangles with a vertex in `B` -/
lemma card_tri_bad_le (H : C4Free adj) (B : Finset V) :
    ((tri adj).filter (fun t => t.1 ∈ B ∨ t.2.1 ∈ B ∨ t.2.2 ∈ B)).card ≤
      3 * ∑ v ∈ B, (nb adj v).card := by
  have h1 : (tri adj).filter (fun t => t.1 ∈ B ∨ t.2.1 ∈ B ∨ t.2.2 ∈ B) ⊆
      B.biUnion (fun v => (tri adj).filter (fun t => t.1 = v)) ∪
        B.biUnion (fun v => (tri adj).filter (fun t => t.2.1 = v)) ∪
        B.biUnion (fun v => (tri adj).filter (fun t => t.2.2 = v)) := by
    intro t ht
    simp only [mem_filter] at ht
    simp only [mem_union, mem_biUnion, mem_filter]
    rcases ht.2 with h | h | h
    · exact Or.inl (Or.inl ⟨t.1, h, ht.1, rfl⟩)
    · exact Or.inl (Or.inr ⟨t.2.1, h, ht.1, rfl⟩)
    · exact Or.inr ⟨t.2.2, h, ht.1, rfl⟩
  have e1 : (B.biUnion (fun v => (tri adj).filter (fun t => t.1 = v))).card ≤
      ∑ v ∈ B, (nb adj v).card := card_biUnion_le.trans (sum_le_sum (fun v _ => card_tri_fst_le H v))
  have e2 : (B.biUnion (fun v => (tri adj).filter (fun t => t.2.1 = v))).card ≤
      ∑ v ∈ B, (nb adj v).card := card_biUnion_le.trans (sum_le_sum (fun v _ => card_tri_snd_le H v))
  have e3 : (B.biUnion (fun v => (tri adj).filter (fun t => t.2.2 = v))).card ≤
      ∑ v ∈ B, (nb adj v).card := card_biUnion_le.trans (sum_le_sum (fun v _ => card_tri_thd_le H v))
  have h2 := card_le_card h1
  have h3 := card_union_le (B.biUnion (fun v => (tri adj).filter (fun t => t.1 = v)) ∪
        B.biUnion (fun v => (tri adj).filter (fun t => t.2.1 = v)))
      (B.biUnion (fun v => (tri adj).filter (fun t => t.2.2 = v)))
  have h4 := card_union_le (B.biUnion (fun v => (tri adj).filter (fun t => t.1 = v)))
      (B.biUnion (fun v => (tri adj).filter (fun t => t.2.1 = v)))
  omega

/-- the arithmetic of Step 7 -/
lemma tri_arith {x K η ρ s J Tr nL nT : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1)
    (hx1 : 2 * K + 4 ≤ x) (hx2 : (K ^ 2 + K) / η + 1 ≤ x) (hx3 : 6 * K ^ 2 + 3 * K + 1 ≤ x)
    (hρ1 : η < ρ) (hρ2 : ρ ≤ 1 + η) (hJ0 : 0 ≤ J) (hJK : J ≤ x ^ 2 * K)
    (hnL0 : 0 ≤ nL) (hnL : nL < η / (2 * (3 * K + 13)) * x ^ 2)
    (hnT : nT < η / (2 * (3 * K + 13)) * x ^ 3)
    (ha : x ^ 2 * (x + ρ) + J - nL * (ρ + K) ≤ s) (hb : s < x ^ 2 * (x + 1 / 2))
    (hc4 : s ^ 2 ≤ x ^ 2 * (x ^ 2 * (x ^ 2 - 1) + Tr))
    (hd2 : 1 ≤ 2 + η - 3 * ρ → 2 * (Tr - 3 * nL * (x + K) - nT) ≤ 3 * (x + K) * J)
    (hd1 : 0 < 2 + η - 3 * ρ → Tr - 3 * nL * (x + K) - nT ≤ 3 * (x + K) * J) : False := by
  set c := η / (2 * (3 * K + 13)) with hcdef
  have hc0 : 0 < c := by positivity
  have hcK : c * (3 * K + 13) = η / 2 := by
    rw [hcdef]
    field_simp
  have hcK0 : 0 ≤ c * K := mul_nonneg hc0.le hK
  have hx0 : 0 < x := by linarith
  have hx2p : 0 < x ^ 2 := by positivity
  have hx3p : 0 < x ^ 3 := by positivity
  have h1 : nL * (ρ + K) ≤ c * x ^ 2 * (K + 2) := by
    have : ρ + K ≤ K + 2 := by linarith
    calc nL * (ρ + K) ≤ nL * (K + 2) := mul_le_mul_of_nonneg_left this hnL0
      _ ≤ c * x ^ 2 * (K + 2) := mul_le_mul_of_nonneg_right hnL.le (by linarith)
  have hG5 : x ^ 2 * ρ + J < x ^ 2 / 2 + c * x ^ 2 * (K + 2) := by linarith
  have hcK2 : c * (K + 2) ≤ η / 6 := by linarith
  set u := x ^ 2 * ρ + J - c * x ^ 2 * (K + 2) with hu
  have hu0 : 0 < u := by
    have e1 : x ^ 2 * η < x ^ 2 * ρ := mul_lt_mul_of_pos_left hρ1 hx2p
    have e2 : x ^ 2 * (c * (K + 2)) ≤ x ^ 2 * (η / 6) := mul_le_mul_of_nonneg_left hcK2 hx2p.le
    have e3 : 0 < x ^ 2 * η := mul_pos hx2p hη
    linarith
  have hsu : x ^ 3 + u ≤ s := by linarith
  have hTr : 2 * x * u + x ^ 2 ≤ Tr := by
    have h2 : (x ^ 3 + u) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hsu 2
    have h3 : x ^ 2 * (2 * x * u + x ^ 2) ≤ x ^ 2 * Tr := by linarith [sq_nonneg u]
    exact le_of_mul_le_mul_left h3 hx2p
  have h4 : nL * (x + K) ≤ c * x ^ 2 * (x + K) := mul_le_mul_of_nonneg_right hnL.le (by linarith)
  have h5 : K * J ≤ K * (x ^ 2 * K) := mul_le_mul_of_nonneg_left hJK hK
  have hxJ : 0 ≤ x * J := mul_nonneg hx0.le hJ0
  rw [hu] at hTr
  by_cases hρ3 : 3 * ρ ≤ 1 + η
  · have hd := hd2 (by linarith)
    have h6 : 4 * x ^ 3 * ρ + x * J < 3 * K ^ 2 * x ^ 2 + c * x ^ 3 * (4 * K + 16) +
        6 * c * K * x ^ 2 := by linarith
    have h7 : x ^ 3 * η < x ^ 3 * ρ := mul_lt_mul_of_pos_left hρ1 hx3p
    have h8 : c * (4 * K + 16) * x ^ 3 ≤ η * x ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) hx3p.le
    have h9 : 6 * c * (K * x ^ 2) ≤ 1 * (K * x ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK hx2p.le)
    have h10 : x ^ 2 * (3 * x * η) < x ^ 2 * (3 * K ^ 2 + K) := by linarith
    have h11 : 3 * x * η < 3 * K ^ 2 + K := lt_of_mul_lt_mul_left h10 hx2p.le
    have h12 : K ^ 2 + K + η ≤ x * η := by
      have := mul_le_mul_of_nonneg_right hx2 hη.le
      rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    linarith
  · push_neg at hρ3
    have hρ4 : ρ < 1 / 2 + η / 6 := by
      have h : x ^ 2 * ρ < x ^ 2 * (1 / 2 + c * (K + 2)) := by linarith
      have h' := lt_of_mul_lt_mul_left h hx2p.le
      linarith
    have hd := hd1 (by linarith)
    have h6 : 2 * x ^ 3 * ρ < x * J + 3 * K ^ 2 * x ^ 2 + c * x ^ 3 * (2 * K + 8) +
        3 * c * K * x ^ 2 := by linarith
    have h7 : x * (x ^ 2 * ρ + J) < x * (x ^ 2 / 2 + c * x ^ 2 * (K + 2)) :=
      mul_lt_mul_of_pos_left hG5 hx0
    have h8 : x ^ 3 * (1 + η) < x ^ 3 * (3 * ρ) := mul_lt_mul_of_pos_left hρ3 hx3p
    have h9 : c * (3 * K + 10) * x ^ 3 ≤ η / 2 * x ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) hx3p.le
    have h10 : 3 * c * (K * x ^ 2) ≤ 1 * (K * x ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK hx2p.le)
    have h13 : 0 ≤ x ^ 3 * η := mul_nonneg hx3p.le hη.le
    have h11 : x ^ 2 * (x * (1 / 2)) < x ^ 2 * (3 * K ^ 2 + K) := by linarith
    have h12 : x * (1 / 2) < 3 * K ^ 2 + K := lt_of_mul_lt_mul_left h11 hx2p.le
    linarith

/-- **Step 7.** -/
theorem light_vt (H : C4Free adj) {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1)
    (hdeg : ∀ v, |((nb adj v).card : ℝ) - √(Fintype.card V)| ≤ K)
    (hx1 : 2 * K + 4 ≤ √(Fintype.card V)) (hx2 : (K ^ 2 + K) / η + 1 ≤ √(Fintype.card V))
    (hx3 : 6 * K ^ 2 + 3 * K + 1 ≤ √(Fintype.card V)) :
    η / (2 * (3 * K + 13)) * Fintype.card V ≤
        ((univ.filter (fun v => ((nb adj v).card : ℝ) ≤ √(Fintype.card V) + η)).card : ℝ) ∨
      η / (2 * (3 * K + 13)) * √(Fintype.card V) ^ 3 ≤
        (((tri adj).filter (fun t => ((nb adj t.1).card : ℝ) + (nb adj t.2.1).card +
          (nb adj t.2.2).card ≤ 3 * √(Fintype.card V) + 2 + η)).card : ℝ) := by
  have hxx : √(Fintype.card V : ℝ) ^ 2 = Fintype.card V := Real.sq_sqrt (Nat.cast_nonneg _)
  have hN1 : 1 ≤ Fintype.card V := by
    have h : (1 : ℝ) ≤ Fintype.card V := by rw [← hxx]; nlinarith
    exact_mod_cast h
  have hs1 := sum_deg_lt H hN1
  have hs2 := sq_sum_deg_le H
  have hT2 : ((triDarts adj).card : ℝ) ≤ (tri adj).card := by exact_mod_cast card_triDarts_le_tri
  set x := √(Fintype.card V : ℝ) with hxdef
  rw [← hxx] at hs1 hs2 ⊢
  have hx0 : 0 < x := by linarith
  have hx2p : 0 < x ^ 2 := by positivity
  by_contra hcon
  push_neg at hcon
  obtain ⟨hnL, hnT⟩ := hcon
  set Low := univ.filter (fun v => ((nb adj v).card : ℝ) ≤ x + η) with hLow
  set LT := (tri adj).filter (fun t => ((nb adj t.1).card : ℝ) + (nb adj t.2.1).card +
          (nb adj t.2.2).card ≤ 3 * x + 2 + η) with hLT
  set D : ℕ := ⌊x + η⌋₊ + 1 with hD
  have hD1 : x + η < D := by rw [hD]; push_cast; exact Nat.lt_floor_add_one _
  have hD2 : (D : ℝ) ≤ x + η + 1 := by
    rw [hD]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ x + η)]
  have hlow_iff : ∀ v, v ∈ Low ↔ (nb adj v).card < D := by
    intro v
    simp only [hLow, mem_filter, mem_univ, true_and]
    show _ ↔ _ < ⌊x + η⌋₊ + 1
    rw [Nat.lt_add_one_iff, Nat.le_floor_iff (by linarith)]
  set j : V → ℕ := fun v => (nb adj v).card - D with hj
  set J : ℝ := ∑ v, ((j v : ℕ) : ℝ) with hJdef
  have hjv : ∀ v, v ∉ Low → ((j v : ℕ) : ℝ) = (nb adj v).card - D := by
    intro v hv
    have h1 : D ≤ (nb adj v).card := by
      rw [hlow_iff] at hv
      push_neg at hv
      exact hv
    simp only [hj]
    rw [Nat.cast_sub h1]
  have hjv0 : ∀ v, v ∈ Low → j v = 0 := fun v hv =>
    Nat.sub_eq_zero_of_le ((hlow_iff v).mp hv).le
  have hjK : ∀ v, ((j v : ℕ) : ℝ) ≤ K := by
    intro v
    by_cases hv : v ∈ Low
    · rw [hjv0 v hv]
      simpa using hK
    · rw [hjv v hv]
      have := (abs_le.mp (hdeg v)).2
      linarith
  have hJ0 : 0 ≤ J := sum_nonneg (fun v _ => Nat.cast_nonneg _)
  have hJK : J ≤ x ^ 2 * K := by
    have h := sum_le_sum (fun v (_ : v ∈ univ) => hjK v)
    rw [sum_const, card_univ, nsmul_eq_mul, ← hxx] at h
    exact h
  have hvert : ∀ v, (D : ℝ) + ((j v : ℕ) : ℝ) - (if v ∈ Low then (D : ℝ) - x + K else 0) ≤
      (nb adj v).card := by
    intro v
    by_cases hv : v ∈ Low
    · rw [if_pos hv, hjv0 v hv]
      have := (abs_le.mp (hdeg v)).1
      push_cast
      linarith
    · rw [if_neg hv, hjv v hv]
      linarith
  have hsum : x ^ 2 * D + J - Low.card * ((D : ℝ) - x + K) ≤ ∑ v, ((nb adj v).card : ℝ) := by
    have h := sum_le_sum (fun v (_ : v ∈ univ) => hvert v)
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hxx] at h
    have e : ∑ v : V, (if v ∈ Low then (D : ℝ) - x + K else 0) = Low.card * ((D : ℝ) - x + K) := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    rw [e] at h
    exact h
  set G := (tri adj).filter (fun t => ¬ (t.1 ∈ Low ∨ t.2.1 ∈ Low ∨ t.2.2 ∈ Low) ∧ t ∉ LT) with hG
  have hTr : ((tri adj).card : ℝ) ≤ G.card + 3 * (Low.card * (x + K)) + LT.card := by
    have h1 : tri adj ⊆ G ∪ (tri adj).filter (fun t => t.1 ∈ Low ∨ t.2.1 ∈ Low ∨ t.2.2 ∈ Low) ∪ LT := by
      intro t ht
      simp only [mem_union, hG, mem_filter]
      by_cases h1 : t.1 ∈ Low ∨ t.2.1 ∈ Low ∨ t.2.2 ∈ Low
      · exact Or.inl (Or.inr ⟨ht, h1⟩)
      · by_cases h2 : t ∈ LT
        · exact Or.inr h2
        · exact Or.inl (Or.inl ⟨ht, h1, h2⟩)
    have h2 := card_le_card h1
    have h3 := card_union_le (G ∪ (tri adj).filter (fun t => t.1 ∈ Low ∨ t.2.1 ∈ Low ∨ t.2.2 ∈ Low)) LT
    have h4 := card_union_le G ((tri adj).filter (fun t => t.1 ∈ Low ∨ t.2.1 ∈ Low ∨ t.2.2 ∈ Low))
    have h5 := card_tri_bad_le H Low
    have h6 : ((tri adj).card : ℝ) ≤ G.card +
        ((tri adj).filter (fun t => t.1 ∈ Low ∨ t.2.1 ∈ Low ∨ t.2.2 ∈ Low)).card + LT.card := by
      exact_mod_cast h2.trans (h3.trans (Nat.add_le_add_right h4 _))
    have h7 : (((tri adj).filter (fun t => t.1 ∈ Low ∨ t.2.1 ∈ Low ∨ t.2.2 ∈ Low)).card : ℝ) ≤
        3 * ∑ v ∈ Low, ((nb adj v).card : ℝ) := by exact_mod_cast h5
    have h8 : ∑ v ∈ Low, ((nb adj v).card : ℝ) ≤ ∑ v ∈ Low, (x + K) :=
      sum_le_sum (fun v _ => by linarith [(abs_le.mp (hdeg v)).2])
    rw [sum_const, nsmul_eq_mul] at h8
    linarith
  have hgood : ∀ t ∈ G, 2 + η - 3 * ((D : ℝ) - x) < ((j t.1 + j t.2.1 + j t.2.2 : ℕ) : ℝ) := by
    intro t ht
    rw [hG, mem_filter] at ht
    obtain ⟨htri, hlow, hlt⟩ := ht
    push_neg at hlow
    have hnl : ¬ (((nb adj t.1).card : ℝ) + (nb adj t.2.1).card + (nb adj t.2.2).card ≤
        3 * x + 2 + η) := fun h => hlt (by rw [hLT, mem_filter]; exact ⟨htri, h⟩)
    push_neg at hnl
    push_cast
    rw [hjv _ hlow.1, hjv _ hlow.2.1, hjv _ hlow.2.2]
    linarith
  have hjsum : ∑ t ∈ tri adj, (((j t.1 : ℕ) : ℝ) + (j t.2.1 : ℕ) + (j t.2.2 : ℕ)) ≤
      3 * ((x + K) * J) := by
    have h1 := sum_tri_le H (fun v => ((j v : ℕ) : ℝ)) (fun v => Nat.cast_nonneg _)
    have h2 : ∑ v, ((j v : ℕ) : ℝ) * (nb adj v).card ≤ ∑ v, ((j v : ℕ) : ℝ) * (x + K) :=
      sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp (hdeg v)).2]) (Nat.cast_nonneg _))
    rw [← sum_mul] at h2
    rw [hJdef]
    nlinarith
  have hGsum : ∀ g : ℕ, (∀ t ∈ G, g ≤ j t.1 + j t.2.1 + j t.2.2) →
      (g : ℝ) * G.card ≤ 3 * ((x + K) * J) := by
    intro g hg
    have h1 : ∑ t ∈ G, (g : ℝ) ≤ ∑ t ∈ G, (((j t.1 : ℕ) : ℝ) + (j t.2.1 : ℕ) + (j t.2.2 : ℕ)) :=
      sum_le_sum (fun t ht => by exact_mod_cast hg t ht)
    have h2 : ∑ t ∈ G, (((j t.1 : ℕ) : ℝ) + (j t.2.1 : ℕ) + (j t.2.2 : ℕ)) ≤
        ∑ t ∈ tri adj, (((j t.1 : ℕ) : ℝ) + (j t.2.1 : ℕ) + (j t.2.2 : ℕ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => by positivity)
    rw [sum_const, nsmul_eq_mul] at h1
    linarith
  have hd2 : 1 ≤ 2 + η - 3 * ((D : ℝ) - x) →
      2 * ((tri adj).card - 3 * Low.card * (x + K) - LT.card) ≤ 3 * (x + K) * J := by
    intro h
    have hg : ∀ t ∈ G, 2 ≤ j t.1 + j t.2.1 + j t.2.2 := by
      intro t ht
      have h1 := hgood t ht
      have h2 : (1 : ℝ) < ((j t.1 + j t.2.1 + j t.2.2 : ℕ) : ℝ) := by linarith
      have h3 : 1 < j t.1 + j t.2.1 + j t.2.2 := by exact_mod_cast h2
      omega
    have := hGsum 2 hg
    push_cast at this
    linarith
  have hd1 : 0 < 2 + η - 3 * ((D : ℝ) - x) →
      (tri adj).card - 3 * Low.card * (x + K) - LT.card ≤ 3 * (x + K) * J := by
    intro h
    have hg : ∀ t ∈ G, 1 ≤ j t.1 + j t.2.1 + j t.2.2 := by
      intro t ht
      have h1 := hgood t ht
      have h2 : (0 : ℝ) < ((j t.1 + j t.2.1 + j t.2.2 : ℕ) : ℝ) := by linarith
      have h3 : 0 < j t.1 + j t.2.1 + j t.2.2 := by exact_mod_cast h2
      omega
    have := hGsum 1 hg
    push_cast at this
    linarith
  exact tri_arith (x := x) (K := K) (η := η) (ρ := (D : ℝ) - x) (s := ∑ v, ((nb adj v).card : ℝ))
    (J := J) (Tr := (tri adj).card) (nL := Low.card) (nT := LT.card) hK hη hη1 hx1 hx2 hx3
    (by linarith) (by linarith) hJ0 hJK (Nat.cast_nonneg _) hnL hnT (by linarith) hs1
    (hs2.trans (mul_le_mul_of_nonneg_left (by linarith) hx2p.le)) hd2 hd1

end KG
