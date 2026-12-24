import RamseyC4K3_ConstDegrees
import RamseyC4K3_ConstLight
import RamseyC4K3_ConstTriangles
import RamseyC4K3_ConstPosition

/-!
# Theorem G: the constant term of `R(C₄, K_{m,n})` for every `m`

`ramsey_C4_Kmn_upper`: `R(C₄, K_{m,n}) ≤ n + m √n + m + δ_m + ε` for large `n`
(`δ_m = 0` for even `m`, `1/2` for odd `m`).
`ramsey_C4_Kmn_lower`: `R(C₄, K_{m,n}) ≥ n + m √n + m - ε` for infinitely many `n`.
-/

open Finset LocalCount K4 Km SimpleGraph

namespace KG

/-- **(G0)** every `C₄`-free graph on `N` vertices, `N` large, has an `m`-set `T` with
`|N[T]| ≤ m √N - m²/2 + m + δ_m + ε`. -/
theorem G0 {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
      C4Free adj → X0 ≤ √(Fintype.card V : ℝ) →
      ∃ T : Finset V, T.card = m ∧ ((cov adj T).card : ℝ) ≤
        m * √(Fintype.card V : ℝ) - m ^ 2 / 2 + m + (if Even m then 0 else 1 / 2) + ε := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (m : ℝ) ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = C + 2 * m + 2 := ⟨_, rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min 1 (ε / m) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  have hK0 : 0 ≤ K := by rw [hKdef]; linarith
  have hη0 : 0 < η := by rw [hηdef]; exact lt_min one_pos (div_pos hε hm0)
  have hη1 : η ≤ 1 := by rw [hηdef]; exact min_le_left _ _
  have hηm : (m : ℝ) * η ≤ ε := by
    have h : η ≤ ε / m := by rw [hηdef]; exact min_le_right _ _
    rw [le_div_iff₀ hm0] at h
    linarith
  have hK3 : 0 < 128 * (K + 3) ^ 2 := mul_pos (by norm_num) (pow_pos (by linarith) 2)
  have hc5p : 0 < η ^ 2 / (128 * (K + 3) ^ 2) := div_pos (pow_pos hη0 2) hK3
  have hc7p : 0 < η / (2 * (3 * K + 13)) := div_pos hη0 (by linarith)
  refine ⟨(C + 2 * m + 4) ^ 2 + (2 / η + 2) + (3 * K + 1) / (η ^ 2 / (128 * (K + 3) ^ 2)) ^ 2 +
    (2 * K + 4) + ((K ^ 2 + K) / η + 1) + (6 * K ^ 2 + 3 * K + 1) + (K + 1) * (m + 1) +
    4 * m * (2 * K + 4 + m) / (η ^ 2 / (128 * (K + 3) ^ 2)) + 1, ?_⟩
  intro V _ _ adj _ H hX
  have t1 : 0 ≤ (C + 2 * m + 4) ^ 2 := sq_nonneg _
  have t2 : 0 ≤ 2 / η + 2 := by have := div_pos two_pos hη0; linarith
  have t3 : 0 ≤ (3 * K + 1) / (η ^ 2 / (128 * (K + 3) ^ 2)) ^ 2 :=
    div_nonneg (by linarith) (sq_nonneg _)
  have t4 : 0 ≤ 2 * K + 4 := by linarith
  have t5 : 0 ≤ (K ^ 2 + K) / η + 1 := by
    have := div_nonneg (by nlinarith : (0 : ℝ) ≤ K ^ 2 + K) hη0.le
    linarith
  have t6 : 0 ≤ 6 * K ^ 2 + 3 * K + 1 := by nlinarith
  have t7 : 0 ≤ (K + 1) * (m + 1) := mul_nonneg (by linarith) (by linarith)
  have t8 : 0 ≤ 4 * m * (2 * K + 4 + m) / (η ^ 2 / (128 * (K + 3) ^ 2)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hc5p.le
  have hx1 : (C + 2 * m + 4) ^ 2 ≤ √(Fintype.card V : ℝ) := by linarith
  have hx2 : 2 / η + 2 ≤ √(Fintype.card V : ℝ) := by linarith
  have hx3 : (3 * K + 1) / (η ^ 2 / (128 * (K + 3) ^ 2)) ^ 2 ≤ √(Fintype.card V : ℝ) := by
    linarith
  have hx4 : 2 * K + 4 ≤ √(Fintype.card V : ℝ) := by linarith
  have hx5 : (K ^ 2 + K) / η + 1 ≤ √(Fintype.card V : ℝ) := by linarith
  have hx6 : 6 * K ^ 2 + 3 * K + 1 ≤ √(Fintype.card V : ℝ) := by linarith
  have hx7 : (K + 1) * (m + 1) ≤ √(Fintype.card V : ℝ) := by linarith
  have hx8 : 4 * m * (2 * K + 4 + m) / (η ^ 2 / (128 * (K + 3) ^ 2)) < √(Fintype.card V : ℝ) := by
    linarith
  have hδ0 : (0 : ℝ) ≤ (if Even m then 0 else 1 / 2) := by split_ifs <;> norm_num
  have hxpos : 0 < √(Fintype.card V : ℝ) := by linarith
  have hNpos : (0 : ℝ) < Fintype.card V := Real.sqrt_pos.mp hxpos
  by_contra hcon
  push_neg at hcon
  have hcov : ∀ T : Finset V, T.card = m →
      (m : ℝ) * √(Fintype.card V : ℝ) - C < (cov adj T).card := by
    intro T hT
    have := hcon T hT
    linarith
  have hdb := deg_bounds H (by omega : 1 ≤ m) hC0 hcov hx1
  rw [← hKdef] at hdb
  have hdeg : ∀ v, |((nb adj v).card : ℝ) - √(Fintype.card V : ℝ)| ≤ K := fun v => (hdb v).1
  have hnc : ∀ v, ((nc adj v).card : ℝ) ≤ (2 * K + 1) * √(Fintype.card V : ℝ) :=
    fun v => (hdb v).2
  have hLD5 := light_edges H hK0 hη0 hη1 hdeg hx2 hx3
  have hVT := light_vt H hK0 hη0 hη1 hdeg hx4 hx5 hx6
  generalize hxdef : √(Fintype.card V : ℝ) = x at hcon hdeg hnc hLD5 hVT hx4 hx7 hx8 hxpos
  generalize hLD : (darts adj).filter (fun p => ((cov adj {p.1, p.2}).card : ℝ) ≤ 2 * x + η) = LD
    at hLD5
  have hLsub : LD ⊆ darts adj := by rw [← hLD]; exact filter_subset _ _
  have hw : ∀ p ∈ LD, ((cov adj {p.1, p.2}).card : ℝ) ≤ 2 * x + η := by
    intro p hp
    rw [← hLD] at hp
    exact (mem_filter.mp hp).2
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℕ, Dn = ⌊x + K⌋₊ := ⟨_, rfl⟩
  obtain ⟨Zn, hZn⟩ : ∃ Zn : ℕ, Zn = ⌊(2 * K + 1) * x⌋₊ := ⟨_, rfl⟩
  have hd : ∀ v, (nb adj v).card ≤ Dn := fun v => by
    rw [hDn]
    exact Nat.le_floor (by linarith [(abs_le.mp (hdeg v)).2])
  have hz : ∀ v, (nc adj v).card ≤ Zn := fun v => by
    rw [hZn]
    exact Nat.le_floor (hnc v)
  have hDn1 : (Dn : ℝ) ≤ x + K := by rw [hDn]; exact Nat.floor_le (by linarith)
  have hZn1 : (Zn : ℝ) ≤ (2 * K + 1) * x := by
    rw [hZn]
    exact Nat.floor_le (mul_nonneg (by linarith) hxpos.le)
  have hcount : 2 * (m * (Dn + 1 + Zn + m * Dn)) * Dn + m * (Dn + 1) * Dn < LD.card := by
    have a1 : (Dn : ℝ) ≤ 2 * x := by linarith
    have a2 : (Dn : ℝ) + 1 ≤ 2 * x := by linarith
    have a3 : (Dn : ℝ) + 1 + Zn + m * Dn ≤ x * (2 * K + 3 + m) := by
      have : (m : ℝ) * Dn ≤ m * (x + K) := mul_le_mul_of_nonneg_left hDn1 hm0.le
      linarith
    have b1 : (m : ℝ) * ((Dn : ℝ) + 1 + Zn + m * Dn) * Dn ≤ m * (x * (2 * K + 3 + m)) * (2 * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a3 hm0.le) a1 (Nat.cast_nonneg _)
        (mul_nonneg hm0.le (mul_nonneg hxpos.le (by linarith)))
    have b2 : (m : ℝ) * ((Dn : ℝ) + 1) * Dn ≤ m * (2 * x) * (2 * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a2 hm0.le) a1 (Nat.cast_nonneg _)
        (mul_nonneg hm0.le (by linarith))
    have b3 : 4 * m * (2 * K + 4 + m) * x ^ 2 < η ^ 2 / (128 * (K + 3) ^ 2) * x ^ 3 := by
      have h := (div_lt_iff₀ hc5p).mp hx8
      have h2 := mul_lt_mul_of_pos_right h (pow_pos hxpos 2)
      linarith
    have b4 : ((2 * (m * (Dn + 1 + Zn + m * Dn)) * Dn + m * (Dn + 1) * Dn : ℕ) : ℝ) < LD.card := by
      push_cast
      linarith
    exact_mod_cast b4
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' m
  · -- even `m = 2k`: `k` light edges
    have hev : Even m := ⟨k, by omega⟩
    obtain ⟨S, hS, hSc⟩ := greedy H hd hz LD hLsub hw hcount ∅ k (by rw [card_empty]; omega)
    have h1 := hcon S (by rw [hS, card_empty]; omega)
    rw [if_pos hev] at h1
    have hc0 : cov adj (∅ : Finset V) = ∅ := by simp [cov]
    rw [hc0, card_empty] at hSc
    push_cast at hSc
    have hmk : (m : ℝ) = 2 * k := by exact_mod_cast hk
    rw [hmk] at h1 hηm
    linarith
  · -- odd `m = 2k + 1`
    have hodd : ¬ Even m := Nat.not_even_iff_odd.mpr ⟨k, hk⟩
    have hk1 : 1 ≤ k := by omega
    have hmk : (m : ℝ) = 2 * k + 1 := by exact_mod_cast hk
    have hkη : (0 : ℝ) ≤ k * η := mul_nonneg (Nat.cast_nonneg _) hη0.le
    rcases hVT with hV | hT
    · -- a light vertex and `k` light edges
      have hpos := lt_of_lt_of_le (mul_pos hc7p hNpos) hV
      obtain ⟨v, hv⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
      rw [mem_filter] at hv
      obtain ⟨S, hS, hSc⟩ := greedy H hd hz LD hLsub hw hcount {v} k
        (by rw [card_singleton]; omega)
      have h1 := hcon S (by rw [hS, card_singleton]; omega)
      rw [if_neg hodd] at h1
      have hcv : ((cov adj {v}).card : ℝ) ≤ x + η + 1 := by
        have e : cov adj {v} = cl adj v := by simp [cov]
        rw [e, card_cl H]
        push_cast
        linarith [hv.2]
      rw [card_singleton] at hSc
      push_cast at hSc
      rw [hmk] at h1 hηm
      linarith
    · -- a light triangle and `k - 1` light edges
      have hpos := lt_of_lt_of_le (mul_pos hc7p (pow_pos hxpos 3)) hT
      obtain ⟨t, ht⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
      rw [mem_filter, mem_tri] at ht
      obtain ⟨⟨hab, hbc, hac⟩, hsum⟩ := ht
      have h3 := card_triple H hab hac hbc
      obtain ⟨S, hS, hSc⟩ := greedy H hd hz LD hLsub hw hcount {t.1, t.2.1, t.2.2} (k - 1)
        (by rw [h3]; omega)
      have h1 := hcon S (by rw [hS, h3]; omega)
      rw [if_neg hodd] at h1
      have hct : ((cov adj {t.1, t.2.1, t.2.2}).card : ℝ) + 3 ≤
          (nb adj t.1).card + (nb adj t.2.1).card + (nb adj t.2.2).card := by
        exact_mod_cast cov_tri_le H hab hac hbc
      rw [h3] at hSc
      have hk' : ((k - 1 : ℕ) : ℝ) = k - 1 := by
        rw [Nat.cast_sub hk1]
        simp
      rw [hk'] at hSc
      push_cast at hSc
      rw [hmk] at h1 hηm
      linarith

end KG

/-- **Theorem G, upper bound**, as a statement about graphs: for large `n` every graph on
`⌊n + m √n + m + δ_m + ε⌋` vertices contains a `C₄` or has a `K_{m,n}` in its complement. -/
theorem forces_C4_Kmn_large : ∀ m ≥ 2, ∀ ε > 0, ∃ n0 : ℕ, ∀ n ≥ n0,
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n))
      ⌊(n : ℝ) + m * √n + m + (if Even m then 0 else 1 / 2) + ε⌋₊ := by
  intro m hm ε hε
  obtain ⟨X0, hX0⟩ := KG.G0 hm (half_pos hε)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, (if Even m then (0 : ℝ) else 1 / 2) = δ := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [← hδ]; split_ifs <;> norm_num
  have hδ1 : δ ≤ 1 / 2 := by rw [← hδ]; split_ifs <;> norm_num
  rw [hδ]
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = max X0 (m * (m + 1 + ε) / ε) := ⟨_, rfl⟩
  have hY1 : 0 < m * (m + 1 + ε) / ε := by positivity
  have hY0 : 0 < Y := by rw [hY]; exact lt_of_lt_of_le hY1 (le_max_right _ _)
  refine ⟨⌈Y ^ 2⌉₊, fun n hn => ?_⟩
  have hn' : Y ^ 2 ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hyY : Y ≤ √(n : ℝ) := by
    rw [show Y = √(Y ^ 2) from (Real.sqrt_sq hY0.le).symm]
    exact Real.sqrt_le_sqrt hn'
  have hy2 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hy0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have hval0 : (0 : ℝ) ≤ n + m * √n + m + δ + ε := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊(n : ℝ) + m * √n + m + δ + ε⌋₊ := ⟨_, rfl⟩
  have hM1 : (n : ℝ) + m * √n + m + δ + ε < M + 1 := by rw [hM]; exact Nat.lt_floor_add_one _
  have hM2 : (M : ℝ) ≤ n + m * √n + m + δ + ε := by rw [hM]; exact Nat.floor_le hval0
  have hnM : n ≤ M := by
    rw [hM]
    exact Nat.le_floor (by nlinarith)
  have hF : Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) M := by
    intro G
    classical
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [contains_C4_iff] at h1
    rw [contains_Kmn_compl_iff] at h2
    have H : C4Free G.Adj := ⟨fun x y h => h.symm, fun x => G.irrefl,
      fun a b c d hac hbd hab hbc hcd hda =>
        h1 ⟨a, b, c, d, hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne, hab, hbc, hcd, hda⟩⟩
    have hcov : ∀ T : Finset (Fin M), T.card = m → M + 1 ≤ n + (cov G.Adj T).card := by
      intro T hT
      by_contra hlt
      push_neg at hlt
      have h3 := card_compl_add_card (cov G.Adj T)
      rw [Fintype.card_fin] at h3
      have h4 : n ≤ (cov G.Adj T)ᶜ.card := by omega
      obtain ⟨S, hS, hS'⟩ := exists_subset_card_eq h4
      refine h2 ⟨T, S, hT, hS', fun t ht x hx => ?_⟩
      have h5 : x ∉ cl G.Adj t := fun h => mem_compl.mp (hS hx) (mem_biUnion.mpr ⟨t, ht, h⟩)
      rw [mem_cl] at h5
      push_neg at h5
      exact h5
    have hXM : X0 ≤ √(Fintype.card (Fin M) : ℝ) := by
      rw [Fintype.card_fin]
      have e1 : √(n : ℝ) ≤ √(M : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnM)
      have e2 : X0 ≤ Y := by rw [hY]; exact le_max_left _ _
      linarith
    obtain ⟨T, hT, hTc⟩ := hX0 (Fin M) G.Adj H hXM
    rw [Fintype.card_fin, hδ] at hTc
    have h7 : (M : ℝ) + 1 ≤ n + (cov G.Adj T).card := by exact_mod_cast hcov T hT
    have hz2 : √(M : ℝ) ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg _)
    have hz0 : 0 ≤ √(M : ℝ) := Real.sqrt_nonneg _
    have h8 : 2 * m * √(n : ℝ) + m ^ 2 + ε < 2 * m * √(M : ℝ) := by linarith
    have h9 : (2 * m * √(n : ℝ) + m ^ 2 + ε) ^ 2 < (2 * m * √(M : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ h8 (by positivity) (by norm_num)
    have e1 : (2 * m * √(M : ℝ)) ^ 2 = 4 * m ^ 2 * M := by rw [mul_pow, hz2]; ring
    have e2 : (2 * m * √(n : ℝ) + m ^ 2 + ε) ^ 2 =
        4 * m ^ 2 * n + 4 * m * √(n : ℝ) * (m ^ 2 + ε) + (m ^ 2 + ε) ^ 2 := by
      have : (2 * m * √(n : ℝ) + m ^ 2 + ε) ^ 2 =
          4 * m ^ 2 * √(n : ℝ) ^ 2 + 4 * m * √(n : ℝ) * (m ^ 2 + ε) + (m ^ 2 + ε) ^ 2 := by ring
      rw [this, hy2]
    have e3 : 4 * m ^ 2 * (M : ℝ) ≤ 4 * m ^ 2 * (n + m * √n + m + δ + ε) :=
      mul_le_mul_of_nonneg_left hM2 (by positivity)
    have e4 : (0 : ℝ) ≤ (m ^ 2 + ε) ^ 2 := sq_nonneg _
    have e5 : 4 * m * (√(n : ℝ) * ε) < 4 * m * (m * (m + δ + ε)) := by linarith
    have e6 : √(n : ℝ) * ε < m * (m + δ + ε) := lt_of_mul_lt_mul_left e5 (by positivity)
    have hyb : m * (m + 1 + ε) / ε ≤ √(n : ℝ) := by
      have : m * (m + 1 + ε) / ε ≤ Y := by rw [hY]; exact le_max_right _ _
      linarith
    have hyb' : m * (m + 1 + ε) ≤ √(n : ℝ) * ε := (div_le_iff₀ hε).mp hyb
    have e7 : m * (m + δ + ε) < m * (m + 1 + ε) := mul_lt_mul_of_pos_left (by linarith) hm0
    linarith
  rw [← hM]
  exact hF

/-- **Theorem G, upper bound.** -/
theorem ramsey_C4_Kmn_upper : ∀ m ≥ 2, ∀ ε > 0, ∃ n0 : ℕ, ∀ n ≥ n0,
    (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) : ℝ) ≤
      n + m * √n + m + (if Even m then 0 else 1 / 2) + ε := by
  intro m hm ε hε
  obtain ⟨n0, h⟩ := forces_C4_Kmn_large m hm ε hε
  refine ⟨n0, fun n hn => ?_⟩
  have h1 : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) ≤
      ⌊(n : ℝ) + m * √n + m + (if Even m then 0 else 1 / 2) + ε⌋₊ := by
    rw [graphRamsey_def]
    exact Nat.sInf_le (h n hn)
  have h2 : (0 : ℝ) ≤ if Even m then 0 else 1 / 2 := by split_ifs <;> norm_num
  have h3 : (0 : ℝ) ≤ (n : ℝ) + m * √n + m := by positivity
  have h4 : (0 : ℝ) ≤ (n : ℝ) + m * √n + m + (if Even m then 0 else 1 / 2) + ε := by linarith
  exact le_trans (by exact_mod_cast h1) (Nat.floor_le h4)

/-- **Theorem G, lower bound.** -/
theorem ramsey_C4_Kmn_lower : ∀ m ≥ 2, ∀ ε > 0, ∀ n0 : ℕ, ∃ n ≥ n0,
    (n : ℝ) + m * √n + m - ε ≤
      graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) := by
  intro m hm ε hε n0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨q, hqge, hqp⟩ := Nat.exists_infinite_primes
    (200 * m ^ 3 + n0 + ⌈(m : ℝ) * (m ^ 2 + 7) / ε⌉₊ + m)
  have hq1 : m ≤ q := by omega
  have h2 : (m - 1) * q ≤ q ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = q ^ 2 - (m - 1) * q + (m - 1).choose 2 + 1 := ⟨_, rfl⟩
  have hn' : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1 := by omega
  have hR := graphRamsey_C4_Kmn m q n hm hqp.isPrimePow (by omega) hn'
  have h5 : (m - 1) * q + q ≤ q ^ 2 := by
    have h6 : (m - 1) * q + q = m * q := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    rw [h6, pow_two]
    exact Nat.mul_le_mul_right q hq1
  refine ⟨n, by omega, ?_⟩
  rw [hR]
  push_cast
  -- real arithmetic
  have e2 : ((m - 1 : ℕ) : ℝ) = m - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have e3 : (((m - 1).choose 2 : ℕ) : ℝ) = (m - 1) * (m - 2) / 2 := by
    rw [Nat.cast_choose_two, e2]
    ring
  have e1 : (n : ℝ) + ((m - 1 : ℕ) : ℝ) * q = q ^ 2 + ((m - 1).choose 2 : ℕ) + 1 := by
    exact_mod_cast hn'
  rw [e2, e3] at e1
  have hqR : (m : ℝ) * (m ^ 2 + 7) / ε + m ≤ q := by
    have h7 : ((200 * m ^ 3 + n0 + ⌈(m : ℝ) * (m ^ 2 + 7) / ε⌉₊ + m : ℕ) : ℝ) ≤ q := by
      exact_mod_cast hqge
    push_cast at h7
    have h8 := Nat.le_ceil ((m : ℝ) * (m ^ 2 + 7) / ε)
    have h9 : (0 : ℝ) ≤ 200 * m ^ 3 + n0 := by positivity
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = q - (m - 1) / 2 := ⟨_, rfl⟩
  have hnA : (n : ℝ) = A ^ 2 + (m ^ 2 - 4 * m + 7) / 4 := by
    rw [hA]
    linear_combination e1
  have hAε : (m : ℝ) * (m ^ 2 + 7) ≤ A * ε := by
    have h10 : (m : ℝ) * (m ^ 2 + 7) / ε ≤ A := by rw [hA]; linarith
    exact (div_le_iff₀ hε).mp h10
  have hA0 : 0 < A := by
    have : 0 < (m : ℝ) * (m ^ 2 + 7) / ε := by positivity
    rw [hA]
    linarith
  have hb : (m ^ 2 - 4 * m + 7) / 4 ≤ 2 * A * ε / m := by
    rw [le_div_iff₀ hm0]
    nlinarith
  have hsq : (n : ℝ) ≤ (A + ε / m) ^ 2 := by
    have e4 : (A + ε / m) ^ 2 = A ^ 2 + 2 * A * ε / m + (ε / m) ^ 2 := by ring
    rw [hnA, e4]
    nlinarith [sq_nonneg (ε / m)]
  have hsqrt : √(n : ℝ) ≤ A + ε / m := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at this
  have e5 : (m : ℝ) * √(n : ℝ) ≤ m * A + ε := by
    have := mul_le_mul_of_nonneg_left hsqrt hm0.le
    rw [mul_add, mul_div_cancel₀ _ hm0.ne'] at this
    exact this
  rw [hA] at e5
  linarith
