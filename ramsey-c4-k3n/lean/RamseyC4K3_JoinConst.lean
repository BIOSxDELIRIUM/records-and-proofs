import RamseyC4K3_JoinS
import RamseyC4K3_JoinMain

/-!
# Theorem I: `R(C₄, F ∨ n K₁) ≤ n + m √n + 2m - 2ν + ε`

`F` is a graph on `Fin m`; a matching of its complement is given by an involution `σ` with
`¬ F.Adj i (σ i)`: its `ν` pairs `{i, σ i}` are the edges, its `a = m - 2ν` fixed points the unmatched
vertices.  For every `ε > 0` and all large `n`, `R(C₄, F ∨ n K₁) ≤ n + m √n + m + a + ε`.  The lower bound
`n + m √n + m - ε` holds for infinitely many `n` and every `F`; with a perfect matching (`a = 0`) the
two bounds meet.  For books (`F` complete, `a = m`): `R(C₄, B_n^{(m)}) ≤ n + m √n + 2m + ε`.
-/

open Finset LocalCount K4 Km SimpleGraph

/-- **Theorem I, upper bound with a floor.** -/
theorem forces_I_large (m : ℕ) (hm : 1 ≤ m) (F : SimpleGraph (Fin m)) (σ : Fin m → Fin m)
    (hσ : ∀ i, σ (σ i) = i) (hF : ∀ i, ¬ F.Adj i (σ i)) : ∀ ε > 0, ∃ n0 : ℕ, ∀ n ≥ n0,
    Forces (cycleGraph 4) (joinEmpty F n)
      ⌊(n : ℝ) + m * √n + m + (univ.filter (fun i => σ i = i)).card + ε⌋₊ := by
  intro ε hε
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = min 1 (ε / (2 * m)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηd]; exact lt_min one_pos (div_pos hε (by linarith))
  have hη1 : η ≤ 1 := by rw [hηd]; exact min_le_left _ _
  have hηm : (m : ℝ) * η ≤ ε / 2 := by
    have h : η ≤ ε / (2 * m) := by rw [hηd]; exact min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  obtain ⟨X0, hX0⟩ := KI.S' hm σ hσ hη0 hη1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, ((univ.filter (fun i => σ i = i)).card : ℝ) = δ := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [← hδ]; positivity
  rw [hδ]
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = max X0 (m * (m + δ + 1 + ε) / ε) := ⟨_, rfl⟩
  have hY1 : 0 < m * (m + δ + 1 + ε) / ε := by positivity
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
  have hFM : Forces (cycleGraph 4) (joinEmpty F n) M := by
    intro G
    classical
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have H := c4Free_of_not G h1
    have hXM : X0 ≤ √(Fintype.card (Fin M) : ℝ) := by
      rw [Fintype.card_fin]
      have e1 : √(n : ℝ) ≤ √(M : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnM)
      have e2 : X0 ≤ Y := by rw [hY]; exact le_max_left _ _
      linarith
    obtain ⟨g, hg, hgσ, hTc⟩ := hX0 (Fin M) G.Adj H hXM
    rw [Fintype.card_fin, hδ] at hTc
    have hcov : M + 1 ≤ n + (cov G.Adj (univ.image g)).card := by
      by_contra hlt
      push Not at hlt
      have h3 := card_compl_add_card (cov G.Adj (univ.image g))
      rw [Fintype.card_fin] at h3
      have h4 : n ≤ (cov G.Adj (univ.image g))ᶜ.card := by omega
      obtain ⟨S, hS, hS'⟩ := exists_subset_card_eq h4
      refine h2 (joinEmpty_le_compl G F g hg S hS' (fun w x hx => ?_) (fun i j hij hadj => ?_))
      · have h5 : x ∉ cl G.Adj (g w) := fun h =>
          mem_compl.mp (hS hx) (mem_biUnion.mpr ⟨g w, mem_image_of_mem g (mem_univ w), h⟩)
        rw [mem_cl] at h5
        push Not at h5
        exact h5
      · have := hgσ i j hadj
        rw [this] at hij
        exact hF i hij
    have h7 : (M : ℝ) + 1 ≤ n + (cov G.Adj (univ.image g)).card := by exact_mod_cast hcov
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
    have hyb : m * (m + δ + 1 + ε) / ε ≤ √(n : ℝ) := by
      have : m * (m + δ + 1 + ε) / ε ≤ Y := by rw [hY]; exact le_max_right _ _
      linarith
    have hyb' : m * (m + δ + 1 + ε) ≤ √(n : ℝ) * ε := (div_le_iff₀ hε).mp hyb
    have e7 : m * (m + δ + ε) < m * (m + δ + 1 + ε) := mul_lt_mul_of_pos_left (by linarith) hm0
    linarith
  rw [← hM]
  exact hFM

/-- **Theorem I, upper bound.** -/
theorem ramsey_I_upper (m : ℕ) (hm : 1 ≤ m) (F : SimpleGraph (Fin m)) (σ : Fin m → Fin m)
    (hσ : ∀ i, σ (σ i) = i) (hF : ∀ i, ¬ F.Adj i (σ i)) : ∀ ε > 0, ∃ n0 : ℕ, ∀ n ≥ n0,
    (graphRamsey (cycleGraph 4) (joinEmpty F n) : ℝ) ≤
      n + m * √n + m + (univ.filter (fun i => σ i = i)).card + ε := by
  intro ε hε
  obtain ⟨n0, h⟩ := forces_I_large m hm F σ hσ hF ε hε
  refine ⟨n0, fun n hn => ?_⟩
  have h1 : graphRamsey (cycleGraph 4) (joinEmpty F n) ≤
      ⌊(n : ℝ) + m * √n + m + (univ.filter (fun i => σ i = i)).card + ε⌋₊ := by
    rw [graphRamsey_def]
    exact Nat.sInf_le (h n hn)
  have h4 : (0 : ℝ) ≤ (n : ℝ) + m * √n + m + (univ.filter (fun i => σ i = i)).card + ε := by
    positivity
  exact le_trans (by exact_mod_cast h1) (Nat.floor_le h4)

/-- **Theorem I with `ν` matching edges**: `R(C₄, F ∨ n K₁) ≤ n + m √n + 2m - 2ν + ε`. -/
theorem ramsey_I_upper_nu (m ν : ℕ) (hm : 1 ≤ m) (F : SimpleGraph (Fin m)) (σ : Fin m → Fin m)
    (hσ : ∀ i, σ (σ i) = i) (hF : ∀ i, ¬ F.Adj i (σ i))
    (hν : (univ.filter (fun i => σ i ≠ i)).card = 2 * ν) : ∀ ε > 0, ∃ n0 : ℕ, ∀ n ≥ n0,
    (graphRamsey (cycleGraph 4) (joinEmpty F n) : ℝ) ≤ n + m * √n + 2 * m - 2 * ν + ε := by
  intro ε hε
  obtain ⟨n0, h⟩ := ramsey_I_upper m hm F σ hσ hF ε hε
  refine ⟨n0, fun n hn => ?_⟩
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => σ i = i)
  rw [card_univ, Fintype.card_fin, hν] at h1
  have h2 : ((univ.filter (fun i => σ i = i)).card : ℝ) = m - 2 * ν := by
    have : ((univ.filter (fun i => σ i = i)).card : ℝ) + 2 * ν = m := by exact_mod_cast h1
    linarith
  have := h n hn
  rw [h2] at this
  linarith

/-- **Theorem I, lower bound** (for every `F`): `R(C₄, F ∨ n K₁) ≥ n + m √n + m - ε` infinitely often. -/
theorem ramsey_I_lower (m : ℕ) (hm : 2 ≤ m) (F : SimpleGraph (Fin m)) (σ : Fin m → Fin m)
    (hσ : ∀ i, σ (σ i) = i) (hF : ∀ i, ¬ F.Adj i (σ i)) : ∀ ε > 0, ∀ n0 : ℕ, ∃ n ≥ n0,
    (n : ℝ) + m * √n + m - ε ≤ graphRamsey (cycleGraph 4) (joinEmpty F n) := by
  intro ε hε n0
  obtain ⟨n1, h1⟩ := forces_I_large m (by omega) F σ hσ hF 1 one_pos
  obtain ⟨n, hn, hR⟩ := ramsey_C4_Kmn_lower m hm ε hε (max n0 n1)
  refine ⟨n, le_trans (le_max_left _ _) hn, le_trans hR ?_⟩
  have hne : {N | Forces (cycleGraph 4) (joinEmpty F n) N}.Nonempty :=
    ⟨_, h1 n (le_trans (le_max_right _ _) hn)⟩
  have hmem := Nat.sInf_mem hne
  have hK : Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n))
      (sInf {N | Forces (cycleGraph 4) (joinEmpty F n) N}) := by
    intro G
    rcases hmem G with h | h
    · exact Or.inl h
    · exact Or.inr ((completeBipartite_isContained_joinEmpty m n F).trans h)
  have : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) ≤
      graphRamsey (cycleGraph 4) (joinEmpty F n) := by
    rw [graphRamsey_def, graphRamsey_def]
    exact Nat.sInf_le hK
  exact_mod_cast this

/-- **Books**: `R(C₄, B_n^{(m)}) ≤ n + m √n + 2m + ε` for large `n`. -/
theorem ramsey_books_upper (m : ℕ) (hm : 1 ≤ m) : ∀ ε > 0, ∃ n0 : ℕ, ∀ n ≥ n0,
    (graphRamsey (cycleGraph 4) (joinEmpty (⊤ : SimpleGraph (Fin m)) n) : ℝ) ≤
      n + m * √n + 2 * m + ε := by
  intro ε hε
  obtain ⟨n0, h⟩ := ramsey_I_upper m hm ⊤ id (fun i => rfl) (fun i => (⊤ : SimpleGraph (Fin m)).irrefl) ε hε
  refine ⟨n0, fun n hn => ?_⟩
  have := h n hn
  have e : (univ.filter (fun i : Fin m => id i = i)).card = m := by simp
  rw [e] at this
  linarith
