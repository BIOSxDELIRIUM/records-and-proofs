import RamseyC4K3_K4Upper
import RamseyC4K3_Graph

/-!
# `R(C₄, K_{4,n}) = q² + q + 2` for `n = q² - 3q + 4` and every prime power `q ≥ 4`

This answers a question of Harborth and Mengersen (Australas. J. Combin. 13 (1996), p. 127).
The lower bound (theirs) is the Erdős–Rényi polarity graph of `PG(2,q)`; it is proved here for all
`K_{m,n}`.  The upper bound holds for all integers `q ≥ 4`.
-/

open SimpleGraph Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### Two-colour Ramsey numbers of pairs of graphs -/

/-- every graph `G` on `N` vertices contains `H₁`, or its complement contains `H₂` -/
def Forces {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) (N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), H₁ ⊑ G ∨ H₂ ⊑ Gᶜ

theorem graphRamsey_def {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    graphRamsey H₁ H₂ = sInf {N | Forces H₁ H₂ N} := rfl

theorem Forces.mono {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {N N' : ℕ}
    (h : Forces H₁ H₂ N) (hN : N ≤ N') : Forces H₁ H₂ N' := by
  intro G
  let f : Fin N ↪ Fin N' := Fin.castLEEmb hN
  have e : (G.comap f)ᶜ = Gᶜ.comap f := by
    ext a b
    simp [compl_adj, f.injective.ne_iff]
  rcases h (G.comap f) with h | h
  · exact Or.inl (h.trans ⟨(SimpleGraph.Embedding.comap f G).toCopy⟩)
  · rw [e] at h
    exact Or.inr (h.trans ⟨(SimpleGraph.Embedding.comap f Gᶜ).toCopy⟩)

theorem graphRamsey_eq_succ {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {N : ℕ}
    (h1 : Forces H₁ H₂ (N + 1)) (h0 : ¬ Forces H₁ H₂ N) : graphRamsey H₁ H₂ = N + 1 := by
  rw [graphRamsey_def]
  apply le_antisymm
  · exact Nat.sInf_le h1
  · by_contra hlt
    have hmem : Forces H₁ H₂ (sInf {N | Forces H₁ H₂ N}) :=
      Nat.sInf_mem (s := {N | Forces H₁ H₂ N}) ⟨_, h1⟩
    exact h0 (hmem.mono (by omega))

/-- containing a `K_{m,n}` in the complement, with quantifiers -/
theorem contains_Kmn_compl_iff {N m n : ℕ} (G : SimpleGraph (Fin N)) :
    completeBipartiteGraph (Fin m) (Fin n) ⊑ Gᶜ ↔
    ∃ T S : Finset (Fin N), T.card = m ∧ S.card = n ∧ ∀ t ∈ T, ∀ x ∈ S, x ≠ t ∧ ¬ G.Adj t x := by
  rw [completeBipartiteGraph_isContained_iff]
  constructor
  · rintro ⟨T, S, hT, hS, h⟩
    rw [Fintype.card_fin] at hT hS
    refine ⟨T, S, hT, hS, fun t ht x hx => ?_⟩
    have := h (Finset.mem_coe.mpr ht) (Finset.mem_coe.mpr hx)
    rw [compl_adj] at this
    exact ⟨this.1.symm, this.2⟩
  · rintro ⟨T, S, hT, hS, h⟩
    refine ⟨T, S, by rw [Fintype.card_fin]; exact hT, by rw [Fintype.card_fin]; exact hS, ?_⟩
    intro t ht x hx
    have := h t (Finset.mem_coe.mp ht) x (Finset.mem_coe.mp hx)
    rw [compl_adj]
    exact ⟨this.1.symm, this.2⟩

/-! ### The lower bound of Harborth and Mengersen, for all `m` -/

/-- the union of `T` lines with `k` points each, any two of which share at most one point -/
theorem card_biUnion_lines {P : Type*} [DecidableEq P] (L : P → Finset P) (k : ℕ)
    (hL : ∀ x, (L x).card = k) (hLL : ∀ x y, x ≠ y → (L x ∩ L y).card ≤ 1) (T : Finset P) :
    T.card * k ≤ (T.biUnion L).card + T.card.choose 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
    have h1 := Finset.card_union_add_card_inter (L a) (s.biUnion L)
    have h2 : (L a ∩ s.biUnion L).card ≤ s.card * 1 := by
      rw [Finset.inter_biUnion]
      exact Finset.card_biUnion_le_card_mul _ _ _
        (fun x hx => hLL a x (fun h => ha (by rw [h]; exact hx)))
    have h3 := hL a
    have h4 : (s.card + 1).choose 2 = s.card + s.card.choose 2 := by
      rw [Nat.choose_succ_succ' s.card 1, Nat.choose_one_right]
    rw [h4, Nat.add_mul, Nat.one_mul]
    omega

/-- A symmetric relation `o` on `q² + q + 1` points such that every point is related to `q + 1` points
and two different points to at most one common point gives a graph without `C₄` and without `K_{m,n}`
in its complement, if `n > q² + q + 1 - m (q + 1) + m (m - 1) / 2`. -/
theorem not_forces_of_polarity {P : Type*} [Fintype P] (q m n : ℕ) (o : P → P → Prop)
    (hsymm : ∀ x y, o x y → o y x) (hP : Fintype.card P = q ^ 2 + q + 1)
    (hline : ∀ x, Nat.card {y : P // o x y} = q + 1)
    (hmeet : ∀ a b c d, o a c → o b c → o a d → o b d → a = b ∨ c = d)
    (hn : q ^ 2 + q + 1 + m.choose 2 < n + m * (q + 1)) :
    ¬ Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) (q ^ 2 + q + 1) := by
  classical
  intro h
  let e : Fin (q ^ 2 + q + 1) ≃ P := (Fintype.equivFinOfCardEq hP).symm
  let G : SimpleGraph (Fin (q ^ 2 + q + 1)) :=
    { Adj := fun i j => i ≠ j ∧ o (e i) (e j)
      symm := ⟨fun i j hij => ⟨hij.1.symm, hsymm _ _ hij.2⟩⟩
      loopless := ⟨fun i hi => hi.1 rfl⟩ }
  rcases h G with h | h
  · rw [contains_C4_iff] at h
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩ := h
    rcases hmeet (e a) (e c) (e b) (e d) h1.2 (hsymm _ _ h2.2) (hsymm _ _ h4.2) h3.2 with h | h
    · exact hac (e.injective h)
    · exact hbd (e.injective h)
  · rw [contains_Kmn_compl_iff] at h
    obtain ⟨T, S, hT, hS, hTS⟩ := h
    let L : Fin (q ^ 2 + q + 1) → Finset (Fin (q ^ 2 + q + 1)) :=
      fun x => Finset.univ.filter (fun y => o (e x) (e y))
    have hL : ∀ x, (L x).card = q + 1 := by
      intro x
      rw [← hline (e x), Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
      · intro y hy
        simpa [L] using hy
      · intro y _ z _ hyz
        exact e.injective hyz
      · intro y hy
        refine ⟨e.symm y, ?_, by simp⟩
        simpa [L] using hy
    have hLL : ∀ x y, x ≠ y → (L x ∩ L y).card ≤ 1 := by
      intro x y hxy
      rw [Finset.card_le_one]
      intro u hu v hv
      simp only [L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rcases hmeet _ _ _ _ hu.1 hu.2 hv.1 hv.2 with h | h
      · exact absurd (e.injective h) hxy
      · exact e.injective h
    have h1 := card_biUnion_lines L (q + 1) hL hLL T
    have h2 : Disjoint S (T.biUnion L) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx'
      obtain ⟨a1, a2⟩ := hTS t ht x hx
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hxt
      exact a2 ⟨a1.symm, hxt⟩
    have h3 := Finset.card_le_univ (S ∪ T.biUnion L)
    rw [Finset.card_union_of_disjoint h2, hS, Fintype.card_fin] at h3
    rw [hT] at h1
    omega

/-- **Lower bound** (Harborth and Mengersen 1996, (19) and (21)): for a prime power `q` and
`n + m (q + 1) > q² + q + 1 + m (m - 1) / 2` there is a graph on `q² + q + 1` vertices without `C₄`
and without `K_{m,n}` in its complement. -/
theorem not_forces_C4_Kmn (q m n : ℕ) (hq : IsPrimePow q)
    (hn : q ^ 2 + q + 1 + m.choose 2 < n + m * (q + 1)) :
    ¬ Forces (cycleGraph 4) (completeBipartiteGraph (Fin m) (Fin n)) (q ^ 2 + q + 1) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have hK : Nat.card (GaloisField p k) = p ^ k := GaloisField.card p k hk.ne'
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  let _ : Fintype (ℙ (GaloisField p k) (Fin 3 → GaloisField p k)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hK
  refine not_forces_of_polarity (P := ℙ (GaloisField p k) (Fin 3 → GaloisField p k)) (p ^ k) m n
    orthogonal (fun x y h => orthogonal_comm.mp h) ?_ ?_ ?_ hn
  · rw [← Nat.card_eq_fintype_card, Polarity.card_plane, hK]
  · intro x
    rw [Polarity.card_orthogonal, hK]
  · intro a b c d h1 h2 h3 h4
    exact Configuration.ofField.eq_or_eq_of_orthogonal h1 h2 h3 h4

/-! ### The upper bound for `m = 4` -/

/-- **Upper bound.**  For every integer `q ≥ 4`, every graph on `q² + q + 2` vertices contains a `C₄`
or has a `K_{4,q²-3q+4}` in its complement. -/
theorem forces_C4_K4 (q : ℕ) (hq : 4 ≤ q) :
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin (q ^ 2 - 3 * q + 4)))
      (q ^ 2 + q + 2) := by
  classical
  intro G
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rw [contains_C4_iff] at h1
  rw [contains_Kmn_compl_iff] at h2
  have hqq : 3 * q ≤ q ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have good : K4.Good4 G.Adj q := by
    refine ⟨⟨fun x y h => h.symm, fun x => G.irrefl, ?_⟩, by rw [Fintype.card_fin], ?_⟩
    · intro a b c d hac hbd hab hbc hcd hda
      exact h1 ⟨a, b, c, d, hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne, hab, hbc, hcd, hda⟩
    · intro T hT
      by_contra hlt
      have h3 := Finset.card_compl (T.biUnion (K4.cl G.Adj))
      rw [Fintype.card_fin] at h3
      obtain ⟨S, hS, hS'⟩ := Finset.exists_subset_card_eq
        (show q ^ 2 - 3 * q + 4 ≤ (T.biUnion (K4.cl G.Adj))ᶜ.card by omega)
      refine h2 ⟨T, S, hT, hS', fun t ht x hx => ?_⟩
      have h4 := Finset.mem_compl.mp (hS hx)
      have h5 : x ∉ K4.cl G.Adj t := fun h => h4 (Finset.mem_biUnion.mpr ⟨t, ht, h⟩)
      rw [K4.mem_cl] at h5
      push Not at h5
      exact h5
  exact good.false_of_ge_four hq

/-- **Main theorem.**  `R(C₄, K_{4,q²-3q+4}) = q² + q + 2` for every prime power `q ≥ 4`. -/
theorem graphRamsey_C4_K4 (q : ℕ) (hq : IsPrimePow q) (h4 : 4 ≤ q) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin (q ^ 2 - 3 * q + 4))) =
      q ^ 2 + q + 2 := by
  refine graphRamsey_eq_succ (forces_C4_K4 q h4) (not_forces_C4_Kmn q 4 _ hq ?_)
  have hqq : 3 * q ≤ q ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have : Nat.choose 4 2 = 6 := by decide
  omega

/-- **The question of Harborth and Mengersen.**  Let `p ≥ 3`, let `p + 1` be a prime power and let
`n = (p - 1)² + (p + 1)`, so that `p = ⌈√n⌉` and `s = n - (p - 1)² = p + 1`.  Then equality holds in
their bound (19): `R(C₄, K_{4,n}) = n + 4p + 2`. -/
theorem harborth_mengersen_equality (p : ℕ) (hp : 3 ≤ p) (hq : IsPrimePow (p + 1)) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin ((p - 1) ^ 2 + (p + 1)))) =
      (p - 1) ^ 2 + (p + 1) + 4 * p + 2 := by
  have h := graphRamsey_C4_K4 (p + 1) hq (by omega)
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have e1 : (r + 1 + 1) ^ 2 = r ^ 2 + 4 * r + 4 := by ring
  have e2 : (r + 1 + 1) ^ 2 - 3 * (r + 1 + 1) + 4 = r ^ 2 + (r + 1 + 1) := by omega
  rw [e2] at h
  rw [Nat.add_sub_cancel, h]
  omega

/-! ### The first values -/

/-- `R(C₄, K_{4,8}) = 22`. -/
theorem graphRamsey_C4_K4_8 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin 8)) = 22 :=
  graphRamsey_C4_K4 4 (Nat.prime_two.isPrimePow.pow (k := 2) two_ne_zero) (by decide)

/-- `R(C₄, K_{4,14}) = 32`. -/
theorem graphRamsey_C4_K4_14 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin 14)) = 32 :=
  graphRamsey_C4_K4 5 (Nat.Prime.isPrimePow (by norm_num)) (by decide)

/-- `R(C₄, K_{4,32}) = 58`. -/
theorem graphRamsey_C4_K4_32 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin 32)) = 58 :=
  graphRamsey_C4_K4 7 (Nat.Prime.isPrimePow (by norm_num)) (by decide)

/-- `R(C₄, K_{4,44}) = 74`. -/
theorem graphRamsey_C4_K4_44 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin 44)) = 74 :=
  graphRamsey_C4_K4 8 (Nat.prime_two.isPrimePow.pow (k := 3) three_ne_zero) (by decide)

/-- `R(C₄, K_{4,58}) = 92`. -/
theorem graphRamsey_C4_K4_58 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin 58)) = 92 :=
  graphRamsey_C4_K4 9 (Nat.prime_three.isPrimePow.pow (k := 2) two_ne_zero) (by decide)
