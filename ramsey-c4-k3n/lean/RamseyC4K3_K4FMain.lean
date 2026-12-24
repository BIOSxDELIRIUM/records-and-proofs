import RamseyC4K3_K4FLow
import RamseyC4K3_K4FHoffmanSingleton
import RamseyC4K3_K4FHighSum

/-!
# Theorem F: `R(C₄, K_{4,n}) ≤ n + 4p` for `s ≤ p - 1`, and `R(C₄, K_{4,27}) = 51`

Here `n = (p - 1)² + s` with `1 ≤ s ≤ 2p - 1`, so that `p = ⌈√n⌉`.  Harborth and Mengersen
(Australas. J. Combin. 13 (1996)) proved `R(C₄, K_{4,n}) ≤ n + 4p + 3` for all `n ≥ 4`.
-/

open SimpleGraph

/-- a graph without `C₄` whose complement has no `K_{4,n}` -/
theorem cov_of_graph {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (h1 : ¬ cycleGraph 4 ⊑ G) (h2 : ¬ completeBipartiteGraph (Fin 4) (Fin n) ⊑ Gᶜ) :
    K4F.Cov G.Adj N (N + 1 - n) := by
  refine ⟨⟨fun x y h => h.symm, fun x => G.irrefl, ?_⟩, by rw [Fintype.card_fin], ?_⟩
  · intro a b c d hac hbd hab hbc hcd hda
    rw [contains_C4_iff] at h1
    exact h1 ⟨a, b, c, d, hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne, hab, hbc, hcd, hda⟩
  · intro T hT
    by_contra hlt
    push Not at hlt
    rw [contains_Kmn_compl_iff] at h2
    have h3 := Finset.card_compl (T.biUnion (K4.cl G.Adj))
    rw [Fintype.card_fin] at h3
    obtain ⟨S, hS, hS'⟩ := Finset.exists_subset_card_eq
      (show n ≤ (T.biUnion (K4.cl G.Adj))ᶜ.card by omega)
    refine h2 ⟨T, S, hT, hS', fun t ht x hx => ?_⟩
    have h4 := Finset.mem_compl.mp (hS hx)
    have h5 : x ∉ K4.cl G.Adj t := fun h => h4 (Finset.mem_biUnion.mpr ⟨t, ht, h⟩)
    rw [K4.mem_cl] at h5
    push Not at h5
    exact h5

/-- **Theorem F (a).**  Let `p ≥ 5`, `1 ≤ s ≤ p - 1` and `n = (p - 1)² + s` (so `p = ⌈√n⌉`).
Then `R(C₄, K_{4,n}) ≤ n + 4p`. -/
theorem forces_C4_K4_low (n p s : ℕ) (hp : 5 ≤ p) (h1 : 1 ≤ s) (hs : s + 1 ≤ p)
    (hn : n = (p - 1) ^ 2 + s) :
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin n)) (n + 4 * p) := by
  classical
  intro G
  by_contra hcon
  rw [not_or] at hcon
  have C := cov_of_graph G hcon.1 hcon.2
  rw [show n + 4 * p + 1 - n = 4 * p + 1 by omega] at C
  have hN : n + 4 * p = (p + 1) ^ 2 + s := by
    subst hn
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  exact K4F.HA.false (q := p + 1) (s := s) ⟨⟨C.c4, C.card.trans hN, C.cov⟩, by omega, by omega, h1,
    by omega⟩

/-- **`R(C₄, K_{4,27}) = 51`.**  The upper bound is Theorem F (a) with `p = 6`, `s = 2`; the lower
bound is the Hoffman–Singleton graph. -/
theorem graphRamsey_C4_K4_27 :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin 27)) = 51 :=
  graphRamsey_eq_succ (forces_C4_K4_low 27 6 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) not_forces_C4_K4_27

/-- **Theorem F (b).**  Let `p ≥ 33`, `p ≤ s ≤ 2p - 1` and `n = (p - 1)² + s` (so `p = ⌈√n⌉` and
`n ≥ 1025`).  Then `R(C₄, K_{4,n}) ≤ n + 4p + 2`. -/
theorem forces_C4_K4_high (n p s : ℕ) (hp : 33 ≤ p) (h1 : p ≤ s) (hs : s + 1 ≤ 2 * p)
    (hn : n = (p - 1) ^ 2 + s) :
    Forces (cycleGraph 4) (completeBipartiteGraph (Fin 4) (Fin n)) (n + 4 * p + 2) := by
  classical
  intro G
  by_contra hcon
  rw [not_or] at hcon
  have C := cov_of_graph G hcon.1 hcon.2
  rw [show n + 4 * p + 2 + 1 - n = 4 * p + 3 by omega] at C
  have hN : n + 4 * p + 2 = (p + 1) ^ 2 + s + 2 := by
    subst hn
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  exact K4F.HB.false (q := p + 1) ⟨C, by omega, by omega, by omega, by omega⟩
