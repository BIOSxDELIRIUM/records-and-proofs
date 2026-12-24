import RamseyC4K3_JoinExtend
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Theorem H: `R(C₄, F ∨ n K₁) = q² + q + 2`

Let `m ≥ 2`, `q ≥ 1000 m⁴` and `n = q² - (m-1) q + (m-1)(m-2)/2 + 1`.  If the complement of `F` (a graph
on `m` vertices) has a perfect matching (`m` even), or a triangle and a perfect matching of the other
`m - 3` vertices (`m` odd), then every graph on `q² + q + 2` vertices contains a `C₄` or has
`F ∨ n K₁ = joinEmpty F n` in its complement.  For prime powers `q` this is the exact Ramsey number:
it equals `R(C₄, K_{m,n})`, so it does not depend on `F`.
-/

open SimpleGraph Kh

/-- no `C₄` in `G` as a `C4Free` relation -/
lemma c4Free_of_not {N : ℕ} (G : SimpleGraph (Fin N)) (h1 : ¬ cycleGraph 4 ⊑ G) :
    LocalCount.C4Free G.Adj := by
  rw [contains_C4_iff] at h1
  refine ⟨fun x y h => h.symm, fun x => G.irrefl, ?_⟩
  intro a b c d hac hbd hab hbc hcd hda
  exact h1 ⟨a, b, c, d, hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne, hab, hbc, hcd, hda⟩

/-- `K_{m,n} ⊑ F ∨ n K₁` -/
lemma completeBipartite_isContained_joinEmpty (m n : ℕ) (F : SimpleGraph (Fin m)) :
    completeBipartiteGraph (Fin m) (Fin n) ⊑ joinEmpty F n :=
  ⟨⟨⟨id, fun {_ _} h => completeBipartite_le_joinEmpty m n F h⟩, Function.injective_id⟩⟩

/-- the lower bound of Harborth and Mengersen, for `F ∨ n K₁` -/
theorem not_forces_joinEmpty (m q n : ℕ) (hm : 1 ≤ m) (hpp : IsPrimePow q)
    (hn : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1) (F : SimpleGraph (Fin m)) :
    ¬ Forces (cycleGraph 4) (joinEmpty F n) (q ^ 2 + q + 1) := by
  intro hf
  refine not_forces_C4_Kmn q m n hpp ?_ ?_
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel] at hn
    have e1 : (p + 1).choose 2 = p + p.choose 2 := by
      rw [Nat.choose_succ_succ' p 1, Nat.choose_one_right]
    have e2 : (p + 1) * (q + 1) = p * q + p + q + 1 := by ring
    rw [e1, e2]
    omega
  · intro G
    rcases hf G with h | h
    · exact Or.inl h
    · exact Or.inr ((completeBipartite_isContained_joinEmpty m n F).trans h)

/-- **Theorem H, upper bound, `m` even.** -/
theorem forces_H_even (m q n : ℕ) (hm : 2 ≤ m) (hev : Even m) (hq : 1000 * m ^ 4 ≤ q)
    (hn : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1) (F : SimpleGraph (Fin m))
    (hF : ∃ M : Fᶜ.Subgraph, M.IsPerfectMatching) :
    Forces (cycleGraph 4) (joinEmpty F n) (q ^ 2 + q + 2) := by
  classical
  obtain ⟨M, hM⟩ := hF
  have hM' : M.IsMatching ∧ M.IsSpanning := hM
  have hex : ∀ v, ∃ w, M.Adj v w ∧ ∀ y, M.Adj v y → y = w := fun v => hM'.1 (hM'.2 v)
  choose σ hσ1 hσ2 using hex
  have hσ : ∀ i, σ (σ i) = i ∧ σ i ≠ i ∧ ¬ F.Adj i (σ i) := by
    intro i
    have h1 := M.adj_sub (hσ1 i)
    rw [compl_adj] at h1
    exact ⟨(hσ2 (σ i) i (M.adj_symm (hσ1 i))).symm, Ne.symm h1.1, h1.2⟩
  intro G
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hC := c4Free_of_not G h1
  obtain ⟨g, hg, hgood, hgF⟩ := exists_lab_even hC (Fintype.card_fin _) hm hq hev F σ hσ
  exact h2 (joinEmpty_of_good G F rfl (by omega) (Fintype.card_fin m) hn g hg hgood
    (fun i j hij hadj => hgF i j hadj hij))

/-- **Theorem H, `m` even.** -/
theorem graphRamsey_H_even (m q n : ℕ) (hm : 2 ≤ m) (hev : Even m) (hpp : IsPrimePow q)
    (hq : 1000 * m ^ 4 ≤ q) (hn : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1)
    (F : SimpleGraph (Fin m)) (hF : ∃ M : Fᶜ.Subgraph, M.IsPerfectMatching) :
    graphRamsey (cycleGraph 4) (joinEmpty F n) = q ^ 2 + q + 2 :=
  graphRamsey_eq_succ (forces_H_even m q n hm hev hq hn F hF)
    (not_forces_joinEmpty m q n (by omega) hpp hn F)

/-- **Theorem H, upper bound, `m` odd.** -/
theorem forces_H_odd (m q n : ℕ) (hm : 2 ≤ m) (hodd : Odd m) (hq : 1000 * m ^ 4 ≤ q)
    (hn : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1) (F : SimpleGraph (Fin m))
    (hF : ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ F.Adj a b ∧ ¬ F.Adj a c ∧ ¬ F.Adj b c ∧
      ∃ M : Fᶜ.Subgraph, M.IsMatching ∧ M.verts = ({a, b, c} : Set (Fin m))ᶜ) :
    Forces (cycleGraph 4) (joinEmpty F n) (q ^ 2 + q + 2) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hFab, hFac, hFbc, M, hM, hMv⟩ := hF
  have hv : ∀ i, i ∈ M.verts ↔ (i ≠ a ∧ i ≠ b ∧ i ≠ c) := by
    intro i
    rw [hMv]
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have hex : ∀ v, ∃ w, v ∈ M.verts → (M.Adj v w ∧ ∀ y, M.Adj v y → y = w) := by
    intro v
    by_cases h : v ∈ M.verts
    · obtain ⟨w, hw1, hw2⟩ := hM h
      exact ⟨w, fun _ => ⟨hw1, hw2⟩⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose σ hσ0 using hex
  have hσ : ∀ i, i ≠ a → i ≠ b → i ≠ c → σ (σ i) = i ∧ σ i ≠ i ∧ ¬ F.Adj i (σ i) ∧
      σ i ≠ a ∧ σ i ≠ b ∧ σ i ≠ c := by
    intro i h1 h2 h3
    have hi : i ∈ M.verts := (hv i).mpr ⟨h1, h2, h3⟩
    obtain ⟨e1, e2⟩ := hσ0 i hi
    have hs : σ i ∈ M.verts := M.edge_vert (M.adj_symm e1)
    have g1 := M.adj_sub e1
    rw [compl_adj] at g1
    obtain ⟨k1, k2, k3⟩ := (hv (σ i)).mp hs
    exact ⟨((hσ0 (σ i) hs).2 i (M.adj_symm e1)).symm, Ne.symm g1.1, g1.2, k1, k2, k3⟩
  intro G
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hC := c4Free_of_not G h1
  obtain ⟨g, hg, hgood, hgF⟩ := exists_lab_odd hC (Fintype.card_fin _) hm hq hodd F a b c
    hab hac hbc hFab hFac hFbc σ hσ
  exact h2 (joinEmpty_of_good G F rfl (by omega) (Fintype.card_fin m) hn g hg hgood
    (fun i j hij hadj => hgF i j hadj hij))

/-- **Theorem H, `m` odd.** -/
theorem graphRamsey_H_odd (m q n : ℕ) (hm : 2 ≤ m) (hodd : Odd m) (hpp : IsPrimePow q)
    (hq : 1000 * m ^ 4 ≤ q) (hn : n + (m - 1) * q = q ^ 2 + (m - 1).choose 2 + 1)
    (F : SimpleGraph (Fin m))
    (hF : ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ¬ F.Adj a b ∧ ¬ F.Adj a c ∧ ¬ F.Adj b c ∧
      ∃ M : Fᶜ.Subgraph, M.IsMatching ∧ M.verts = ({a, b, c} : Set (Fin m))ᶜ) :
    graphRamsey (cycleGraph 4) (joinEmpty F n) = q ^ 2 + q + 2 :=
  graphRamsey_eq_succ (forces_H_odd m q n hm hodd hq hn F hF)
    (not_forces_joinEmpty m q n (by omega) hpp hn F)
