import RamseyC4K3_JoinSub

/-!
# Theorem I, part 3: labelled choice in general position

The labels `Fin m` carry an involution `σ`.  Fixed points of `σ` get light vertices, the pairs
`{i, σ i}` get light adjacent pairs, all in general position and away from a set `A0`.  Inside the
chosen set only `g i` and `g (σ i)` can be adjacent.
-/

open Finset LocalCount K4 Km

set_option linter.unusedSectionVars false

namespace KI

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- a labelled flat set: injective on `D`, away from `A0`, edges only between `i` and `σ i` -/
structure St (adj : V → V → Prop) {m : ℕ} (σ : Fin m → Fin m) (A0 : Finset V)
    (D : Finset (Fin m)) (g : Fin m → V) : Prop where
  inj : Set.InjOn g D
  mem : ∀ i ∈ D, g i ∉ A0
  edge : ∀ i ∈ D, ∀ j ∈ D, adj (g i) (g j) → j = σ i

lemma not_adj_of_notMem_badV {S : Finset V} {a t : V} (ha : a ∉ KG.badV adj S) (ht : t ∈ S) :
    ¬ adj t a ∧ a ≠ t := by
  have h : a ∉ cov adj S := fun h => ha (KG.cov_sub_badV S h)
  have h2 : a ∉ cl adj t := fun h' => h (mem_biUnion.mpr ⟨t, ht, h'⟩)
  rw [mem_cl] at h2
  push Not at h2
  exact ⟨h2.2, h2.1⟩

/-- adding a vertex for a fixed point of `σ` -/
lemma St.add_v (H : C4Free adj) {Dd Z : ℕ} (hd : ∀ v, (nb adj v).card ≤ Dd)
    (hz : ∀ v, (nc adj v).card ≤ Z) {m : ℕ} {σ : Fin m → Fin m} {A0 : Finset V}
    {D : Finset (Fin m)} {g : Fin m → V} (hS : St adj σ A0 D g) {i : Fin m} (hi : i ∉ D)
    (A : Finset V) (hA : 2 * (D.card * (Dd + 1 + Z + D.card * Dd)) + A0.card < A.card) :
    ∃ g' : Fin m → V, St adj σ A0 (insert i D) g' ∧ g' i ∈ A ∧
      (cov adj ((insert i D).image g')).card + D.card ≤
        (cov adj (D.image g)).card + (cov adj {g' i}).card := by
  have hSc : (D.image g).card = D.card := card_image_of_injOn hS.inj
  have c1 := KG.card_badV H hd hz (D.image g)
  rw [hSc] at c1
  have c2 : A.card ≤ (A \ (KG.badV adj (D.image g) ∪ A0)).card + (KG.badV adj (D.image g) ∪ A0).card := by
    have := card_sdiff_add_card_inter A (KG.badV adj (D.image g) ∪ A0)
    have := card_le_card (inter_subset_right (s₁ := A) (s₂ := KG.badV adj (D.image g) ∪ A0))
    omega
  have c3 := card_union_le (KG.badV adj (D.image g)) A0
  obtain ⟨a, haA, -, hcov⟩ := KG.add_vertex H hd hz (D.image g) (A \ (KG.badV adj (D.image g) ∪ A0))
    (by rw [hSc]; omega)
  obtain ⟨haA1, haA2⟩ := mem_sdiff.mp haA
  rw [mem_union, not_or] at haA2
  obtain ⟨hab, ha0⟩ := haA2
  let g' : Fin m → V := fun k => if k = i then a else g k
  have g'i : g' i = a := if_pos rfl
  have g'D : ∀ k ∈ D, g' k = g k := fun k hk => by
    have : k ≠ i := fun h => hi (h ▸ hk)
    show (if k = i then a else g k) = g k
    rw [if_neg this]
  have himD : D.image g' = D.image g := by
    ext t
    simp only [mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, (g'D k hk).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, g'D k hk⟩
  have himg : (insert i D).image g' = D.image g ∪ {a} := by
    rw [image_insert, g'i, himD]
    ext t
    simp only [mem_insert, mem_union, mem_singleton]
    tauto
  have haS : a ∉ D.image g := fun h => (not_adj_of_notMem_badV hab h).2 rfl
  have val : ∀ k ∈ insert i D, (k = i ∧ g' k = a) ∨ (k ∈ D ∧ g' k = g k) := by
    intro k hk
    rcases mem_insert.mp hk with h | h
    · exact Or.inl ⟨h, h ▸ g'i⟩
    · exact Or.inr ⟨h, g'D k h⟩
  refine ⟨g', ⟨?_, ?_, ?_⟩, by rw [g'i]; exact haA1, ?_⟩
  · apply injOn_of_card_image_eq
    rw [himg, card_union_of_disjoint (disjoint_singleton_right.mpr haS), card_singleton, hSc,
      card_insert_of_notMem hi]
  · intro k hk
    rcases val k hk with ⟨-, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact ha0
    · rw [h2]; exact hS.mem k h1
  · intro k hk l hl hadj
    rcases val k hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;>
      rcases val l hl with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ <;> rw [hk2, hl2] at hadj
    · exact absurd hadj (H.irr a)
    · exact absurd (H.symm _ _ hadj) (not_adj_of_notMem_badV hab (mem_image_of_mem g hl1)).1
    · exact absurd hadj (not_adj_of_notMem_badV hab (mem_image_of_mem g hk1)).1
    · exact hS.edge k hk1 l hl1 hadj
  · rw [himg, g'i]
    rw [hSc] at hcov
    exact hcov

/-- adding an adjacent pair for a pair `{i, σ i}` -/
lemma St.add_d (H : C4Free adj) {Dd Z : ℕ} (hd : ∀ v, (nb adj v).card ≤ Dd)
    (hz : ∀ v, (nc adj v).card ≤ Z) {m : ℕ} {σ : Fin m → Fin m} {A0 : Finset V}
    {D : Finset (Fin m)} {g : Fin m → V} (hS : St adj σ A0 D g) {i : Fin m} (hi : i ∉ D)
    (hi' : σ i ∉ D) (hne : σ i ≠ i) (hσσ : σ (σ i) = i) (L : Finset (V × V)) (hL : L ⊆ darts adj)
    (hc : 2 * (D.card * (Dd + 1 + Z + D.card * Dd)) * Dd + D.card * (Dd + 1) * Dd +
      2 * ((D.card * (Dd + 1 + Z + D.card * Dd) + A0.card) * Dd) < L.card) :
    ∃ g' : Fin m → V, St adj σ A0 (insert i (insert (σ i) D)) g' ∧ (g' i, g' (σ i)) ∈ L ∧
      (cov adj ((insert i (insert (σ i) D)).image g')).card + 2 * D.card ≤
        (cov adj (D.image g)).card + (cov adj {g' i, g' (σ i)}).card := by
  have hSc : (D.image g).card = D.card := card_image_of_injOn hS.inj
  have c1 := KG.card_badV H hd hz (D.image g)
  rw [hSc] at c1
  set X := KG.badV adj (D.image g) ∪ A0 with hX
  have cX : X.card ≤ D.card * (Dd + 1 + Z + D.card * Dd) + A0.card := by
    have h := card_union_le (KG.badV adj (D.image g)) A0
    rw [← hX] at h
    omega
  set L' := L.filter (fun p => p.1 ∉ X ∧ p.2 ∉ X) with hL'
  set B₁ : Finset (V × V) := X.biUnion (fun x => (nb adj x).image (fun y => (x, y))) with hB₁
  set B₂ : Finset (V × V) := X.biUnion (fun y => (nb adj y).image (fun x => (x, y))) with hB₂
  have cLL : L.card ≤ L'.card + 2 * (X.card * Dd) := by
    have h1 : L ⊆ L' ∪ (B₁ ∪ B₂) := by
      intro p hp
      by_cases h : p.1 ∉ X ∧ p.2 ∉ X
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
      · apply mem_union_right
        have hpd := mem_darts.mp (hL hp)
        rw [not_and_or] at h
        push Not at h
        rcases h with h | h
        · exact mem_union_left _ (mem_biUnion.mpr ⟨p.1, h, mem_image.mpr ⟨p.2, mem_nb.mpr hpd, rfl⟩⟩)
        · exact mem_union_right _
            (mem_biUnion.mpr ⟨p.2, h, mem_image.mpr ⟨p.1, mem_nb.mpr (H.symm _ _ hpd), rfl⟩⟩)
    have h2 := card_le_card h1
    have h3 := card_union_le L' (B₁ ∪ B₂)
    have h4 := card_union_le B₁ B₂
    have h5 : B₁.card ≤ X.card * Dd :=
      card_biUnion_le_card_mul _ _ _ (fun x _ => card_image_le.trans (hd x))
    have h6 : B₂.card ≤ X.card * Dd :=
      card_biUnion_le_card_mul _ _ _ (fun x _ => card_image_le.trans (hd x))
    omega
  have cXD : X.card * Dd ≤ (D.card * (Dd + 1 + Z + D.card * Dd) + A0.card) * Dd :=
    Nat.mul_le_mul_right _ cX
  obtain ⟨p, hpL', -, hpcov⟩ := KG.add_dart H hd hz (D.image g) L'
    (fun p hp => hL (mem_filter.mp hp).1) (by rw [hSc]; omega)
  obtain ⟨hpL, hp1, hp2⟩ := mem_filter.mp hpL'
  rw [hX, mem_union, not_or] at hp1 hp2
  have hxy : adj p.1 p.2 := mem_darts.mp (hL hpL)
  let g' : Fin m → V := fun k => if k = i then p.1 else if k = σ i then p.2 else g k
  have g'i : g' i = p.1 := if_pos rfl
  have g'σ : g' (σ i) = p.2 := by
    show (if σ i = i then p.1 else if σ i = σ i then p.2 else g (σ i)) = p.2
    rw [if_neg hne, if_pos rfl]
  have g'D : ∀ k ∈ D, g' k = g k := fun k hk => by
    have h1 : k ≠ i := fun h => hi (h ▸ hk)
    have h2 : k ≠ σ i := fun h => hi' (h ▸ hk)
    show (if k = i then p.1 else if k = σ i then p.2 else g k) = g k
    rw [if_neg h1, if_neg h2]
  have himD : D.image g' = D.image g := by
    ext t
    simp only [mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, (g'D k hk).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, g'D k hk⟩
  have himg : (insert i (insert (σ i) D)).image g' = D.image g ∪ {p.1, p.2} := by
    rw [image_insert, image_insert, g'i, g'σ, himD]
    ext t
    simp only [mem_insert, mem_union, mem_singleton]
    tauto
  have hx1 : ∀ t ∈ D.image g, ¬ adj t p.1 ∧ p.1 ≠ t := fun t ht => not_adj_of_notMem_badV hp1.1 ht
  have hy1 : ∀ t ∈ D.image g, ¬ adj t p.2 ∧ p.2 ≠ t := fun t ht => not_adj_of_notMem_badV hp2.1 ht
  have hxS : p.1 ∉ D.image g := fun h => (hx1 _ h).2 rfl
  have hyS : p.2 ∉ D.image g := fun h => (hy1 _ h).2 rfl
  have hne' : p.1 ≠ p.2 := H.ne_of_adj hxy
  have hiS : i ∉ insert (σ i) D := by
    rw [mem_insert, not_or]
    exact ⟨Ne.symm hne, hi⟩
  have val : ∀ k ∈ insert i (insert (σ i) D),
      (k = i ∧ g' k = p.1) ∨ (k = σ i ∧ g' k = p.2) ∨ (k ∈ D ∧ g' k = g k) := by
    intro k hk
    rcases mem_insert.mp hk with h | h
    · exact Or.inl ⟨h, h ▸ g'i⟩
    rcases mem_insert.mp h with h' | h'
    · exact Or.inr (Or.inl ⟨h', h' ▸ g'σ⟩)
    · exact Or.inr (Or.inr ⟨h', g'D k h'⟩)
  refine ⟨g', ⟨?_, ?_, ?_⟩, by rw [g'i, g'σ]; exact hpL, ?_⟩
  · apply injOn_of_card_image_eq
    have hd2 : Disjoint (D.image g) {p.1, p.2} := by
      rw [disjoint_insert_right, disjoint_singleton_right]
      exact ⟨hxS, hyS⟩
    rw [himg, card_union_of_disjoint hd2, card_pair hne', hSc, card_insert_of_notMem hiS,
      card_insert_of_notMem hi']
  · intro k hk
    rcases val k hk with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact hp1.2
    · rw [h2]; exact hp2.2
    · rw [h2]; exact hS.mem k h1
  · intro k hk l hl hadj
    rcases val k hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;>
      rcases val l hl with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ <;>
      rw [hk2, hl2] at hadj
    · exact absurd hadj (H.irr _)
    · rw [hk1, hl1]
    · exact absurd (H.symm _ _ hadj) (hx1 _ (mem_image_of_mem g hl1)).1
    · rw [hk1, hl1, hσσ]
    · exact absurd hadj (H.irr _)
    · exact absurd (H.symm _ _ hadj) (hy1 _ (mem_image_of_mem g hl1)).1
    · exact absurd hadj (hx1 _ (mem_image_of_mem g hk1)).1
    · exact absurd hadj (hy1 _ (mem_image_of_mem g hk1)).1
    · exact hS.edge k hk1 l hl1 hadj
  · rw [himg, g'i, g'σ]
    rw [hSc] at hpcov
    exact hpcov

lemma badV_bound_mono {Dd Z k m : ℕ} (hk : k ≤ m) :
    k * (Dd + 1 + Z + k * Dd) ≤ m * (Dd + 1 + Z + m * Dd) :=
  Nat.mul_le_mul hk (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)

/-- phase 1: light vertices for the fixed points -/
lemma phase1 (H : C4Free adj) {Dd Z : ℕ} (hd : ∀ v, (nb adj v).card ≤ Dd)
    (hz : ∀ v, (nc adj v).card ≤ Z) {m : ℕ} (σ : Fin m → Fin m) (A0 : Finset V)
    (P : Finset (Fin m)) (A : Finset V) {w1 : ℝ} (hw1 : ∀ a ∈ A, ((cov adj {a}).card : ℝ) ≤ w1)
    (hA : 2 * (m * (Dd + 1 + Z + m * Dd)) + A0.card < A.card) (g0 : Fin m → V) :
    ∀ k ≤ P.card, ∃ D ⊆ P, D.card = k ∧ ∃ g, St adj σ A0 D g ∧
      ((cov adj (D.image g)).card : ℝ) ≤ k * w1 - k * (k - 1) / 2 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, empty_subset _, card_empty, g0, ⟨fun a ha => absurd ha (notMem_empty a),
      fun i hi => absurd hi (notMem_empty i), fun i hi => absurd hi (notMem_empty i)⟩, ?_⟩
    simp [cov]
  | succ k ih =>
    intro hk
    obtain ⟨D, hDP, hDc, g, hS, hcov⟩ := ih (by omega)
    obtain ⟨i, hiP, hiD⟩ : ∃ i ∈ P, i ∉ D := by
      by_contra hcon
      push Not at hcon
      have := card_le_card hcon
      omega
    have hPm : P.card ≤ m := by
      have := card_le_univ P
      rwa [Fintype.card_fin] at this
    have hDm : D.card ≤ m := by omega
    obtain ⟨g', hS', hg'A, hc⟩ := hS.add_v H hd hz hiD A
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (badV_bound_mono hDm)) _) hA)
    refine ⟨insert i D, insert_subset hiP hDP, by rw [card_insert_of_notMem hiD, hDc], g', hS', ?_⟩
    have e : ((cov adj ((insert i D).image g')).card : ℝ) + D.card ≤
        (cov adj (D.image g)).card + (cov adj {g' i}).card := by exact_mod_cast hc
    have e2 := hw1 _ hg'A
    rw [hDc] at e
    push_cast
    nlinarith

/-- phase 2: light adjacent pairs for the pairs of `σ` -/
lemma phase2 (H : C4Free adj) {Dd Z : ℕ} (hd : ∀ v, (nb adj v).card ≤ Dd)
    (hz : ∀ v, (nc adj v).card ≤ Z) {m : ℕ} (σ : Fin m → Fin m) (hσ : ∀ i, σ (σ i) = i)
    (A0 : Finset V) (P : Finset (Fin m)) (hP : ∀ i, σ i = i ↔ i ∈ P) (L : Finset (V × V))
    (hL : L ⊆ darts adj) {w2 c1 : ℝ} (hw2 : ∀ p ∈ L, ((cov adj {p.1, p.2}).card : ℝ) ≤ w2)
    (hc : 2 * (m * (Dd + 1 + Z + m * Dd)) * Dd + m * (Dd + 1) * Dd +
      2 * ((m * (Dd + 1 + Z + m * Dd) + A0.card) * Dd) < L.card)
    {g1 : Fin m → V} (h1 : St adj σ A0 P g1) (hc1 : ((cov adj (P.image g1)).card : ℝ) ≤ c1) :
    ∀ j, P.card + 2 * j ≤ m → ∃ D g, P ⊆ D ∧ D.card = P.card + 2 * j ∧ (∀ i, i ∉ D → σ i ∉ D) ∧
      St adj σ A0 D g ∧
      ((cov adj (D.image g)).card : ℝ) ≤ c1 + j * w2 - 2 * j * P.card - 2 * j * (j - 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨P, g1, subset_rfl, by ring, fun i hi => ?_, h1, by simpa using hc1⟩
    intro h
    have h2 : σ (σ i) = σ i := (hP (σ i)).mpr h
    rw [hσ] at h2
    exact hi ((hP i).mp h2.symm)
  | succ j ih =>
    intro hj
    obtain ⟨D, g, hPD, hDc, hDσ, hS, hcov⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i, i ∉ D := by
      by_contra hcon
      push Not at hcon
      have h1 : D = univ := eq_univ_iff_forall.mpr hcon
      have h2 := card_univ (α := Fin m)
      rw [← h1, Fintype.card_fin] at h2
      omega
    have hiP : i ∉ P := fun h => hi (hPD h)
    have hne : σ i ≠ i := fun h => hiP ((hP i).mp h)
    have hσi : σ i ∉ D := hDσ i hi
    have hDm : D.card ≤ m := by omega
    obtain ⟨g', hS', hgL, hc'⟩ := hS.add_d H hd hz hi hσi hne (hσ i) L hL (by
      have a1 := badV_bound_mono (Dd := Dd) (Z := Z) hDm
      have a2 : D.card * (Dd + 1) * Dd ≤ m * (Dd + 1) * Dd :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hDm)
      have a3 := Nat.mul_le_mul_right Dd (Nat.mul_le_mul_left 2 a1)
      have a4 := Nat.mul_le_mul_right Dd (Nat.add_le_add_right a1 A0.card)
      omega)
    have hiS : i ∉ insert (σ i) D := by
      rw [mem_insert, not_or]
      exact ⟨Ne.symm hne, hi⟩
    refine ⟨insert i (insert (σ i) D), g', hPD.trans ((subset_insert _ _).trans (subset_insert _ _)),
      by rw [card_insert_of_notMem hiS, card_insert_of_notMem hσi, hDc]; ring, ?_, hS', ?_⟩
    · intro k hk
      simp only [mem_insert, not_or] at hk ⊢
      obtain ⟨k1, k2, k3⟩ := hk
      refine ⟨fun h => k2 ?_, fun h => k1 ?_, hDσ k k3⟩
      · rw [← hσ k, h]
      · rw [← hσ k, h, hσ]
    · have e : ((cov adj ((insert i (insert (σ i) D)).image g')).card : ℝ) + 2 * D.card ≤
          (cov adj (D.image g)).card + (cov adj {g' i, g' (σ i)}).card := by exact_mod_cast hc'
      have e2 := hw2 _ hgL
      simp only at e2
      rw [hDc] at e
      push_cast at e ⊢
      nlinarith

end KI
