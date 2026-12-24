import RamseyC4K3_JoinPosition

/-!
# Theorem I, part 4: the statement (S')

For an involution `σ` of `Fin m` with `a` fixed points and every `η > 0`: every graph without `C₄` on
`N` vertices, `N` large, has `m` distinct vertices `g i` such that only `g i` and `g (σ i)` can be
adjacent and their closed neighbourhoods cover at most `m √N - m²/2 + m + a + m η` vertices.
-/

open Finset LocalCount K4 Km

set_option linter.unusedSectionVars false

namespace KI

/-- the cover bound of the labelled choice -/
lemma num_cover {m a j : ℕ} (h : a + 2 * j = m) {x η : ℝ} (hη : 0 ≤ η) :
    (a : ℝ) * (x + 3 / 2 + η) - a * (a - 1) / 2 + j * (2 * x + η) - 2 * j * a - 2 * j * (j - 1) ≤
      m * x - m ^ 2 / 2 + m + a + m * η := by
  have h' : (m : ℝ) = a + 2 * j := by exact_mod_cast h.symm
  rw [h']
  have : (0 : ℝ) ≤ j * η := mul_nonneg (Nat.cast_nonneg _) hη
  nlinarith

/-- the counts for the choice -/
lemma num_counts {m x K Dd Z A0 LV LD c5 c7 : ℝ} (hm : 1 ≤ m) (hK : 0 ≤ K) (hx1 : K + 1 ≤ x)
    (hDd : Dd ≤ x + K) (hZ : Z ≤ (2 * K + 1) * x) (hDd0 : 0 ≤ Dd) (hZ0 : 0 ≤ Z)
    (hA0 : A0 ≤ 8 * m ^ 2 * x) (hA00 : 0 ≤ A0) (hLV : c7 * x ^ 2 ≤ LV) (hLD : c5 * x ^ 3 ≤ LD)
    (hc5 : 0 < c5) (hc7 : 0 < c7)
    (hxa : (2 * (m * (2 * K + 4 + 2 * m)) + 8 * m ^ 2) / c7 < x)
    (hxb : (8 * (m * (2 * K + 4 + 2 * m)) + 6 * m + 32 * m ^ 2) / c5 < x) :
    2 * (m * (Dd + 1 + Z + m * Dd)) + A0 < LV ∧
      2 * (m * (Dd + 1 + Z + m * Dd)) * Dd + m * (Dd + 1) * Dd +
        2 * ((m * (Dd + 1 + Z + m * Dd) + A0) * Dd) < LD := by
  have x0 : 0 < x := by linarith
  have m0 : 0 ≤ m := by linarith
  have e0 : m * Dd ≤ m * (x + K) := mul_le_mul_of_nonneg_left hDd m0
  have e00 : m * K ≤ m * x := mul_le_mul_of_nonneg_left (by linarith) m0
  have e1 : Dd + 1 + Z + m * Dd ≤ (2 * K + 4 + 2 * m) * x := by linarith
  have hB : m * (Dd + 1 + Z + m * Dd) ≤ m * (2 * K + 4 + 2 * m) * x := by
    have := mul_le_mul_of_nonneg_left e1 m0
    linarith
  have hB0 : 0 ≤ m * (Dd + 1 + Z + m * Dd) :=
    mul_nonneg m0 (by have := mul_nonneg m0 hDd0; linarith)
  have hk0 : 0 ≤ m * (2 * K + 4 + 2 * m) * x :=
    mul_nonneg (mul_nonneg m0 (by linarith)) x0.le
  have hD2 : Dd ≤ 2 * x := by linarith
  have ha := (div_lt_iff₀ hc7).mp hxa
  have hb := (div_lt_iff₀ hc5).mp hxb
  have ha' := mul_lt_mul_of_pos_right ha x0
  have hb' := mul_lt_mul_of_pos_right hb (pow_pos x0 2)
  constructor
  · linarith
  · have t1 : 2 * (m * (Dd + 1 + Z + m * Dd)) * Dd ≤ 2 * (m * (2 * K + 4 + 2 * m) * x) * (2 * x) :=
      mul_le_mul (by linarith) hD2 hDd0 (by linarith)
    have t2 : m * (Dd + 1) * Dd ≤ m * (2 * x) * (2 * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) m0) hD2 hDd0 (mul_nonneg m0 (by linarith))
    have t3 : 2 * ((m * (Dd + 1 + Z + m * Dd) + A0) * Dd) ≤
        2 * ((m * (2 * K + 4 + 2 * m) * x + 8 * m ^ 2 * x) * (2 * x)) := by
      have := mul_le_mul (add_le_add hB hA0) hD2 hDd0
        (by have := mul_nonneg (mul_nonneg (sq_nonneg m) (by norm_num : (0:ℝ) ≤ 8)) x0.le; linarith)
      linarith
    have hmx : 0 ≤ m * x ^ 2 := mul_nonneg m0 (sq_nonneg x)
    linarith

/-- an independent `m`-set gives a labelling -/
lemma lab_of_indep' {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} {m : ℕ}
    (σ : Fin m → Fin m) {T : Finset V} (hT : T.card = m) (hi : ∀ x ∈ T, ∀ y ∈ T, ¬ adj x y) :
    ∃ g : Fin m → V, Function.Injective g ∧ (∀ i j, adj (g i) (g j) → j = σ i) ∧
      univ.image g = T := by
  let e : T ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])
  have hinj : Function.Injective (fun i => (e.symm i : V)) :=
    Subtype.val_injective.comp e.symm.injective
  refine ⟨fun i => (e.symm i : V), hinj, fun i j h => absurd h (hi _ (e.symm i).2 _ (e.symm j).2), ?_⟩
  have h2 : (univ.image (fun i => (e.symm i : V))).card = m := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  refine eq_of_subset_of_card_le (fun x hx => ?_) (by omega)
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  exact (e.symm i).2

/-- **(S')** -/
theorem S' {m : ℕ} (hm : 1 ≤ m) (σ : Fin m → Fin m) (hσ : ∀ i, σ (σ i) = i) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ X0 : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj],
      C4Free adj → X0 ≤ √(Fintype.card V : ℝ) →
      ∃ g : Fin m → V, Function.Injective g ∧ (∀ i j, adj (g i) (g j) → j = σ i) ∧
        ((cov adj (univ.image g)).card : ℝ) ≤ m * √(Fintype.card V : ℝ) - m ^ 2 / 2 + m +
          (univ.filter (fun i => σ i = i)).card + m * η := by
  classical
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * m ^ 2 + m + 3 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨c5, hc5d⟩ : ∃ c5 : ℝ, c5 = η ^ 2 / (128 * (K + 3) ^ 2) := ⟨_, rfl⟩
  have hc5 : 0 < c5 := by rw [hc5d]; exact div_pos (pow_pos hη 2) (mul_pos (by norm_num) (pow_pos (by linarith) 2))
  obtain ⟨c7, hc7d⟩ : ∃ c7 : ℝ, c7 = η / (K + 1 / 2 + η) := ⟨_, rfl⟩
  have hc7 : 0 < c7 := by rw [hc7d]; exact div_pos hη (by linarith)
  obtain ⟨c6, hc6d⟩ : ∃ c6 : ℝ, c6 = m * (2 * K + 4 + 2 * m) := ⟨_, rfl⟩
  have hc6 : 0 ≤ c6 := by rw [hc6d]; positivity
  have u1 : 0 ≤ 2 / η + 2 := by have := div_pos two_pos hη; linarith
  have u2 : 0 ≤ (3 * K + 1) / c5 ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  have u3 : 0 ≤ (2 * c6 + 8 * m ^ 2) / c7 := div_nonneg (by positivity) hc7.le
  have u4 : 0 ≤ (8 * c6 + 6 * m + 32 * m ^ 2) / c5 := div_nonneg (by positivity) hc5.le
  refine ⟨((m : ℝ) + 1) * (m + 2) + 4 * m ^ 2 + 2 + (K + 1) + (2 / η + 2) + (3 * K + 1) / c5 ^ 2 +
    (4 * m ^ 2 + m + 3) + ((2 * c6 + 8 * m ^ 2) / c7 + 1) + ((8 * c6 + 6 * m + 32 * m ^ 2) / c5 + 1) + 1,
    ?_⟩
  intro V _ _ adj _ H hX
  have hx2 : √(Fintype.card V : ℝ) ^ 2 = Fintype.card V := Real.sq_sqrt (Nat.cast_nonneg _)
  have hmm : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by positivity
  set P := univ.filter (fun i => σ i = i) with hPdef
  have hPm : P.card ≤ m := by
    have := card_le_univ P
    rwa [Fintype.card_fin] at this
  have hPm' : (P.card : ℝ) ≤ m := by exact_mod_cast hPm
  by_cases hind : ∀ T : Finset V, T.card = m → (∀ x ∈ T, ∀ y ∈ T, ¬ adj x y) →
      (m : ℝ) * √(Fintype.card V : ℝ) - ((m : ℝ) ^ 2 / 2 - m - P.card - m * η) < (cov adj T).card
  swap
  · push Not at hind
    obtain ⟨T, hT, hTi, hTc⟩ := hind
    obtain ⟨g, hg, hgσ, hgT⟩ := lab_of_indep' σ hT hTi
    refine ⟨g, hg, hgσ, ?_⟩
    rw [hgT]
    linarith
  have hV0 := card_V0 H (c := (m : ℝ) ^ 2 / 2 - m - P.card - m * η)
    (by
      have h1 := mul_pos (by linarith : (0 : ℝ) < m) hη
      have h2 := sq_nonneg (m : ℝ)
      have h3 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      linarith) hind
  have hxs : ((m : ℝ) + 1) * (m + 2) + 4 * m ^ 2 ≤ √(Fintype.card V : ℝ) := by linarith
  obtain ⟨e1, e2, hdeg'⟩ := sub_bounds H hV0 hxs
  have H' := c4_sub H (V0 adj m)
  have hx'1 : K + 1 ≤ √(Fintype.card {v // v ∉ V0 adj m} : ℝ) := by linarith
  have hx'2 : 2 / η + 2 ≤ √(Fintype.card {v // v ∉ V0 adj m} : ℝ) := by linarith
  have hx'3 : (3 * K + 1) / (η ^ 2 / (128 * (K + 3) ^ 2)) ^ 2 ≤ √(Fintype.card {v // v ∉ V0 adj m} : ℝ) := by
    rw [← hc5d]; linarith
  have hx'4 : 4 * (m : ℝ) ^ 2 + m + 3 ≤ √(Fintype.card {v // v ∉ V0 adj m} : ℝ) := by linarith
  have hx'a : (2 * (m * (2 * K + 4 + 2 * m)) + 8 * m ^ 2) / c7 < √(Fintype.card {v // v ∉ V0 adj m} : ℝ) := by
    rw [← hc6d]; linarith
  have hx'b : (8 * (m * (2 * K + 4 + 2 * m)) + 6 * m + 32 * m ^ 2) / c5 < √(Fintype.card {v // v ∉ V0 adj m} : ℝ) := by
    rw [← hc6d]; linarith
  have hdeg'K : ∀ v : {v // v ∉ V0 adj m}, |((nb (subAdj adj (V0 adj m)) v).card : ℝ) - √(Fintype.card {v // v ∉ V0 adj m} : ℝ)| ≤ K := fun v => by
    rw [hK]; exact hdeg' v
  have hN' : 1 ≤ Fintype.card {v // v ∉ V0 adj m} := by
    have h1 : (1 : ℝ) ≤ √(Fintype.card {v // v ∉ V0 adj m} : ℝ) := by linarith
    have h2 : √(Fintype.card {v // v ∉ V0 adj m} : ℝ) ^ 2 = Fintype.card {v // v ∉ V0 adj m} := Real.sq_sqrt (Nat.cast_nonneg _)
    have h3 : (1 : ℝ) ≤ Fintype.card {v // v ∉ V0 adj m} := by
      rw [← h2]
      have := mul_le_mul h1 h1 zero_le_one (by linarith)
      linarith
    exact_mod_cast h3
  have hLD := KG.light_edges H' hK0 hη hη1 hdeg'K hx'2 hx'3
  rw [← hc5d] at hLD
  have hLV := many_light H' hK0 hη hN' (fun v => by linarith [(abs_le.mp (hdeg'K v)).1])
  rw [← hc7d] at hLV
  have hnc := nc_le H' hdeg'K hx'1
  have hx'2' : √(Fintype.card {v // v ∉ V0 adj m} : ℝ) ^ 2 = Fintype.card {v // v ∉ V0 adj m} := Real.sq_sqrt (Nat.cast_nonneg _)
  generalize hx'd : √(Fintype.card {v // v ∉ V0 adj m} : ℝ) = x' at hx'1 hx'2 hx'3 hx'4 hx'a hx'b hdeg'K hLD hLV hnc hx'2' e1 e2
  rw [← hx'2'] at hLV
  -- degree bounds as natural numbers
  obtain ⟨Dd, hDd⟩ : ∃ Dd : ℕ, Dd = ⌊x' + K⌋₊ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ, Z = ⌊(2 * K + 1) * x'⌋₊ := ⟨_, rfl⟩
  have hd : ∀ v : {v // v ∉ V0 adj m}, (nb (subAdj adj (V0 adj m)) v).card ≤ Dd := fun v => by
    rw [hDd]
    exact Nat.le_floor (by linarith [(abs_le.mp (hdeg'K v)).2])
  have hz : ∀ v : {v // v ∉ V0 adj m}, (nc (subAdj adj (V0 adj m)) v).card ≤ Z := fun v => by
    rw [hZ]
    exact Nat.le_floor (hnc v)
  have hDd1 : (Dd : ℝ) ≤ x' + K := by rw [hDd]; exact Nat.floor_le (by linarith)
  have hZ1 : (Z : ℝ) ≤ (2 * K + 1) * x' := by
    rw [hZ]; exact Nat.floor_le (mul_nonneg (by linarith) (by linarith))
  -- the vertices next to `V0`
  obtain ⟨Dg, hDg⟩ : ∃ Dg : ℕ, Dg = ⌊√(Fintype.card V : ℝ) + 4 * m ^ 2 + m + 2⌋₊ := ⟨_, rfl⟩
  have hdg : ∀ v : V, (nb adj v).card ≤ Dg := fun v => by
    rw [hDg]
    exact Nat.le_floor (deg_le H hV0 (by have := sq_nonneg (m : ℝ); linarith) v)
  have hDg1 : (Dg : ℝ) ≤ √(Fintype.card V : ℝ) + 4 * m ^ 2 + m + 2 := by
    rw [hDg]; exact Nat.floor_le (by positivity)
  set A0 := nearB adj (V0 adj m) with hA0
  have cA0 : A0.card ≤ (V0 adj m).card * Dg := card_nearB H (V0 adj m) hdg
  have cA0' : (A0.card : ℝ) ≤ 8 * m ^ 2 * x' := by
    have h1 : (A0.card : ℝ) ≤ (V0 adj m).card * Dg := by exact_mod_cast cA0
    have h2 : ((V0 adj m).card : ℝ) ≤ 4 * m ^ 2 := by
      have : (V0 adj m).card ≤ 4 * m ^ 2 := hV0.le
      exact_mod_cast this
    have h3 : ((V0 adj m).card : ℝ) * Dg ≤ 4 * m ^ 2 * (√(Fintype.card V : ℝ) + 4 * m ^ 2 + m + 2) :=
      mul_le_mul h2 hDg1 (Nat.cast_nonneg _) (by positivity)
    have h4 : 4 * (m : ℝ) ^ 2 * (√(Fintype.card V : ℝ) + 4 * m ^ 2 + m + 2) ≤ 4 * m ^ 2 * (2 * x') :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- the light vertices and light pairs
  set LV := univ.filter (fun v : {v // v ∉ V0 adj m} => ((nb (subAdj adj (V0 adj m)) v).card : ℝ) ≤ x' + 1 / 2 + η) with hLVd
  set LD := (darts (subAdj adj (V0 adj m))).filter (fun p => ((cov (subAdj adj (V0 adj m)) {p.1, p.2}).card : ℝ) ≤ 2 * x' + η) with hLDd
  obtain ⟨n1, n2⟩ := num_counts (m := (m : ℝ)) (x := x') (K := K) (Dd := Dd) (Z := Z)
    (A0 := A0.card) (LV := LV.card) (LD := LD.card) (c5 := c5) (c7 := c7) hm0 hK0 hx'1 hDd1 hZ1
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) cA0' (Nat.cast_nonneg _) hLV hLD hc5 hc7 hx'a hx'b
  have n1' : 2 * (m * (Dd + 1 + Z + m * Dd)) + A0.card < LV.card := by exact_mod_cast n1
  have n2' : 2 * (m * (Dd + 1 + Z + m * Dd)) * Dd + m * (Dd + 1) * Dd +
      2 * ((m * (Dd + 1 + Z + m * Dd) + A0.card) * Dd) < LD.card := by exact_mod_cast n2
  have hw1 : ∀ a ∈ LV, ((cov (subAdj adj (V0 adj m)) {a}).card : ℝ) ≤ x' + 3 / 2 + η := by
    intro a ha
    have e : cov (subAdj adj (V0 adj m)) {a} = cl (subAdj adj (V0 adj m)) a := by simp [cov]
    rw [e, card_cl H']
    push_cast
    linarith [(mem_filter.mp ha).2]
  have hw2 : ∀ p ∈ LD, ((cov (subAdj adj (V0 adj m)) {p.1, p.2}).card : ℝ) ≤ 2 * x' + η := fun p hp => (mem_filter.mp hp).2
  have hne : Nonempty {v // v ∉ V0 adj m} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  obtain ⟨D1, hD1P, hD1c, g1, hS1, hc1⟩ := phase1 H' hd hz σ A0 P LV hw1 n1' (fun _ => v₀) P.card le_rfl
  have hD1 : D1 = P := eq_of_subset_of_card_le hD1P (by omega)
  rw [hD1] at hS1 hc1
  have hP : ∀ i, σ i = i ↔ i ∈ P := fun i => by simp [hPdef]
  obtain ⟨j, hj⟩ : ∃ j, j = (m - P.card) / 2 := ⟨_, rfl⟩
  obtain ⟨D, g', hPD, hDc, hDσ, hS, hcov⟩ := phase2 H' hd hz σ hσ A0 P hP LD (filter_subset _ _)
    hw2 n2' hS1 hc1 j (by omega)
  have hDu : D = univ := by
    by_contra hDne
    obtain ⟨i, hi⟩ : ∃ i, i ∉ D := by
      by_contra hcon
      push Not at hcon
      exact hDne (eq_univ_iff_forall.mpr hcon)
    have hσi := hDσ i hi
    have hiP : i ∉ P := fun h => hi (hPD h)
    have hne' : σ i ≠ i := fun h => hiP ((hP i).mp h)
    have h1 : (insert i (insert (σ i) D)).card = D.card + 2 := by
      rw [card_insert_of_notMem (by rw [mem_insert, not_or]; exact ⟨Ne.symm hne', hi⟩),
        card_insert_of_notMem hσi]
    have h2 := card_le_univ (insert i (insert (σ i) D))
    rw [Fintype.card_fin] at h2
    omega
  subst hDu
  have hjm : P.card + 2 * j = m := by
    have := card_univ (α := Fin m)
    rw [Fintype.card_fin] at this
    omega
  -- back to `V`
  have hginj : Function.Injective g' := by
    have h1 := hS.inj
    rw [coe_univ] at h1
    exact Set.injOn_univ.mp h1
  refine ⟨fun i => (g' i : V), Subtype.val_injective.comp hginj, fun i k h => hS.edge i (mem_univ i) k
    (mem_univ k) h, ?_⟩
  have himg : univ.image (fun i => (g' i : V)) = (univ.image g').map (Function.Embedding.subtype _) := by
    ext w
    simp only [mem_image, mem_univ, true_and, mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨g' i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hfar : ∀ t ∈ univ.image g', t ∉ nearB adj (V0 adj m) := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := mem_image.mp ht
    exact hS.mem i (mem_univ i)
  rw [himg, cov_sub_eq (V0 adj m) _ hfar]
  have hnum := num_cover hjm (x := x') hη.le
  have hx'x : (m : ℝ) * x' ≤ m * √(Fintype.card V : ℝ) := mul_le_mul_of_nonneg_left e2 (by linarith)
  linarith

end KI
