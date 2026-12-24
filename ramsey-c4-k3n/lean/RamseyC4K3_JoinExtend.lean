import RamseyC4K3_JoinLow

/-!
# Theorem H, part 3: extension, the odd start and labelled good sets
-/

open Finset LocalCount K4 Km

set_option linter.unusedSectionVars false

namespace Kh

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {m q : ℕ}

namespace HypI

variable (H : HypI adj m q)
include H

/-- **Step 4.**  A good set with at most `m - 2` elements outside `bad` can be enlarged by two adjacent
vertices outside its closed neighbourhoods. -/
lemma extend {S : Finset V} (hS : Gd adj q S) (hSm : S.card + 2 ≤ m)
    (hSZ : ∀ t ∈ S, (nc adj t).card < q) :
    ∃ x y, adj x y ∧ x ∉ cov adj S ∧ y ∉ cov adj S ∧ Gd adj q (insert x (insert y S)) ∧
      (nc adj x).card < q ∧ (nc adj y).card < q := by
  have Hc := H.c4
  have hq0 := H.q_pos
  obtain ⟨m2, q4⟩ := H.num
  set W := cov adj S with hW
  set C := S.offDiag.biUnion (fun p => nb adj p.1 ∩ nb adj p.2) with hC
  set L := (darts adj).filter (fun p => ex adj q p.1 + ex adj q p.2 ≤ 0) with hL
  have cW : W.card ≤ m * (q + 1) := by
    have h1 : (W.card : ℤ) ≤ m * (q + 1) := by
      unfold Gd at hS
      have a1 : (S.card : ℤ) + 2 ≤ m := by exact_mod_cast hSm
      have a2 : (0 : ℤ) ≤ S.card := Int.natCast_nonneg _
      have a3 : (0 : ℤ) ≤ (S.card : ℤ) * (S.card - 1) := by
        rcases Nat.eq_zero_or_pos S.card with h | h
        · rw [h]; norm_num
        · have : (1 : ℤ) ≤ S.card := by exact_mod_cast h
          exact mul_nonneg a2 (by linarith)
      have a4 : (S.card : ℤ) * (q + 1) ≤ m * (q + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    exact_mod_cast h1
  have cC : C.card ≤ m ^ 2 := by
    have h1 : C.card ≤ S.offDiag.card * 1 := by
      refine card_biUnion_le_card_mul _ _ _ (fun p hp => ?_)
      rw [card_le_one]
      intro x hx y hy
      rw [mem_inter, mem_nb, mem_nb] at hx hy
      exact Hc.common_uniq (mem_offDiag.mp hp).2.2 hx.1 hx.2 hy.1 hy.2
    rw [offDiag_card] at h1
    have h2 : S.card * S.card ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.pow_two]
    omega
  have cN : (S.biUnion (nc adj)).card ≤ m * q :=
    (card_biUnion_le_card_mul _ _ q (fun t ht => (hSZ t ht).le)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have cCn : (C.biUnion (nb adj)).card ≤ m ^ 2 * (2 * q) :=
    (card_biUnion_le_card_mul _ _ (2 * q) (fun t _ => H.deg t)).trans (Nat.mul_le_mul_right _ cC)
  have cZ := H.card_bad
  have cB : (bad adj q ∪ (W ∪ (S.biUnion (nc adj) ∪ C.biUnion (nb adj)))).card ≤
      60 * (m ^ 3 * q) + 2 * (m ^ 2 * q) + 2 * (m * q) + m := by
    have a1 := card_union_le (bad adj q) (W ∪ (S.biUnion (nc adj) ∪ C.biUnion (nb adj)))
    have a2 := card_union_le W (S.biUnion (nc adj) ∪ C.biUnion (nb adj))
    have a3 := card_union_le (S.biUnion (nc adj)) (C.biUnion (nb adj))
    have a4 : m * (q + 1) = m * q + m := by ring
    have a5 : m ^ 2 * (2 * q) = 2 * (m ^ 2 * q) := by ring
    omega
  have hlow := H.low_darts
  rw [← hL] at hlow
  have hcount : 2 * ((bad adj q ∪ (W ∪ (S.biUnion (nc adj) ∪ C.biUnion (nb adj)))).card * (2 * q)) +
      W.card * (2 * q) + ∑ v, (nc adj v).card < L.card := by
    have h1 : 2 * ((bad adj q ∪ (W ∪ (S.biUnion (nc adj) ∪ C.biUnion (nb adj)))).card * (2 * q)) +
        W.card * (2 * q) + ∑ v, (nc adj v).card ≤
        2 * ((60 * (m ^ 3 * q) + 2 * (m ^ 2 * q) + 2 * (m * q) + m) * (2 * q)) +
          m * (q + 1) * (2 * q) + 60 * (m ^ 3 * q ^ 2) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cB))
        (Nat.mul_le_mul_right _ cW)) H.ncs
    refine lt_of_le_of_lt h1 ?_
    have h2 := num_ext (m := (m : ℤ)) (q := (q : ℤ)) (L := (L.card : ℤ))
      (E := ∑ v, ex adj q v) (v0 := ((V0 adj m q).card : ℤ)) m2 q4 hlow H.sum_ge H.card_V0'
    exact_mod_cast h2
  obtain ⟨x, y, z, hxyL, hxB, hyB, hzW, hxy, hxz, hyz⟩ := exists_dart Hc H.deg L (filter_subset _ _)
    (bad adj q ∪ (W ∪ (S.biUnion (nc adj) ∪ C.biUnion (nb adj)))) W hcount
  simp only [mem_union, not_or] at hxB hyB
  obtain ⟨x1, x2, x3, x4⟩ := hxB
  obtain ⟨y1, y2, y3, y4⟩ := hyB
  obtain ⟨Fx, fx1, fx2, fx3⟩ := lists Hc x2 x3 x4
  obtain ⟨Fy, fy1, fy2, fy3⟩ := lists Hc y2 y3 y4
  have hne := Hc.ne_of_adj hxy
  have hxS : x ∉ insert y S := by
    rw [mem_insert, not_or]
    exact ⟨hne, fun h => x2 (subset_cov S h)⟩
  have hyS : y ∉ S := fun h => y2 (subset_cov S h)
  have hcard : (insert x (insert y S)).card = S.card + 2 := by
    rw [card_insert_of_notMem hxS, card_insert_of_notMem hyS]
  refine ⟨x, y, hxy, x2, y2, ?_, ?_, ?_⟩
  · have hdisj : Disjoint Fx Fy := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      have := Hc.common_uniq hne (fx3 p hp) (fy3 p hp') hxz hyz
      rw [this] at hp
      exact hzW (fx2 hp)
    have h1 : (Fx ∪ Fy).card ≤ ((cl adj x ∪ cl adj y) ∩ W).card := by
      refine card_le_card (union_subset (fun p hp => ?_) (fun p hp => ?_))
      · exact mem_inter.mpr ⟨mem_union_left _ (mem_cl.mpr (Or.inr (fx3 p hp))), fx2 hp⟩
      · exact mem_inter.mpr ⟨mem_union_right _ (mem_cl.mpr (Or.inr (fy3 p hp))), fy2 hp⟩
    rw [card_union_of_disjoint hdisj, fx1, fy1] at h1
    have h2 := card_sdiff_add_card_inter (cl adj x ∪ cl adj y) W
    have h3 := Good4.tri_pair Hc hxy hxz hyz
    have h4 := (mem_filter.mp hxyL).2
    unfold ex at h4
    have h5 : cov adj (insert x (insert y S)) = (cl adj x ∪ cl adj y) ∪ W := by
      rw [cov_insert, cov_insert, union_assoc]
    have h6 := card_sdiff_add_card (cl adj x ∪ cl adj y) W
    unfold Gd at hS ⊢
    rw [h5, ← h6, hcard]
    rw [← hW] at hS
    have h7 : (((cl adj x ∪ cl adj y) \ W).card : ℤ) + 2 * S.card ≤ 2 * q + 1 := by
      simp only at h4
      omega
    push_cast
    linarith
  · by_contra h
    exact x1 (mem_bad.mpr (by omega))
  · by_contra h
    exact y1 (mem_bad.mpr (by omega))

/-- **Step 5, odd start.**  A vertex of negative excess outside `bad`, or a triangle of vertices of
degree `q + 1` outside `bad`. -/
lemma start_odd : (∃ v, (nc adj v).card < q ∧ ex adj q v ≤ -1) ∨
    ∃ x y z, adj x y ∧ adj x z ∧ adj y z ∧ Gd adj q {x, y, z} ∧
      (nc adj x).card < q ∧ (nc adj y).card < q ∧ (nc adj z).card < q := by
  by_cases h : ∃ v, (nc adj v).card < q ∧ ex adj q v ≤ -1
  · exact Or.inl h
  right
  have Hc := H.c4
  have hge : ∀ v, (nc adj v).card < q → 0 ≤ ex adj q v := by
    intro v hv
    by_contra hcon
    exact h ⟨v, hv, by omega⟩
  set P := Pex adj q with hP
  have hB : (P ∪ bad adj q).card ≤ 86 * (m ^ 3 * q) := by
    have e1 := card_union_le P (bad adj q)
    have e2 : P.card ≤ 26 * (m ^ 3 * q) := H.card_Pex
    have e3 := H.card_bad
    omega
  have hD : 2 * ((P ∪ bad adj q).card * (2 * q)) + (P ∪ bad adj q).card * (2 * q) +
      ∑ v, (nc adj v).card < (darts adj).card := by
    have e1 : 2 * ((P ∪ bad adj q).card * (2 * q)) + (P ∪ bad adj q).card * (2 * q) +
        ∑ v, (nc adj v).card ≤ 2 * (86 * (m ^ 3 * q) * (2 * q)) +
          86 * (m ^ 3 * q) * (2 * q) + 60 * (m ^ 3 * q ^ 2) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB))
        (Nat.mul_le_mul_right _ hB)) H.ncs
    refine lt_of_le_of_lt e1 ?_
    have g1 := sum_darts_fst (adj := adj) (fun _ => (1 : ℤ))
    rw [sum_const, nsmul_eq_mul, mul_one] at g1
    have g2 : ∑ x, ((nb adj x).card : ℤ) * 1 =
        ∑ v, ex adj q v + ((q : ℤ) ^ 2 + q + 2) * (q + 1) := by
      simp_rw [mul_one, deg_eq_ex (q := q)]
      rw [sum_add_distrib, sum_const, card_univ, H.card, nsmul_eq_mul]
      push_cast
      ring
    rw [g2] at g1
    obtain ⟨m2, q4⟩ := H.num
    have e2 := num_tri m2 q4 g1 H.sum_ge
    exact_mod_cast e2
  obtain ⟨x, y, z, -, hx, hy, hz, hxy, hxz, hyz⟩ := exists_dart Hc H.deg (darts adj) subset_rfl
    (P ∪ bad adj q) (P ∪ bad adj q) hD
  have key : ∀ v, v ∉ P ∪ bad adj q → (nc adj v).card < q ∧ (nb adj v).card = q + 1 := by
    intro v hv
    rw [mem_union, not_or] at hv
    have a1 : (nc adj v).card < q := by
      by_contra hcon
      exact hv.2 (mem_bad.mpr (by omega))
    have a2 := hge v a1
    have a3 : ¬ 1 ≤ ex adj q v := fun hcon => hv.1 (mem_Pex.mpr hcon)
    unfold ex at a2 a3
    exact ⟨a1, by omega⟩
  obtain ⟨nx, dx⟩ := key x hx
  obtain ⟨ny, dy⟩ := key y hy
  obtain ⟨nz, dz⟩ := key z hz
  have hc3 : ({x, y, z} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨x, y, z, Hc.ne_of_adj hxy, Hc.ne_of_adj hxz, Hc.ne_of_adj hyz, rfl⟩
  refine ⟨x, y, z, hxy, hxz, hyz, ?_, nx, ny, nz⟩
  have a1 := Good4.tri_pair Hc hxy hxz hyz
  have a2 : cov adj ({x, y, z} : Finset V) = cl adj z ∪ (cl adj x ∪ cl adj y) := by
    unfold cov
    rw [biUnion_insert, biUnion_insert, singleton_biUnion, ← union_assoc, union_comm]
  have a3 := card_sdiff_add_card (cl adj z) (cl adj x ∪ cl adj y)
  have a4 := card_sdiff_add_card_inter (cl adj z) (cl adj x ∪ cl adj y)
  have a5 : ({x, y, z} : Finset V) ⊆ cl adj z ∩ (cl adj x ∪ cl adj y) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rw [mem_inter, mem_union, mem_cl, mem_cl, mem_cl]
    rcases ht with rfl | rfl | rfl
    · exact ⟨Or.inr (Hc.symm _ _ hxz), Or.inl (Or.inl rfl)⟩
    · exact ⟨Or.inr (Hc.symm _ _ hyz), Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inl rfl, Or.inl (Or.inr hxz)⟩
  have a6 := card_le_card a5
  rw [hc3] at a6
  have a7 := card_cl Hc z
  unfold Gd
  rw [a2, ← a3, hc3]
  push_cast
  omega

end HypI

/-! ### Labelled good sets -/

/-- `g` maps `D` injectively onto a good set outside `bad`, and edges inside go to non-edges of `F` -/
structure Lab (adj : V → V → Prop) [DecidableRel adj] (q : ℕ) {W : Type*} [DecidableEq W]
    (F : SimpleGraph W) (D : Finset W) (g : W → V) : Prop where
  inj : Set.InjOn g D
  good : Gd adj q (D.image g)
  ncq : ∀ i ∈ D, (nc adj (g i)).card < q
  edge : ∀ i ∈ D, ∀ j ∈ D, adj (g i) (g j) → ¬ F.Adj i j

/-- one step: two new labels `i, i'` that are not adjacent in `F` -/
lemma Lab.step {W : Type*} [DecidableEq W] {F : SimpleGraph W} {D : Finset W} {g : W → V}
    (H : HypI adj m q) (hL : Lab adj q F D g) (hD : D.card + 2 ≤ m) {i i' : W} (hi : i ∉ D)
    (hi' : i' ∉ D) (hii : i ≠ i') (hF : ¬ F.Adj i i') :
    ∃ g' : W → V, Lab adj q F (insert i (insert i' D)) g' := by
  have hcard : (D.image g).card = D.card := card_image_of_injOn hL.inj
  obtain ⟨x, y, hxy, hx, hy, hgood, nx, ny⟩ := H.extend hL.good (by rw [hcard]; exact hD)
    (fun t ht => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
      exact hL.ncq j hj)
  have nx' : ∀ t ∈ D.image g, x ≠ t ∧ ¬ adj x t := fun t ht => by
    have h1 : x ∉ cl adj t := fun h => hx (mem_biUnion.mpr ⟨t, ht, h⟩)
    rw [mem_cl] at h1
    push Not at h1
    exact ⟨h1.1, fun h => h1.2 (H.c4.symm _ _ h)⟩
  have ny' : ∀ t ∈ D.image g, y ≠ t ∧ ¬ adj y t := fun t ht => by
    have h1 : y ∉ cl adj t := fun h => hy (mem_biUnion.mpr ⟨t, ht, h⟩)
    rw [mem_cl] at h1
    push Not at h1
    exact ⟨h1.1, fun h => h1.2 (H.c4.symm _ _ h)⟩
  have hgS : ∀ k ∈ D, g k ∈ D.image g := fun k hk => mem_image_of_mem g hk
  let g' : W → V := fun k => if k = i then x else if k = i' then y else g k
  have g'i : g' i = x := if_pos rfl
  have g'i' : g' i' = y := by
    show (if i' = i then x else if i' = i' then y else g i') = y
    rw [if_neg (Ne.symm hii), if_pos rfl]
  have g'D : ∀ k ∈ D, g' k = g k := fun k hk => by
    have h1 : k ≠ i := fun h => hi (h ▸ hk)
    have h2 : k ≠ i' := fun h => hi' (h ▸ hk)
    show (if k = i then x else if k = i' then y else g k) = g k
    rw [if_neg h1, if_neg h2]
  have himD : D.image g' = D.image g := by
    ext t
    simp only [mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, (g'D k hk).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, g'D k hk⟩
  have himg : (insert i (insert i' D)).image g' = insert x (insert y (D.image g)) := by
    rw [image_insert, image_insert, g'i, g'i', himD]
  have hxS : x ∉ insert y (D.image g) := by
    rw [mem_insert, not_or]
    refine ⟨(H.c4.ne_of_adj hxy), fun h => (nx' x h).1 rfl⟩
  have hyS : y ∉ D.image g := fun h => (ny' y h).1 rfl
  have hiS : i ∉ insert i' D := by
    rw [mem_insert, not_or]
    exact ⟨hii, hi⟩
  have val : ∀ k ∈ insert i (insert i' D),
      (k = i ∧ g' k = x) ∨ (k = i' ∧ g' k = y) ∨ (k ∈ D ∧ g' k = g k) := by
    intro k hk
    rcases mem_insert.mp hk with h | h
    · exact Or.inl ⟨h, h ▸ g'i⟩
    rcases mem_insert.mp h with h' | h'
    · exact Or.inr (Or.inl ⟨h', h' ▸ g'i'⟩)
    · exact Or.inr (Or.inr ⟨h', g'D k h'⟩)
  refine ⟨g', ⟨?_, ?_, ?_, ?_⟩⟩
  · apply injOn_of_card_image_eq
    rw [himg, card_insert_of_notMem hxS, card_insert_of_notMem hyS, hcard,
      card_insert_of_notMem hiS, card_insert_of_notMem hi']
  · rw [himg]
    exact hgood
  · intro k hk
    rcases val k hk with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact nx
    · rw [h2]; exact ny
    · rw [h2]; exact hL.ncq k h1
  · intro k hk l hl hadj
    rcases val k hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;>
      rcases val l hl with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ <;>
      rw [hk2, hl2] at hadj
    · exact absurd hadj (H.c4.irr x)
    · rw [hk1, hl1]; exact hF
    · exact absurd hadj (nx' (g l) (hgS l hl1)).2
    · rw [hk1, hl1]; exact fun h => hF (F.adj_symm h)
    · exact absurd hadj (H.c4.irr y)
    · exact absurd hadj (ny' (g l) (hgS l hl1)).2
    · exact absurd (H.c4.symm _ _ hadj) (nx' (g k) (hgS k hk1)).2
    · exact absurd (H.c4.symm _ _ hadj) (ny' (g k) (hgS k hk1)).2
    · exact hL.edge k hk1 l hl1 hadj

/-- iterating the step along a pairing `σ` of the labels outside `D₀` -/
lemma Lab.iterate {W : Type*} [Fintype W] [DecidableEq W] {F : SimpleGraph W} (H : HypI adj m q)
    (hW : Fintype.card W = m) (D₀ : Finset W) (σ : W → W)
    (hσ : ∀ i, i ∉ D₀ → σ (σ i) = i ∧ σ i ≠ i ∧ ¬ F.Adj i (σ i) ∧ σ i ∉ D₀)
    {g₀ : W → V} (h₀ : Lab adj q F D₀ g₀) :
    ∀ j, D₀.card + 2 * j ≤ m →
      ∃ D g, D₀ ⊆ D ∧ D.card = D₀.card + 2 * j ∧ (∀ i, i ∉ D → σ i ∉ D) ∧ Lab adj q F D g := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨D₀, g₀, subset_rfl, by ring, fun i hi => (hσ i hi).2.2.2, h₀⟩
  | succ j ih =>
    intro hj
    obtain ⟨D, g, hD0, hDc, hDσ, hL⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i, i ∉ D := by
      by_contra hcon
      push Not at hcon
      have h1 : D = univ := eq_univ_iff_forall.mpr hcon
      have h2 := card_univ (α := W)
      rw [← h1] at h2
      omega
    have hi0 : i ∉ D₀ := fun h => hi (hD0 h)
    obtain ⟨s1, s2, s3, -⟩ := hσ i hi0
    have hσi : σ i ∉ D := hDσ i hi
    obtain ⟨g', hL'⟩ := hL.step H (by omega) hi hσi s2.symm s3
    have hiS : i ∉ insert (σ i) D := by
      rw [mem_insert, not_or]
      exact ⟨s2.symm, hi⟩
    refine ⟨insert i (insert (σ i) D), g', ?_, ?_, ?_, hL'⟩
    · exact hD0.trans ((subset_insert _ _).trans (subset_insert _ _))
    · rw [card_insert_of_notMem hiS, card_insert_of_notMem hσi, hDc]
      ring
    · intro k hk
      simp only [mem_insert, not_or] at hk ⊢
      obtain ⟨k1, k2, k3⟩ := hk
      have hk0 : k ∉ D₀ := fun h => k3 (hD0 h)
      obtain ⟨t1, -, -, -⟩ := hσ k hk0
      refine ⟨fun h => k2 ?_, fun h => k1 ?_, hDσ k k3⟩
      · rw [← t1, h]
      · rw [← t1, h, s1]

/-- a good independent set of `m` elements gives a labelling -/
lemma lab_of_indep {T : Finset V} (hT : T.card = m) (hi : ∀ x ∈ T, ∀ y ∈ T, ¬ adj x y)
    (hg : Gd adj q T) (F : SimpleGraph (Fin m)) :
    ∃ g : Fin m → V, Function.Injective g ∧ Gd adj q (univ.image g) ∧
      ∀ i j, adj (g i) (g j) → ¬ F.Adj i j := by
  let e : T ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])
  have hinj : Function.Injective (fun i => (e.symm i : V)) :=
    Subtype.val_injective.comp e.symm.injective
  refine ⟨fun i => (e.symm i : V), hinj, ?_, ?_⟩
  · have h1 : univ.image (fun i => (e.symm i : V)) = T := by
      have h2 : (univ.image (fun i => (e.symm i : V))).card = m := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      refine eq_of_subset_of_card_le (fun x hx => ?_) (by omega)
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact (e.symm i).2
    rw [h1]
    exact hg
  · intro i j h
    exact absurd h (hi _ (e.symm i).2 _ (e.symm j).2)

/-- the end of a labelling: all labels used -/
lemma lab_univ {F : SimpleGraph (Fin m)} {D : Finset (Fin m)} {g : Fin m → V}
    (hD : D.card = m) (hL : Lab adj q F D g) :
    ∃ g : Fin m → V, Function.Injective g ∧ Gd adj q (univ.image g) ∧
      ∀ i j, adj (g i) (g j) → ¬ F.Adj i j := by
  have hDu : D = univ := eq_univ_of_card D (by rw [hD, Fintype.card_fin])
  subst hDu
  refine ⟨g, ?_, hL.good, fun i j h => hL.edge i (mem_univ i) j (mem_univ j) h⟩
  have h1 := hL.inj
  rw [coe_univ] at h1
  exact Set.injOn_univ.mp h1

/-- **Theorem H, combinatorial form, `m` even.** -/
theorem exists_lab_even (hC : C4Free adj) (hV : Fintype.card V = q ^ 2 + q + 2) (hm : 2 ≤ m)
    (hq : 1000 * m ^ 4 ≤ q) (hev : Even m) (F : SimpleGraph (Fin m)) (σ : Fin m → Fin m)
    (hσ : ∀ i, σ (σ i) = i ∧ σ i ≠ i ∧ ¬ F.Adj i (σ i)) :
    ∃ g : Fin m → V, Function.Injective g ∧ Gd adj q (univ.image g) ∧
      ∀ i j, adj (g i) (g j) → ¬ F.Adj i j := by
  by_contra hcon
  have H : HypI adj m q := ⟨hC, hV, hm, hq, fun T hT hi hg => hcon (lab_of_indep hT hi hg F)⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  obtain ⟨v₀⟩ := hne
  have h₀ : Lab adj q F (∅ : Finset (Fin m)) (fun _ => v₀) :=
    ⟨fun a ha => absurd ha (notMem_empty a), by simp [Gd, cov],
      fun i hi => absurd hi (notMem_empty i), fun i hi => absurd hi (notMem_empty i)⟩
  obtain ⟨j, hj⟩ := hev
  obtain ⟨D, g, -, hDc, -, hL⟩ := Lab.iterate H (Fintype.card_fin m) ∅ σ
    (fun i _ => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2, notMem_empty _⟩) h₀ j
    (by rw [card_empty]; omega)
  exact hcon (lab_univ (by rw [hDc, card_empty]; omega) hL)

/-- **Theorem H, combinatorial form, `m` odd.** -/
theorem exists_lab_odd (hC : C4Free adj) (hV : Fintype.card V = q ^ 2 + q + 2) (hm : 2 ≤ m)
    (hq : 1000 * m ^ 4 ≤ q) (hodd : Odd m) (F : SimpleGraph (Fin m)) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hFab : ¬ F.Adj a b) (hFac : ¬ F.Adj a c)
    (hFbc : ¬ F.Adj b c) (σ : Fin m → Fin m)
    (hσ : ∀ i, i ≠ a → i ≠ b → i ≠ c → σ (σ i) = i ∧ σ i ≠ i ∧ ¬ F.Adj i (σ i) ∧
      σ i ≠ a ∧ σ i ≠ b ∧ σ i ≠ c) :
    ∃ g : Fin m → V, Function.Injective g ∧ Gd adj q (univ.image g) ∧
      ∀ i j, adj (g i) (g j) → ¬ F.Adj i j := by
  by_contra hcon
  have H : HypI adj m q := ⟨hC, hV, hm, hq, fun T hT hi hg => hcon (lab_of_indep hT hi hg F)⟩
  obtain ⟨j, hj⟩ := hodd
  rcases H.start_odd with ⟨v, hv1, hv2⟩ | ⟨x, y, z, hxy, hxz, hyz, hgood, nx, ny, nz⟩
  · -- start with `{a}`; then `b, c` and the pairs of `σ`
    let σ' : Fin m → Fin m := fun i => if i = b then c else if i = c then b else σ i
    have sb : σ' b = c := if_pos rfl
    have sc : σ' c = b := by
      show (if c = b then c else if c = c then b else σ c) = b
      rw [if_neg (Ne.symm hbc), if_pos rfl]
    have so : ∀ i, i ≠ b → i ≠ c → σ' i = σ i := fun i h1 h2 => by
      show (if i = b then c else if i = c then b else σ i) = σ i
      rw [if_neg h1, if_neg h2]
    have h₀ : Lab adj q F {a} (fun _ => v) := by
      refine ⟨fun k hk l hl _ => by rw [mem_coe, mem_singleton] at hk hl; rw [hk, hl], ?_,
        fun i _ => hv1, fun i _ k _ h => absurd h (hC.irr v)⟩
      simp only [image_singleton]
      unfold Gd cov
      unfold ex at hv2
      rw [singleton_biUnion, card_cl hC, card_singleton]
      push_cast
      linarith
    have hσ' : ∀ i, i ∉ ({a} : Finset (Fin m)) → σ' (σ' i) = i ∧ σ' i ≠ i ∧ ¬ F.Adj i (σ' i) ∧
        σ' i ∉ ({a} : Finset (Fin m)) := by
      intro i hi
      rw [mem_singleton] at hi ⊢
      by_cases h1 : i = b
      · rw [h1, sb, sc]
        exact ⟨rfl, Ne.symm hbc, hFbc, Ne.symm hac⟩
      by_cases h2 : i = c
      · rw [h2, sc, sb]
        exact ⟨rfl, hbc, fun h => hFbc (F.adj_symm h), Ne.symm hab⟩
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hσ i hi h1 h2
      rw [so i h1 h2, so (σ i) t5 t6]
      exact ⟨t1, t2, t3, t4⟩
    obtain ⟨D, g, -, hDc, -, hL⟩ := Lab.iterate H (Fintype.card_fin m) {a} σ' hσ' h₀ j
      (by rw [card_singleton]; omega)
    exact hcon (lab_univ (by rw [hDc, card_singleton]; omega) hL)
  · -- start with the triangle on `a, b, c`
    have hC3 : ({a, b, c} : Finset (Fin m)).card = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    let g₀ : Fin m → V := fun i => if i = a then x else if i = b then y else z
    have ga : g₀ a = x := if_pos rfl
    have gb : g₀ b = y := by
      show (if b = a then x else if b = b then y else z) = y
      rw [if_neg (Ne.symm hab), if_pos rfl]
    have gc : g₀ c = z := by
      show (if c = a then x else if c = b then y else z) = z
      rw [if_neg (Ne.symm hac), if_neg (Ne.symm hbc)]
    have himg : ({a, b, c} : Finset (Fin m)).image g₀ = {x, y, z} := by
      rw [image_insert, image_insert, image_singleton, ga, gb, gc]
    have hxyz : ({x, y, z} : Finset V).card = 3 :=
      card_eq_three.mpr ⟨x, y, z, hC.ne_of_adj hxy, hC.ne_of_adj hxz, hC.ne_of_adj hyz, rfl⟩
    have val : ∀ k ∈ ({a, b, c} : Finset (Fin m)),
        (k = a ∧ g₀ k = x) ∨ (k = b ∧ g₀ k = y) ∨ (k = c ∧ g₀ k = z) := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with h | h | h
      · exact Or.inl ⟨h, h ▸ ga⟩
      · exact Or.inr (Or.inl ⟨h, h ▸ gb⟩)
      · exact Or.inr (Or.inr ⟨h, h ▸ gc⟩)
    have h₀ : Lab adj q F {a, b, c} g₀ := by
      refine ⟨?_, by rw [himg]; exact hgood, ?_, ?_⟩
      · apply injOn_of_card_image_eq
        rw [himg, hxyz, hC3]
      · intro k hk
        rcases val k hk with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> assumption
      · intro k hk l hl hadj
        rcases val k hk with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩ <;>
          rcases val l hl with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩ <;>
          rw [hk2, hl2] at hadj <;> rw [hk1, hl1]
        · exact absurd hadj (hC.irr x)
        · exact hFab
        · exact hFac
        · exact fun h => hFab (F.adj_symm h)
        · exact absurd hadj (hC.irr y)
        · exact hFbc
        · exact fun h => hFac (F.adj_symm h)
        · exact fun h => hFbc (F.adj_symm h)
        · exact absurd hadj (hC.irr z)
    have hσ' : ∀ i, i ∉ ({a, b, c} : Finset (Fin m)) → σ (σ i) = i ∧ σ i ≠ i ∧ ¬ F.Adj i (σ i) ∧
        σ i ∉ ({a, b, c} : Finset (Fin m)) := by
      intro i hi
      simp only [mem_insert, mem_singleton, not_or] at hi ⊢
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hσ i hi.1 hi.2.1 hi.2.2
      exact ⟨t1, t2, t3, t4, t5, t6⟩
    obtain ⟨D, g, -, hDc, -, hL⟩ := Lab.iterate H (Fintype.card_fin m) {a, b, c} σ hσ' h₀ (j - 1)
      (by rw [hC3]; omega)
    exact hcon (lab_univ (by rw [hDc, hC3]; omega) hL)

end Kh
